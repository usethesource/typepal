@license{
Copyright (c) 2017, Paul Klint
All rights reserved.

Redistribution and use in source and binary forms, with or without modification, are permitted provided that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice, this list of conditions and the following disclaimer.

2. Redistributions in binary form must reproduce the above copyright notice, this list of conditions and the following disclaimer in the documentation and/or other materials provided with the distribution.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
}
module analysis::typepal::Solver

/*
    Implementation of the ISolver interface; this is the API of TypePal's constraint solver
*/
extend analysis::typepal::Collector;
extend analysis::typepal::Messenger;

import Exception;
import IO;
import List;
import Location;
import Map;
import Message;
import Node;
import ParseTree;
import Set;
import String;
import Type;
import analysis::typepal::StringSimilarity;
import util::IDEServices;

import analysis::graphs::Graph;

import util::Benchmark;

int nCalcSucc = 0;
int tCalcSucc = 0;
int nCalcFail = 0;
int tCalcFail = 0;
int nReqSucc = 0;
int tReqSucc = 0;
int nReqFail = 0;
int tReqFail = 0;

void checkAllTypesAvailable(TModel tm){
    for(tup: <loc _, str _, str _, IdRole _, loc _, DefInfo defInfo> <- tm.defines){
        if(!(defInfo has atype)){
            throw "checkTypesAvailable: <tm.modelName>, <tup>";
        }
    }
}

void assertValidDefines(TModel tm){
    if (!tm.config.assertValidDefines) return;
    for(d <- tm.defines){

        assert isContainedIn(d.defined, d.scope, tm.logical2physical) || "global-scope" == d.scope.scheme : 
            "Expected: For each `d` in `tm.defines`, `d.defined` is contained in `d.scope`. " +
            "Actual: For `<d>` in TModel `<tm.modelName>`, `<d.defined>` (`d.defined`) isn\'t contained in `<d.scope>` (`d.scope`).";

        assert d.defInfo has atype : 
            "Expected: For each `d` in `tm.defines`, field `d.defInfo` has field `atype`. " +
            "Actual: For `<d>` in TModel `<tm.modelName>`, `<d.defInfo>` (`d.defInfo`) doesn\'t have that field.";
    }
}

void assertValidUseDef(TModel tm, Solver solver) {
    if (!tm.config.assertValidUseDef) return;
    scopeGraph = newScopeGraph(tm, tm.config);
    scopeGraph.setSolver(solver);

    useLocs = sort([u.occ | u <- tm.uses], isLexicallyLess);
    defLocs = sort([d.defined | d <- tm.defines], isLexicallyLess);
    for (pair: <useLoc, defLoc> <- tm.useDef) {
        // Invert `define2id` when needed
        if (/Define d := tm.defines, defLoc == (tm.define2id[d.defined] ? |unknown:///|)) {
            defLoc = d.defined;
        }

        assert useLoc in useLocs :
            "Expected: For each `\<useLoc, defLoc\>` in `tm.useDef`, a corresponding `Use` exists in `tm.uses` for `useLoc`. " +
            "Actual: For `<pair>` in TModel `<tm.modelName>`, a corresponding `Use` value doesn\'t exist for `<useLoc>` (`useLoc`), but it does for `<useLocs>`.";

        assert defLoc in defLocs :
            "Expected: For each `\<useLoc, defLoc\>` in `tm.useDef`, a corresponding `Define` exists in `tm.defines` for `defLoc`. " +
            "Actual: For `<pair>` in TModel `<tm.modelName>`, a corresponding `Define` value doesn\'t exist for `<defLoc>` (`defLoc`), but it does for `<defLocs>`.";

        usesAtUseLoc = [u | u <- tm.uses, useLoc == u.occ];
        defsAtDefLoc = [d | d <- tm.defines, defLoc == d.defined];
        reachable = (u: scopeGraph.lookup(u) | u <- usesAtUseLoc);
        if (u <- usesAtUseLoc, d <- defsAtDefLoc, d.defined in reachable[u]) {

            assert u.id == d.id :
                "Expected: For each pair in `tm.useDef`, the corresponding `Use` `u` and `Define` `d` have equal `id` fields. " +
                "Actual: For `<pair>` in TModel `<tm.modelName>`, `<u.id>` (`u.id`) isn\'t equal to `<d.id>` (`d.id`).";

            assert u.orgId == d.orgId :
                "Expected: For each pair in `tm.useDef`, the corresponding `Use` `u` and `Define` `d` have equal `orgId` fields. " +
                "Actual: For `<pair>` in TModel `<tm.modelName>`, `<u.orgId>` (`u.orgId`) isn\'t equal to `<d.orgId>` (`d.orgId`).";

            assert d.idRole in u.idRoles :
                "Expected: For each pair in `tm.useDef`, the corresponding `Use` `u` and `Define` `d` have compatible roles. " +
                "Actual: For `<pair>` in TModel `<tm.modelName>`, `<u.idRoles>` (`u.idRoles`) doesn\'t contain `<d.idRole>` (`d.idRole`).";

        } else {

            assert false : 
                "Expected: For each `\<useLoc, defLoc\>` in `tm.useDef`, `defLoc` is reachable from `useLoc` in the scope graph. " +
                "Actual: For `<pair>` in TModel `<tm.modelName>`, `<defLoc>` (`defLoc`) isn\'t reachable from `<useLoc>` (`useLoc`), but `<reachable>` are.";
        }
    }
}

@memo
private DefInfo newDefInfo(AType t, map[str, value] keywordParameters) {
    return setKeywordParameters(defType(t), keywordParameters);
}

// Implementation of the Solver data type: a collection of call backs

Solver newSolver(Tree pt, TModel tm){
    return newSolver(("newSolver": pt), tm);
}

Solver newSolver(map[str,Tree] namedTrees, TModel tm){

    // Configuration (and related state)

    //bool logSolverSteps = tm.config.logSolverSteps;
    //bool logSolverIterations = tm.config.logSolverIterations;
    //bool logAttempts = tm.config.logAttempts;
    //bool logTModel = tm.config.logTModel;
    //bool logTime = tm.config.logTime;

    //int solverStarted = cpuTime();
// println("newSolver: <size(tm.facts)> facts"); iprintln(tm.facts, lineLimit=10000); iprintln(tm.specializedFacts);
// println("newSolver: <size(tm.calculators)> calculators"); iprintln(tm.calculators, lineLimit=10000);
   
    str(str) normalizeName  = defaultNormalizeName;
    bool(AType,AType) isSubTypeFun = defaultIsSubType;

    AType(AType,AType) getLubFun = defaultGetLub;

    AType theMinAType = atypeList([]);
    AType theMaxAType = atypeList([]);

    bool defaultMayOverload(set[loc] defs, map[loc, Define] defines) = false;

    bool (set[loc] defs, map[loc, Define] defines) mayOverloadFun = defaultMayOverload;

    AType (Tree subject, AType def, AType ins, AType act, Solver s) instantiateTypeParameters = defaultInstantiateTypeParameters;

    tuple[list[str] typeNames, set[IdRole] idRoles] (AType atype) getTypeNamesAndRole = defaultGetTypeNamesAndRole;

    AType (Define containerDef, str selectorName, set[IdRole] idRolesSel, Solver s) getTypeInTypeFromDefineFun = defaultGetTypeInTypeFromDefine;

    AType(AType containerType, Tree selector, loc scope, Solver s) getTypeInNamelessTypeFun = defaultGetTypeInNamelessType;

    list[loc](list[loc] defs, TModel tm) filterUnused = defaultFilterUnused;

    map[loc,loc] logical2physical = tm.logical2physical;

    map[PathRole, rel[loc,loc]] pathsByPathRole = ();

    void configTypePal(TypePalConfig tc){

        normalizeName = tc.normalizeName;
        isSubTypeFun = tc.isSubType;
        getLubFun = tc.getLub;
        mayOverloadFun = tc.mayOverload;
        getLubDefined = false;
        try {
            getLubFun(atypeList([]), atypeList([]));
            getLubDefined = true;
        }  catch TypePalUsage(_): {
            getLubDefined = false;
        }

        try {
            theMinAType = tc.getMinAType();
        } catch TypePalUsage(_):{
            if(getLubDefined) throw TypePalUsage("`getMinAType` should be defined when `getLub` is used");
        }

        try {
            theMaxAType = tc.getMaxAType();
        } catch TypePalUsage(_):{
            if(getLubDefined) throw TypePalUsage("`getMaxAType` should be defined when `getLub` is used");
        }

        instantiateTypeParameters = tc.instantiateTypeParameters;
        getTypeNamesAndRole = tc.getTypeNamesAndRole;
        getTypeInTypeFromDefineFun = tc.getTypeInTypeFromDefine;
        getTypeInNamelessTypeFun = tc.getTypeInNamelessType;
        filterUnused = tc.filterUnused;
    }

    TypePalConfig solver_getConfig() = tm.config;

    map[loc, AType] solver_getFacts() = facts;

    Paths solver_getPaths() = tm.paths;

    map[PathRole,rel[loc,loc]] solver_getPathsByPathRole() = pathsByPathRole;

     loc getLogicalLoc(Tree t){
        l = getLoc(t);
        return l in physical2logical ? physical2logical[l] : l;
     }

     loc getLogicalLoc(loc l){
        return l in physical2logical ? physical2logical[l] : l;
     }

     default loc getLogicalLoc(value v){
        throw IllegalArgument(v);
     }

     loc getPhysicalLoc(loc l){
        return l in logical2physical ? logical2physical[l] : l;
     }

     default  &T getPhysicalLoc(&T v){
        return visit(v){
            case loc l => getPhysicalLoc(l)
        }
     }

    //value _getStore(str key) = tm.store[key];
    //
    //value _putStore(str key, value val) {
    //    tm.store[key] = val;
    //    return val;
    //}

    void solver_push(str key, value val){
        if(key in tm.store && list[value] old := tm.store[key]){
           tm.store[key] = val + old;
        } else {
           tm.store[key] = [val];
        }
    }

    value solver_pop(str key){
        if(key in tm.store && list[value] old := tm.store[key], size(old) > 0){
           pval = old[0];
           tm.store[key] = tail(old);
           return pval;
        } else {
           throw TypePalUsage("Cannot pop from empty stack for key `<key>`");
        }
    }

    value solver_top(str key){
        if(key in tm.store && list[value] old := tm.store[key], size(old) > 0){
           return old[0];
        } else {
           throw TypePalUsage("Cannot get top from empty stack for key `<key>`");
        }
    }

    list[value] solver_getStack(str key){
        if(key in tm.store && list[value] old := tm.store[key]){
            return old;
        }
        return [];
    }

    void solver_clearStack(str key){
        tm.store[key] = [];
    }

    // State of Solver

    map[loc, AType] facts = ();
    map[loc, AType] specializedFacts = ();
    map[loc, set[loc]] specializedDefs = (); // Definitions that remain after specializing the type of an overloaded use

    set[Define] defines = {};

    map[loc, Define] definitions = ();

    set[Calculator] calculators = tm.calculators;
    set[Calculator] calculatorJobs = {};
    map[loc, set[Calculator]] triggersCalculator = ();

    set[Requirement] requirements = tm.requirements;
    set[Requirement] requirementJobs = {};
    map[loc, set[Requirement]] triggersRequirement = ();

    set[Use] usesWithoutDefs = {*tm.uses};
    rel[Use, set[loc]] usesWithoutFact = {};

    set[loc] activeTriggers = {};

    map[loc, set[Use]] def2uses = ();
    map[loc, set[loc]] definedBy = ();
    set[Use] openUses = {};
    set[Use] notYetDefinedUses = {};
    set[loc] doubleDefs = {};

    map[loc, AType] bindings = ();
    list[Message] messages = [];
    list[FailMessage] failMessages = [];

    map[loc,loc] physical2logical = invertUnique(tm.logical2physical);

    set[ReferPath] referPaths = tm.referPaths;

    // Debugging
    bool checkDependencies = false;
    value currentAction  = 0;
    rel[loc,loc] calcDeps = {};
    rel[loc,loc] reqDeps = {};
    rel[loc,loc] alreadyReportedDeps = {};
    if(checkDependencies){
        calcDeps = {*{<def.defined, d> | loc d <- getDefInfoDependencies(def.defInfo)} | Define def <- tm.defines }
                   + getCalculatorDependencies(calculators);
        calcDeps = getPhysicalLoc(calcDeps)+;
        println("calcDeps:"); iprintln(calcDeps);
        reqDeps =  getPhysicalLoc(getRequirementDependencies(requirements))+;
        println("reqDeps:"); iprintln(reqDeps);
    }
    void checkDeps(list[loc] ls){
         if(checkDependencies){
            for(loc l <- ls) checkDep(l);
         }
    }

    void checkDep(loc l){
        if(checkDependencies){
            if(Calculator calc := currentAction, !(calc is calcLub)){
                for(loc s <-  getCalcSrcs(calc)){
                    s = getPhysicalLoc(s);
                    if(<s, l> notin calcDeps && <s, l> notin alreadyReportedDeps){
                        alreadyReportedDeps += <s,l>;
                        println("*** undeclared dependency
                                '    from <s> 
                                '    to <l>:
                                '    <calc>");
                    }
                }
            } else if(Requirement req := currentAction){
                s = getPhysicalLoc(getReqSrc(req));
                if(<s, l> notin reqDeps && <s, l> notin alreadyReportedDeps){
                        alreadyReportedDeps += <s,l>;
                        println("*** undeclared dependency
                                '    from <s> 
                                '    to <l>:
                                '    <req>");
                    }
            }
        }
    }

     // Error reporting

    bool solver_report(FailMessage fmsg){
        if(getName(fmsg) == "fm_error"){
           throw checkFailed([fmsg]);
        } else {
            failMessages += fmsg;
            return true;
        }
    }

    bool solver_reports(list[FailMessage] fmsgs){
        if (fmsgs == []) {
            return true;
        }
        if(any(fmsg <- fmsgs, getName(fmsg) == "fm_error")){
            throw checkFailed(fmsgs);
        } else {
            failMessages += fmsgs;
            return true;
        }
    }

    void solver_addMessages(list[Message] msgs){
        failMessages += [ convert(msg) | msg <- msgs ];
    }

    bool solver_reportedErrors(){
        return isEmpty(failMessages) ? false : any(fm <- failMessages, getName(fm) == "fm_error");
    }

    // ---- Register triggers

    void registerCalc(Calculator calc){
        for(dep <- dependsOn(calc)) triggersCalculator[dep] = (triggersCalculator[dep] ? {}) + {calc};
    }

    void registerReq(Requirement req){
        for(dep <- req.dependsOn) triggersRequirement[dep] = (triggersRequirement[dep] ? {}) + {req};
    }

    void addActiveTrigger(loc trigger){
        activeTriggers += trigger;
    }

    void clearActiveTriggers(){
        activeTriggers = {};
    }

    // ---- fire triggers when the type of a location comes available

    void fireTrigger(loc _trigger){
        return;
        
        // if(trigger in activeTriggers) return;
        // addActiveTrigger(trigger);

        // for(Calculator calc <- (triggersCalculator[trigger] ? {}) && calc in calculators){
        //     evalOrScheduleCalc(calc);
        // }

        // for(Requirement req <- triggersRequirement[trigger] ? {} && req in requirements){
        //     evalOrScheduleReq(req);
        // }

        // for(Use u <- (def2uses[trigger] ? {})){
        //     foundDefs = definedBy[u.occ];
        //     if({def} := foundDefs, def in facts){
        //         openUses -= u;
        //         addFact(u.occ, facts[def]);
        //         fireTrigger(u.occ);
        //     } else {
        //         if(all(def <- foundDefs, def in facts)){
        //            openUses -= u;
        //            addFact(u.occ, overloadedAType({<def, definitions[def].idRole, instantiate(facts[def])> | loc def <- foundDefs}));
        //            fireTrigger(u.occ);
        //         }
        //     }
        // }
    }

    // ---- Job management ----------------------------------------------------

    void solvedCalc(Calculator calc){
        calculators -= calc;
        calculatorJobs -= calc;
        // println("solvedCalc: <calc>"); iprintln(facts);iprintln(specializedFacts);
    }

    void solvedReq(Requirement req){
        requirements -= req;
        requirementJobs -= req;
        // println("solvedReq: <req>"); iprintln(facts);iprintln(specializedFacts);
    }

    // ---- Add a fact --------------------------------------------------------

    AType addFact(loc l, AType atype){
        iatype = instantiate(atype);
        //if(l in facts) specializedFacts[l] = iatype; else facts[l] = iatype;
        addFactUninstantiated(l, iatype);
        return iatype;
    }

    void addFactUninstantiated(loc l, AType atype){
        // println("ADD FACT: <l> -- <atype><l in facts ? " *** <facts[l]>" : "">");
        facts[l] = atype;
    }

    // ---- evaluating a Define -----------------------------------------------
    // - amounts to creating a new calculator to compute the defined type

    void evalDef(<loc scope, str id, str orgId, IdRole idRole, /*int uid,*/ loc defined, DefInfo defInfo: noDefInfo()>) { }

    void evalDef(<loc scope, str id, str orgId, IdRole idRole, /*int uid,*/ loc defined, DefInfo defInfo: defType(value tp)>) {
        if(AType atype := tp){
            if(solver_isFullyInstantiated(atype)){
                addFactUninstantiated(defined, atype);
            } else {
                calculators += calcType(defined, atype);
            }
        } else if(Tree from := tp){
            fromLoc = getLogicalLoc(from);
            if(fromLoc in facts){
                addFactUninstantiated(defined, facts[fromLoc]);
            } else {
                calculators += calcLoc(defined, [fromLoc]);
            }
        }
    }

    void evalDef(<loc scope, str id, str orgId, IdRole idRole, /*int uid,*/ loc defined, DefInfo defInfo: defTypeCall(list[loc] dependsOn, AType(Solver tm) getAType)>){
        calculators += calc(id, defined, dependsOn, getAType);
    }

    void evalDef(<loc scope, str id, str orgId, IdRole idRole, /*int uid,*/ loc defined, DefInfo defInfo: defTypeLub(list[loc] dependsOn, list[loc] defines, list[AType(Solver tm)] getATypes)>){
        calculators += calcLub(id, defines, dependsOn, getATypes);
    }

    list[loc] getDependencies(AType atype){
        list[loc] deps = [];
        visit(atype){
            case tvar(loc src) : deps += src;
        };
        return deps;
    }

    // ---- Evaluate/schedule calculators -------------------------------------

    void evalOrScheduleCalc(Calculator calc){
        try {
            if(evalCalc(calc)){
                solvedCalc(calc);
            } else {
                scheduleCalc(calc);
            }
         } catch checkFailed(list[FailMessage] fmsgs): {
            failMessages += fmsgs;
            solvedCalc(calc);
         }
    }

    void scheduleCalc(Calculator calc, list[loc] dependsOn){
        if(calc in calculators && calc notin calculatorJobs /*&& calc notin solvedCalculatorJobs*/){
            nAvailable = 0;
            for(dep <- dependsOn) { if(dep in facts) nAvailable += 1; }
            enabled = nAvailable == size(dependsOn);
            if(enabled) calculatorJobs += calc;
        }
    }

    void scheduleCalc(calc:calcType(loc src, AType atype)){
        dependsOn = getDependencies(atype) - src; // <===
        scheduleCalc(calc, dependsOn);
    }

    void scheduleCalc(calc:calcLoc(loc src, [loc from])){
        scheduleCalc(calc, [from]);
    }

    void scheduleCalc(calc: calc(str cname, loc src, list[loc] dependsOn, AType(Solver s) getAType)){
        scheduleCalc(calc, dependsOn);
    }

    void scheduleCalc(calc: calcLub(str cname, list[loc] srcs, list[loc] dependsOn, list[AType(Solver s)] getATypes)){
        scheduleCalc(calc, []);
    }

    //map[Calculator, int] calculatorAttempts = ();

    bool evalCalc(calc: calcType(loc src, AType atype)){
        currentAction = calc;
        try {
            iatype = addFact(src, atype);
            fireTrigger(src);
            if(tvar(l) := iatype){
                addFactUninstantiated(l, facts[src]);
                fireTrigger(l);
            }
            return true;
        } catch TypeUnavailable(): return false; /* cannot yet compute type */
    }

    bool evalCalc(calc: calcLoc(loc src, [loc from])){
        currentAction = calc;
        try {
            addFactUninstantiated(src, solver_getType(from));
            fireTrigger(src);
            return true;
        } catch TypeUnavailable(): /*return false*/; /* cannot yet compute type */
        return false; // TODO placed return here due to bug in compiler
    }

    bool evalCalc(calc:calc(str cname, loc src, list[loc] dependsOn,  AType(Solver tm) getAType)){
        currentAction = calc;
        if(allDependenciesKnown(dependsOn, calc.eager)){
            try {
                addFact(src, getAType(thisSolver));
                bindings2facts(bindings);
                fireTrigger(src);
                return true;
            } catch TypeUnavailable(): return false; /* cannot yet compute type */
        }
        return false;
    }

    bool evalCalc(calc: calcLub(str cname, list[loc] defines, list[loc] dependsOn, list[AType(Solver tm)] getATypes)){
        currentAction = calc;
        try {
            known = for(getAType <- getATypes){
                        try {
                            tp = getAType(thisSolver);
                            // If the type is overloaded pick the one for a variable
                            if(overloadedAType(rel[loc, IdRole, AType] overloads) := tp){
                                for(<loc _, IdRole idRole, AType tp1> <- overloads){
                                    if(idRole == variableId()){
                                        tp = tp1; break;
                                    }
                                }
                            }
                            append instantiate(tp);
                        } catch TypeUnavailable(): /* type not yet known, continue with others */ ;
                    }

            nknown = size(known);
            if(nknown >= 1){
                tp = simplifyLub(known);
                for(loc def <- defines) {
                    addFactUninstantiated(def, tp);
                }

                if(nknown == size(getATypes)) {
                    for(loc def <- defines) { fireTrigger(def); }
                    return true;
                }
            }
        } catch TypeUnavailable(): return false; /* cannot yet compute type */

        return false;
    }

    default bool evalCalc(Calculator calc) {
        throw TypePalInternalError("evalCalc cannot handle <calc>");
    }

    // ---- evaluate/schedule requirements ------------------------------------

     void evalOrScheduleReq(Requirement req){
        try {
            if(allDependenciesKnown(req.dependsOn, req.eager) && evalReq(req)){
                solvedReq(req);
            } else {
                scheduleReq(req);
            }
        } catch checkFailed(list[FailMessage] fmsgs): {
            failMessages += fmsgs;
            solvedReq(req);
        }
     }

    void scheduleReq(Requirement req){
        if(req in requirements && req notin requirementJobs /*&& req notin solvedRequirementJobs*/){
           nAvailable = 0;
           for(dep <- req.dependsOn) { if(dep in facts) nAvailable += 1; }

           enabled = nAvailable == size(req.dependsOn);
           if(enabled) requirementJobs += req;
       }
    }

    //map[Requirement, int] requirementAttempts = ();

    bool evalReq(req:reqEqual(str rname, value l, value r, list[loc] dependsOn, FailMessage fm)){
        currentAction = req;
        try {
            if(!solver_equal(solver_getType(l), solver_getType(r))) { failMessages += fm; }
            return true;
        } catch TypeUnavailable(): return false;
    }

    bool evalReq(req:reqComparable(str rname, value l, value r, list[loc] dependsOn, FailMessage fm)){
        currentAction = req;
        try {
            if(!solver_comparable(solver_getType(l), solver_getType(r))) { failMessages += fm; }
            return true;
        } catch TypeUnavailable(): return false;
    }

    bool evalReq(req:reqSubtype(str rname, value l, value r, list[loc] dependsOn, FailMessage fm)){
        currentAction = req;
        try {
            if(!solver_subtype(solver_getType(l), solver_getType(r))) { failMessages += fm; }
            return true;
        } catch TypeUnavailable(): return false;
    }

    bool evalReq(req:reqUnify(str rname, value l, value r, list[loc] dependsOn, FailMessage fm)){
        currentAction = req;
        try {
            if(!solver_unify(solver_getType(l), solver_getType(r))) { failMessages += fm; }
            return true;
        } catch TypeUnavailable(): return false;
    }

    bool evalReq(req:reqError(loc src, list[loc] dependsOn, FailMessage fm)){
        currentAction = req;
        failMessages += fm;
        return true;
    }

    bool evalReq(req:reqErrors(loc src, list[loc] dependsOn, list[FailMessage] fms)){
        currentAction = req;
        failMessages += fms;
        return true;
    }

    bool evalReq(req:req(str rname, loc src,  list[loc] dependsOn, void(Solver s) preds)){
        currentAction = req;
        try {
            preds(thisSolver);
            bindings2facts(bindings);
            solvedReq(req);
            return true;
        } catch TypeUnavailable(): return false;
    }

    // Handle bindings resulting from unification

    // The binding of a type variable that occurs inside the scope of that type variable can be turned into a fact
    void bindings2facts(map[loc, AType] bindings){
        if(!isEmpty(bindings)){
            for(loc b <- bindings){
               addFact(b, bindings[b]);
               fireTrigger(b);
            }
        }
    }

    // The "run-time" functions that can be called from requirements and calculators

    @doc{
    .Synopsis
    Get type of a tree as inferred by specified type checker

    .Description
    xxx
    }
    //@memo
    AType solver_getType(value v){
        try {
            switch(v){
                case Tree tree:   {
                    loc l = getLogicalLoc(tree);
                    checkDep(l);
                    return instantiate(findType(l));
                }
                case tvar(loc l): return facts[getLogicalLoc(l)];
                case AType atype: return instantiate(atype);
                case loc l: {
                        l = getLogicalLoc(l);
                        checkDep(l);
                        return l in specializedFacts ? specializedFacts[l] : facts[l];
                }
                case defType(value v) : if(AType atype := v) return atype; else if(Tree tree := v) return instantiate(findType(getLogicalLoc(tree)));
                case Define def:  {
                    checkDeps(getDefInfoDependencies(def.defInfo));
                    return solver_getType(def.defInfo);
                }
                case defTypeCall(list[loc] deps, AType(Solver s) getAType): {
                    checkDeps(deps);
                    return getAType(thisSolver);
                }
                case defTypeLub(list[loc] dependsOn, list[loc] _, list[AType(Solver s)] getATypes):{
                    checkDeps(dependsOn);
                    return solver_lubList([getAType(thisSolver) | AType(Solver s) getAType <- getATypes]); //throw "Cannot yet handle defTypeLub in getType";
                }
                default:
                    throw "getType cannot handle <v>";
            }

        } catch NoSuchKey(_):
           throw TypeUnavailable();
        throw "getType cannot return type for <v>";
    }

     AType getTypeInScopeFromName0(str name, loc scope, set[IdRole] idRoles){
        u = use(name, name, anonymousOccurrence, scope, idRoles);
        foundDefs = scopeGraph.lookup(u);
        if({def} := foundDefs){
            return instantiate(facts[def]);
        } else {
          if(mayOverloadFun(foundDefs, definitions)){
            overloads = {<d, idRole, instantiate(facts[d])> | loc d <- foundDefs, IdRole idRole := definitions[d].idRole, idRole in idRoles};
            return overloadedAType(overloads);
          } else {
              doubleDefs += foundDefs;             
              msgs = [error(d1, "Double declaration of `<u.orgId>`",
                            causes=[info("Other declaration of `<u.orgId>`", d2) | d2 <- foundDefs, d2 != d1 ]) 
                     | d1 <- foundDefs
                     ];
              solver_reports(msgs);
          }
        }
        throw TypeUnavailable();
    }

    //@memo
    AType solver_getTypeInScopeFromName(str name, loc scope, set[IdRole] idRoles){
        try {
            return getTypeInScopeFromName0(name, getLogicalLoc(scope), idRoles);
        }
        catch NoSuchKey(value _):
            throw TypeUnavailable();
        catch NoBinding():
            throw TypeUnavailable();
    }

    AType getTypeInScope0(Tree occ, loc scope, set[IdRole] idRoles){
        orgId = "<occ>";
        id = normalizeName(orgId);
        u = use(id, orgId, getLoc(occ), scope, idRoles);
        foundDefs = scopeGraph.lookup(u);
        if({loc def} := foundDefs){
            try {
                AType fact = instantiate(facts[def]);
                addUse({def}, u);
                return fact;
            } catch NoSuchKey(_):
                throw TypeUnavailable();
        } else {
          if(mayOverloadFun(foundDefs, definitions)){
            try {
                overloads = {<d, idRole, instantiate(facts[d])> | d <- foundDefs, idRole := definitions[d].idRole, idRole in idRoles};
                addUse(overloads<0>, u);
                return overloadedAType(overloads);
            } catch NoSuchKey(_):
                 throw TypeUnavailable();
          } else {
             doubleDefs += foundDefs;
             msgs = [error( getLoc(occ), "Double declaration of `<u.orgId>` is applicable here", 
                            causes=[info("Applicable declaration of `<u.orgId>`", d2) | d2 <- foundDefs ]) 
                     ];
             solver_reports(msgs);
          }
        }
        throw TypeUnavailable();
    }

    //@memo
    AType solver_getTypeInScope(Tree occ, loc scope, set[IdRole] idRoles){
        try {
            return getTypeInScope0(occ, getLogicalLoc(scope), idRoles);
        }
        catch NoSuchKey(_):
            throw TypeUnavailable();
        catch NoBinding():
            throw TypeUnavailable();
    }

    void addUse(set[loc] defs, Use u){
        usesWithoutFact += <u, defs>;
        for(loc def <- defs){
            if(u.occ in definedBy){  // TODO is this isContainedIn safe to use?
                if(!any(loc d <- definedBy[u.occ], isContainedIn(d, def))){
                     definedBy[u.occ] += {def};
                }
            } else {
                definedBy[u.occ] = {def};
            }
            if(def in def2uses){
                def2uses[def] += {u};
            } else {
                def2uses[def] = {u};
            }
        }
    }

    AType solver_all_getTypeInType(value container, Tree selector, set[IdRole] idRolesSel, loc scope){
        if(Tree tcontainer := container){
            return solver_getTypeInType(tcontainer, selector, idRolesSel, scope);
        } else if(AType atype := container ){
            return getTypeInType(atype, selector, idRolesSel, scope);
        } else {
            throw "getTypeInType should be called with Tree or AType argument";
        }
    }

    AType solver_getTypeInType(Tree container, Tree selector, set[IdRole] idRolesSel, loc scope){
        try {
            return getTypeInType(solver_getType(getLogicalLoc(container)), selector, idRolesSel, scope);
        }
        catch NoSuchKey(_):
            throw TypeUnavailable();
        catch NoBinding():
            throw TypeUnavailable();
    }

    AType getTypeInType(AType containerType, Tree selector, set[IdRole] idRolesSel, loc scope){
        if(!solver_isFullyInstantiated(containerType)){
            throw TypeUnavailable();
        }
        containerType = instantiate(containerType);
        selectorLoc = getLogicalLoc(selector);
        selectorOrgName = "<selector>";
        selectorName = normalizeName(selectorOrgName);
        scope = getLogicalLoc(scope);

        selectorUse = use(selectorName, selectorOrgName, selectorLoc, scope, idRolesSel);
        if(overloadedAType(rel[loc, IdRole, AType] overloads) := containerType){
            rel[loc, IdRole, AType]  valid_overloads = {};
            for(<key, role, tp> <- overloads){
                try {
                    selectorType = getTypeInType(tp, selector, idRolesSel, scope);
                    valid_overloads += <key, role, selectorType>;
                } catch checkFailed(list[FailMessage] _): ; // do nothing and try next overload
                  catch NoBinding(): ; // do nothing and try next overload
            }
            if(isEmpty(valid_overloads)){
                solver_report(error(selector, "Cannot access field on overloaded type %t", containerType));
            } else if({<loc key, IdRole idr, AType tp>} := valid_overloads){
                if(idr in idRolesSel) addUse({key}, selectorUse);
                addFact(selectorLoc, tp);
                fireTrigger(selectorLoc);
                return tp;
            } else {
                for(<loc key, IdRole idr, AType _> <- valid_overloads){
                    if(idr in idRolesSel)  addUse({key}, selectorUse);
                }
                tp2 = overloadedAType(valid_overloads);
                addFact(selectorLoc, tp2);
                fireTrigger(selectorLoc);
                return tp2;
            }
        }
        <containerNames, containerRoles> = getTypeNamesAndRole(containerType);
        ncontainerNames = size(containerNames);
        if(ncontainerNames > 0){
            rel[loc,IdRole,AType] valid_overloads = {};

            int i = 0;
            some_accessible_def = false;
            while(i < ncontainerNames){
                containerName = containerNames[i];
                i += 1;
                all_definitions = solver_getDefinitions(containerName, scope, containerRoles);
                some_accessible_def = some_accessible_def || !isEmpty(all_definitions);
                for(containerDef <- all_definitions){
                    try {
                        selectorType = getTypeInScope0(selector, containerDef.defined, idRolesSel);
                        valid_overloads += <containerDef.defined, containerDef.idRole, instantiateTypeParameters(selector, solver_getType(containerDef.defInfo), containerType, selectorType, thisSolver)>;
                     }
                       catch NoSuchKey(_):
                            ;
                       catch NoBinding(): {
                            try {
                                selectorType = getTypeInTypeFromDefineFun(containerDef, selectorName, idRolesSel, thisSolver);
                                valid_overloads += <containerDef.defined, containerDef.idRole, instantiateTypeParameters(selector, solver_getType(containerDef.defInfo), containerType, selectorType, thisSolver)>;
                            }
                              catch NoBinding():
                                ;
                        }
                 }
                 if(isEmpty(valid_overloads)){
                     if(i == ncontainerNames){
                        if(some_accessible_def)
                            solver_report(error(selector, "No definition found for %v %q in type %t", intercalateOr([prettyRole(idRole) | idRole <- idRolesSel]), "<selector>", containerType));
                        else
                            solver_report(error(selector, "No definition for type %t is available here", containerType));
                     }
                  } else if({<loc key, IdRole idr, AType tp>} := valid_overloads){
                    if(idr in idRolesSel) addUse({key}, selectorUse);
                    addFact(selectorLoc, tp);
                    fireTrigger(selectorLoc);
                    return tp;
                 } else {
                    for(<loc key, IdRole idr, AType _> <- valid_overloads){
                        if(idr in idRolesSel)  addUse({key}, selectorUse);
                    }
                    tp2 = overloadedAType(valid_overloads);
                    addFact(selectorLoc, tp2);
                    fireTrigger(selectorLoc);
                    return tp2;
                 }
            }
         } else {
            try {
                tp2 = getTypeInNamelessTypeFun(containerType, selector, scope, thisSolver);
                addFact(selectorLoc, tp2);
                fireTrigger(selectorLoc);
                return tp2;
            } catch NoBinding(): {
                solver_report(error(selector, "No definition for %q in type %t", "<selector>", containerType));
            }
         }
        throw checkFailed([error(selector, "getTypeInType")]);
    }

    rel[str id, AType atype] solver_getAllDefinedInType(AType containerType, loc scope, set[IdRole] idRoles){
        scope = getLogicalLoc(scope);
        <containerNames, containerRoles> = getTypeNamesAndRole(containerType);
        if(!isEmpty(containerNames)){
            containerName = containerNames[0];
            results = {};
            try {
                for(containerDef <- solver_getDefinitions(containerName, scope, containerRoles)){
                    results += { <id, solver_getType(defInfo)> |  <str id, str _orgId, IdRole idRole, loc _, DefInfo defInfo> <- defines[containerDef.defined] ? {}, idRole in idRoles };
                }
                return results;
             } catch AmbiguousDefinition(set[loc] foundDefs): {
                doubleDefs += foundDefs;
                messages += [error("Double declaration of `<getOrgId(definitions[d1])>`", d1, 
                                       causes=[info("Other declaration of `<getOrgId(definitions[d2])>`", d2) | d2 <- foundDefs, d2 != d1 ]) 
                            | d1 <- foundDefs
                            ];
                return results;
             }
         } else {
            throw TypePalUsage("`getAllDefinedInType` is only defined on a named type, found `<prettyAType(containerType)>`");
         }
    }

    set[Define] solver_getDefinitions(str id, loc scope, set[IdRole] idRoles){
        scope = getLogicalLoc(scope);
        try {
            foundDefs = scopeGraph.lookup(use(id, id, anonymousOccurrence, scope, idRoles));
            if({def} := foundDefs){
               return {definitions[def]};
            } else {
              if(mayOverloadFun(foundDefs, definitions)){
                return {definitions[def] | def <- foundDefs};
              } else {
                throw AmbiguousDefinition(foundDefs);
              }
            }
         } catch NoSuchKey(_):
                 throw TypeUnavailable();
           catch NoBinding(): {
                return {};
           }
    }

    set[Define] solver_getAllDefines() = tm.defines;

    Define solver_getDefine(loc l) = definitions[getLogicalLoc(l)];

    rel[loc,loc] solver_getUseDef()
        = { *{<u, resolveDef(d)> | loc d <- definedBy[u]} | loc u <- definedBy };

    loc resolveDef(loc def)
        =  tm.define2id[tm.logical2physical[def] ? def] ? def;

    bool solver_isContainedIn(loc inner, loc outer)
        = isContainedIn(inner, outer, logical2physical);

    bool solver_isBefore(loc l, loc r)
        = isBefore(l, r, logical2physical);

    loc solver_toPhysicalLoc(loc l)
        = l in logical2physical ? logical2physical[l] : l;

    // ---- resolvePath -------------------------------------------------------

    bool resolvePaths(){
        newPaths = {};
        referPaths = tm.referPaths;
        for(ReferPath rp <- referPaths){
            try {
                if(referToDef(Use u, PathRole _) := rp){
                    foundDefs = scopeGraph.lookup(u);
                    if({loc def} := foundDefs){
                       definedBy[u.occ] = foundDefs;
                       newPaths += {<u.scope, rp.pathRole, def>};
                    } else {
                        causes = [ info("Definition of `<u.id>`", d) | d <- foundDefs ];
                        messages += error("Name `<u.id>` is ambiguous", u.occ, causes=causes);
                    }
                    referPaths -= {rp};
                } else {
                    containerType = solver_getType(rp.occ);
                    <containerNames, containerRoles> = getTypeNamesAndRole(containerType);
                    ncontainerNames = size(containerNames);
                    if(ncontainerNames > 0){
                        set[loc] found_scopes = {};

                        int i = 0;
                        some_accessible_def = false;
                        while(i < ncontainerNames){
                            containerName = containerNames[i];
                            i += 1;
                            all_definitions = solver_getDefinitions(containerName, rp.scope, containerRoles);
                            found_scopes = {containerDef.defined | containerDef <- all_definitions};

                             if(isEmpty(found_scopes)){
                                 if(i == ncontainerNames){
                                    solver_report(error(rp.occ, "No definition found for type %t", containerType));
                                 }
                              } else {
                                newPaths += {<rp.scope, rp.pathRole, fscope> | fscope <- found_scopes};
                                referPaths -= {rp};
                                break;
                             }
                        }
                     }
                }
             } catch:{
                ;/* ignore until end */
             }
        }
        newPaths = { tup | tup:<loc u, PathRole _, loc d> <- newPaths, u != d };
        tm.referPaths = referPaths;
        tm.paths += newPaths;

        initPathsByPathRole();
        updatePathsByPathRole(newPaths);
        return !isEmpty(newPaths);
    }

    void initPathsByPathRole() {
        if (!isEmpty(pathsByPathRole)) { // Already initialized
            return;
        }
        
        paths = tm.paths;
        if (isEmpty(paths)) { // Nothing to initialize
            return;
        }

        pathsByPathRole = (r: {} | <_, PathRole r, _> <- paths);
        for (PathRole r <- pathsByPathRole) {
            pathsByPathRole[r] = {<u, d> | <loc u, r, loc d> <- paths};
        }
        // That is, first compute the keys, and second compute the total
        // values. It seems to be significantly faster than computing keys
        // and total values together:
        // ```
        // pathsByPathRole = (r: {<u, d> | <loc u, r, loc d> <- paths} | <_, PathRole r, _> <- paths);
        // ```
        // It also seems to be significantly faster than computing keys
        // and partial values iteratively:
        // ```
        // pathsByPathRole = ();
        // for (<loc u, PathRole r, loc d> <- tm.paths) {
        //     pathsByPathRole[r] ? {} += {<u, d>};
        // }
        // ```
    }

    void updatePathsByPathRole(Paths newPaths) {
        for(<loc u, PathRole r, loc d> <- newPaths){
            pathsByPathRole[r] ? {} += {<u, d>};
        }
    }

    // ---- Resolve uses -------------------------------------------------------

    void resolveUses() {
        resolveUsesWithoutDefs();
        resolveUsesWithoutFact();
    }

    void resolveUsesWithoutDefs() {
        for (Use u <- usesWithoutDefs) {
            set[loc] defs = lookupOrDefault(u, {});
            if ({} == defs) {
                continue;
            } else if ({_} := defs || mayOverloadFun(defs, definitions)) {
                definedBy[u.occ] = defs;
                for (loc def <- defs) def2uses[def] = (def2uses[def] ? {}) + u;

                usesWithoutDefs -= u;
                usesWithoutFact += <u, defs>;
            } else {
                usesWithoutDefs -= u;
                messages += [error("Multiple declarations of `<u.orgId>` are applicable here", u.occ, 
                                    causes=[info("Declaration of `<u.orgId>`", def) | loc def <- defs]) 
                            ];
            }
        }
    }

    void resolveUsesWithoutFact() {
        usesWithoutFact = {entry | entry: <Use u, _> <- usesWithoutFact, u.occ notin facts};
        for (entry: <Use u, set[loc] defs> <- usesWithoutFact) {
            if (u.occ in facts) {
                usesWithoutFact -= entry;
            } else if ({loc def} := defs, def in facts) {
                addFact(u.occ, facts[def]);
                usesWithoutFact -= entry;
            } else if (!any(loc def <- defs, def notin facts)) {
                addFact(u.occ, overloadedAType({<def, definitions[def].idRole, instantiate(facts[def])> | loc def <- defs}));
                usesWithoutFact -= entry;
            }
        }
    }

    set[loc] lookupOrDefault(Use u, set[loc] \default) {
        try {
            return scopeGraph.lookup(u);
        } catch NoBinding(): {
            return \default;
        } catch TypeUnavailable(): {
            return \default;
        }
    }

    // ---- Illegal overloading -----------------------------------------------

    void checkIllegalOverloadingOfUnusedDefinitions() {
        map[str, set[Define]] definesById = Relation::index({<d.id, d> | Define d <- defines});
        for (str id <- definesById) {
            set[Define] definesOfId = definesById[id];

            // `id` can be illegally overloaded only if it isn't unique (i.e.,
            // it has at least two definitions).
            for (size(definesOfId) >= 2, Define d <- definesOfId, !isUsed(d)) {

                // Compute an overapproximation of the double declarations of
                // `d` using the cheap `bind`. If this overapproximation doesn't
                // contain double declarations, then the exact computation of
                // the double declarations using the expensive `lookup` isn't
                // needed and can be skipped. ASSUMPTION: `mayOverloadFun` is
                // downward-closed/monotonic.
                try {
                    set[loc] foundDefs = scopeGraph.bind(d.scope, d.id, {d.idRole});
                    if (size(foundDefs) <= 1 || mayOverloadFun(foundDefs, definitions)) {
                        continue;
                    }
                }
                catch NoBinding(): {;}
                catch TypeUnavailable(): {;}

                // Turn unused definition into use and check for double
                // declarations using scope graph lookup (i.e., not each
                // definition in `definesOfId` might be in scope of `d`).
                Use u = use(d.id, d.orgId, d.defined, d.scope, {d.idRole});
                try {
                    set[loc] foundDefs = scopeGraph.lookup(u);
                    if (size(foundDefs) > 1 && !mayOverloadFun(foundDefs, definitions)) {
                        doubleDefs += foundDefs;
                        messages += [error("Double declaration of `<u.orgId>`", d1, 
                                        causes=[info("Other declaration of `<u.orgId>`", d2) | d2 <- foundDefs, d2 != d1 ]) 
                                    | d1 <- foundDefs, isContainedIn(u.scope, definitions[d1].scope, logical2physical)
                                    ];
                    }
                }
                catch NoBinding(): {;}
                catch TypeUnavailable(): {;}
            }
        }
    }

    bool isUsed(Define d) {
        return d.defined in def2uses;
    }

    // ---- "equal" and "requireEqual" ----------------------------------------

    bool solver_equal(value given, value expected){
        givenType = theMinAType;
        expectedType = theMinAType;
        if(Tree tree := given){
            givenType = solver_getType(tree);
        } else if (AType tp := given){
            givenType = tp;
        } else {
            throw TypePalUsage("`equal` called with <given> and <expected>");
        }
        if(Tree tree := expected){
            expectedType = solver_getType(tree);
        } else if (AType tp := expected){
            expectedType = tp;
        } else {
            throw TypePalUsage("`equal` called with <given> and <expected>");
        }

        if(givenType == expectedType) return true;
        if(solver_isFullyInstantiated(givenType) && solver_isFullyInstantiated(expectedType)){
            return instantiate(unsetRec(givenType)) == instantiate(unsetRec(expectedType));
        } else
            throw TypeUnavailable();
    }

    void solver_requireEqual(value given, value expected, FailMessage fm) {
        if(!solver_equal(given, expected)) solver_report(fm);
    }

    // ---- "unify" and "requireUnify" ----------------------------------------

    bool solver_unify(value given, value expected){
        givenType = theMinAType;
        expectedType = theMinAType;
        if(Tree tree := given){
            givenType = solver_getType(tree);
        } else if (AType tp := given){
            givenType = tp;
        } else {
            throw TypePalUsage("`unify` called with <given> and <expected>");
        }
        if(Tree tree := expected){
            expectedType = solver_getType(tree);
        } else if (AType tp := expected){
            expectedType = tp;
        } else {
            throw TypePalUsage("`unify` called with <given> and <expected>");
        }

        return unify(givenType, expectedType);
    }

    void solver_requireUnify(value given, value expected, FailMessage fm){
        if(!solver_unify(given, expected)) solver_report(fm);
    }

    bool unify(AType given, AType expected){
        bool ok = false;
        <ok, bindings1> = unify(given, expected, bindings);
        if(ok){
            bindings += bindings1;
            return true;
        } else {
            return false;
        }
    }

    // Unification of two types, for now, without checks on variables
    tuple[bool, map[loc, AType]] unify(AType t1, AType t2, map[loc, AType] bindings){
        if(t1 == t2) return <true, bindings>;

        if(tvar(loc tv1) := t1){

            try {
                t11 = findType(tv1);
                if(t11 != t1){
                    if(tm.config.isSubType? && solver_subtype(t11, t1))
                        return <true, bindings>;
                    return unify(t11, t2, bindings);
                }
           } catch NoSuchKey(_):
                ; // unbound, so we will bind it

           return <true, (tv1 : t2) + bindings>;
        }

        if(tvar(loc tv2) := t2){
            try {
                t21 = findType(tv2);
                if(t21 != t2) {
                   if(tm.config.isSubType? && solver_subtype(t21, t2))
                    return <true, bindings>;
                   return unify(t21, t1, bindings);
                }
           } catch NoSuchKey(_):
                ;   // unbound, so we will bind it

           return <true, (tv2 : t1) + bindings>;
        }

        if(atypeList(atypes1) := t1){
           if(atypeList(atypes2) := t2){
              if(size(atypes1) == size(atypes2)){
                for(int i <- index(atypes1)){
                    <res, bindings1> = unify(atypes1[i], atypes2[i], bindings);
                    if(!res) return <res, bindings>;
                    bindings += bindings1;
                }
                return <true, bindings>;
              }
           }
           return <false, ()>;
        }

        // TODO:introducing lazyLub in unify is an interesting idea but is it correct?
        if(lazyLub(lubbables1) := t1 && lazyLub(_) !:= t2){
            for(lb <- toSet(lubbables1)){
                if(tvar(loc tv) := lb){
                   bindings += (tv : t2) + bindings;
                }
            }
            return <true, bindings>;
        }

        if(lazyLub(_) !:= t1 && lazyLub(lubbables2) := t2){
            for(lb <- toSet(lubbables2)){
                if(tvar(loc tv) := lb){
                   bindings += (tv : t1) + bindings;
                }
            }
            return <true, bindings>;
        }
        a1 = arity(t1); a2 = arity(t2);
        if(a1 != a2) return <false, bindings>;
        c1 = getName(t1); c2 = getName(t2);
        if(c1 != c2) return <false, bindings>;

        kids1 = getChildren(t1); kids2 = getChildren(t2);

        for(int i <- [0 .. a1]){
            if(AType k1 := kids1[i], AType k2 := kids2[i]){
                <res, bindings1> = unify(k1, k2, bindings);
                if(!res) return <res, bindings>;
                bindings += bindings1;
            } else {
                if( kids1[i] != kids2[i] ){
                    return <false, bindings>;
                }
            }
        }
        return <true, bindings>;
    }

    // ---- instantiate -------------------------------------------------------

     AType solver_instantiate(AType atype) = instantiate(atype);

    // ---- "subtype" and "requireSubType" ------------------------------------

    bool solver_subtype(value small, value large){
        smallType = theMinAType;
        largeType = theMinAType;
        if(Tree tree := small){
            smallType = solver_getType(tree);
        } else if (AType tp := small){
            smallType = tp;
        } else {
            throw TypePalUsage("`subtype` called with <small> and <large>");
        }
        if(Tree tree := large){
            largeType = solver_getType(tree);
        } else if (AType tp := large){
            largeType = tp;
        } else {
            throw TypePalUsage("`subtype` called with <small> and <large>");
        }

        if(solver_isFullyInstantiated(smallType) && solver_isFullyInstantiated(largeType)){
            return isSubTypeFun(smallType, largeType);
        } else {
            throw TypeUnavailable();
        }
    }

    void solver_requireSubType(value given, value expected, FailMessage fm){
        if(!solver_subtype(given, expected)) solver_report(fm);
    }

    // ---- "comparable" and "requireComparable" ------------------------------

    bool solver_comparable(value given, value expected){
        givenType = theMinAType;
        expectedType = theMinAType;
        if(Tree tree := given){
            givenType = solver_getType(tree);
        } else if (AType tp := given){
            givenType = tp;
        } else {
            throw TypePalUsage("`comparable` called with <given> and <expected>");
        }
        if(Tree tree := expected){
            expectedType = solver_getType(tree);
        } else if (AType tp := expected){
            expectedType = tp;
        } else {
            throw TypePalUsage("`comparable` called with <given> and <expected>");
        }
        if(givenType == expectedType) return true;
        if(solver_isFullyInstantiated(givenType) && solver_isFullyInstantiated(expectedType)){
            return isSubTypeFun(givenType, expectedType) || isSubTypeFun(expectedType, givenType);
        } else {
            throw TypeUnavailable();
        }
    }

    void solver_requireComparable(value given, value expected, FailMessage fm){
        if(!solver_comparable(given, expected)) solver_report(fm);
    }

    // ---- requireTrue and requireFalse --------------------------------------

    void solver_requireTrue(bool b, FailMessage fm){
        if(!b) solver_report(fm);
    }

    void solver_requireFalse(bool b, FailMessage fm){
        if(b) solver_report(fm);
    }

    // ---- lubList -----------------------------------------------------------

    AType solver_lubList(list[AType] atypes) = simplifyLub(atypes);

    // ---- lub ---------------------------------------------------------------

    AType solver_lub(value given, value expected){
        givenType = theMinAType;
        expectedType = theMinAType;
        if(Tree tree := given){
            givenType = solver_getType(tree);
        } else if (AType tp := given){
            givenType = tp;
        } else {
            throw TypePalUsage("`lub` called with <given> and <expected>");
        }
        if(Tree tree := expected){
            expectedType = solver_getType(tree);
        } else if (AType tp := expected){
            expectedType = tp;
        } else {
            throw TypePalUsage("`lub` called with <given> and <expected>");
        }
        return simplifyLub([givenType, expectedType]);
    }

    AType simplifyLub(list[AType] atypes) {
        AType lubbedType = theMinAType;
        list[AType]other = [];
        for(AType t <- atypes){
            if(solver_isFullyInstantiated(t)){
                lubbedType = getLubFun(lubbedType, t);
            } else {
                other += t;
            }
        }

        if(lubbedType != theMinAType){
            bindings1 = bindings;
            bindings = ();
            other = [t | AType t <- other, !unify(lubbedType, t)];
            for(loc b <- bindings){
                addFact(b, bindings[b]);
                fireTrigger(b);
            }
            bindings = bindings1;
        }
       res = lubbedType;
        switch(size(other)){
            case 0:  res = lubbedType;
            case 1:  res = lubbedType == theMinAType ? other[0] : lazyLub(lubbedType + other);
            default: res = lubbedType == theMinAType ? lazyLub(other) : lazyLub(lubbedType + other);
        }
        return res;
    }

    // ---- The "fact" assertion ----------------------------------------------

    void solver_fact(value v, AType atype){
        try {
            loc l = getLogicalLoc(v);
            addFact(l, atype);
            fireTrigger(l);
        } catch IllegalArgument(_): {
            throw TypePalUsage("First argument of `fact` should be `Tree` or `loc`, found `<typeOf(v)>`");
        }
    }

    // The type of an overloaded use can be specialized in several steps: first one or more alternatives 
    // are selected and then their types may be instantiated, e.g., instantiating type parameters.
    // Case in point, the call qbox(0) in:
    //  data QBox[&T] = qbox(&T v);
    //  QBox[int] qbox(int x) = qbox(0) when x < 0; 
    // After instantiation a type is no longer equal to the type of its definition, therefore keep track 
    // of the selected definitions in each step.
    void addSpecializedFact(loc l, AType atype){
        if(overloadedAType(rel[loc, IdRole, AType] overloads) := atype){
            specializedDefs[l] = overloads<0>;
        } else {
            defs = { *getDefsWithType(facts[l], atype) | l in facts }
                 + { *getDefsWithType(specializedFacts[l], atype) | l in specializedFacts };
            // When no alternative has this type, it is a further instantiation of the already selected definitions
            if(!isEmpty(defs)) specializedDefs[l] = defs;
        }
        specializedFacts[l] = atype;
    }

    set[loc] getDefsWithType(overloadedAType(rel[loc, IdRole, AType] overloads), AType atype)
        = { def | <def, _, otype> <- overloads, otype == atype };

    default set[loc] getDefsWithType(AType _, AType _) = {};

    void solver_specializedFact(value v, AType atype){
        try {
            loc l = getLogicalLoc(v);
             addSpecializedFact(l, atype);
        } catch IllegalArgument(_): {
            throw TypePalUsage("First argument of `specializedFact` should be `Tree` or `loc`, found `<typeOf(v)>`");
        }
    }

    bool allDependenciesKnown(set[loc] deps, bool eager){
        if(isEmpty(deps)) return true;
        if(eager) return all(dep <- deps, dep in facts);
        return all(dep <- deps, 
                   dep in facts,
                   solver_isFullyInstantiated(facts[dep]));
    }

    bool allDependenciesKnown(list[loc] deps, bool eager){
        if(isEmpty(deps)) return true;
        if(eager) return all(dep <- deps, dep in facts);
        return all(dep <- deps, 
                   dep in facts, 
                   solver_isFullyInstantiated(facts[dep]));
    }

    bool solver_isFullyInstantiated(AType atype){
        visit(atype){
            case tvar(loc tname): { tname = getLogicalLoc(tname);
                                    if(tname notin facts) return false;
                                    if(tvar(_) := facts[tname]) return false;
                                  }
            case lazyLub(list[AType] atypes):
                    if(!(isEmpty(atypes) || all(AType tp <- atype, solver_isFullyInstantiated(tp)))) return false;
            case overloadedAType(rel[loc, IdRole, AType] overloads):
                    if(!all(<_, _, tp> <- overloads, solver_isFullyInstantiated(tp))) return false;
        }
        return true;
    }

    // Find a (possibly indirectly defined) type for src
    AType findType(loc src){
        if(src in bindings){
            v = bindings[src];
            if(tvar(loc src1) := v && src1 != src && (src1 in bindings || src1 in facts)) return findType(src1);
            return v;
        }
        if(src in facts){
            v = src in specializedFacts ? specializedFacts[src] : facts[src];
            if(tvar(loc src1) := v && src1 != src && (src1 in bindings || src1 in facts)) return findType(src1);
            return v;
        }
       throw NoSuchKey(src);
    }

    // Substitute a type variable first using bindings, then facts; return as is when there is no binding
    AType substitute(tv: tvar(loc src)){
        if(src in bindings) { b = bindings[src]; return b == tv ? tv : substitute(b); }
        if(src in facts) { b = facts[src]; return b == tv ? tv : substitute(b); }
        return tv;
    }

    default AType substitute(AType atype){
            return atype;
    }

    // Recursively instantiate all type variables and lazyLubs in a type
    AType instantiate(AType atype){
      xx =
          visit(atype){
            case tv: tvar(_) => substitute(tv)
            case lazyLub(list[AType] atypes) : {
                list[AType] sbs = [substitute(tp) | AType tp <- atypes];
                insert simplifyLub(sbs);
                }
          };
      return xx;
    }

    /*
     *  run: validates an extracted TModel via constraint solving
     *
     */
    TModel solver_run(){
        tm = tm.config.preSolver(namedTrees, tm);

        configTypePal(tm.config);

        // Initialize local state of Solver

        facts = tm.facts;
        defines = tm.defines;
        definesAdded = false;
        definitions = tm.definitions;
        bindings = ();
        messages = tm.messages;
        failMessages = [];

        // resolvePaths();

        // Check that all uses have a definition and that all overloading is allowed

        // set[loc] actuallyUsedDefs = {};
        // for(Use u <- tm.uses){
        //     try {
        //        foundDefs = scopeGraph.lookup(u);
        //        foundDefs = { fd | fd <- foundDefs, definitions[fd].idRole in u.idRoles };
        //        actuallyUsedDefs += foundDefs;
        //        if(isEmpty(foundDefs)){
        //             throw NoBinding();
        //        } else
        //        if(size(foundDefs) == 1 || mayOverloadFun(foundDefs, definitions)){
        //           definedBy[u.occ] = foundDefs;
        //           for(def <- foundDefs) def2uses[def] = (def2uses[def] ? {}) + u;
        //           openUses += u;
        //         } else {
        //             doubleDefs += foundDefs;
        //             messages += [error("Multiple declarations of `<u.orgId>` are applicable here", u.occ, 
        //                                causes=[info("Declaration of `<u.orgId>`", d2) | d2 <- foundDefs]) 
        //                         ];
        //         }
        //     }
        //     catch NoBinding(): {
        //         //println("<tm.modelName>: NoBinding: <u>");
        //         notYetDefinedUses += u;
        //     }
        //     catch TypeUnavailable(): {
        //         notYetDefinedUses += u;
        //     }
        // }

        // Process all defines (which may create new calculators/facts)

        for(Define def <- defines){
            try {
                evalDef(def);
            } catch checkFailed(list[FailMessage] fms): {
                failMessages += fms;
            }
        }

        // Register all dependencies

        // for(Calculator calc <- calculators){
        //     registerCalc(calc);
        // }

        // for(Requirement req <- requirements){
        //     registerReq(req);
        // }

        // See what the facts derived sofar can trigger
        // for(fct <- facts){
        //     try {
        //         fireTrigger(fct);
        //     } catch checkFailed(list[FailMessage] fms): {
        //         failMessages += fms;
        //     }
        // }

        // Sort calcs/reqs

        // rel[loc, loc] graphOf(calcType(loc src, _)) = {<src, |unknown:///|>};
        // rel[loc, loc] graphOf(calcLoc(loc src, list[loc] dependsOn)) = {<x, y> | loc x <- dependsOn, loc y := src} + {<src, |unknown:///|>};
        // rel[loc, loc] graphOf(calc(_, loc src, list[loc] dependsOn, _)) = {<x, y> | loc x <- dependsOn, loc y := src} + {<src, |unknown:///|>};
        // rel[loc, loc] graphOf(calcLub(_, list[loc] srcs, list[loc] dependsOn, _)) = {<x, y> | loc x <- dependsOn, loc y <- srcs} + {<src, |unknown:///|> | loc src <- srcs};
        
        // rel[loc, loc] graphOf(set[Calculator] calculators) = {*graphOf(calc) | Calculator calc <- calculators};

        // rel[loc, loc] graph = graphOf(calculators);
        // list[loc] ordered = order(graph);
        
        // map[loc, Calculator] zzz = (calc.src: calc | Calculator calc <- calculators, calc has src)
        //     + (src: calc | Calculator calc <- calculators, calc has srcs, src <- calc.srcs);

        // Try to evaluate or schedule the calculators

        // list[Calculator] sorted = sort([*calculators], bool(Calculator a, Calculator b) {
        //     if (a has src && b has src) {
        //         return a.src 
        //     }
        //     ;
        // });

        void evalCalcs() {
            for (Calculator calc <- calculators) {
                int begin = getNanoTime();
                try {
                    // println("EVAL CALC: <calc has cname ? calc.cname : calc>");
                    bool b = evalCalc(calc);
                    int end = getNanoTime();
                    if (b) {
                        nCalcSucc += 1;
                        tCalcSucc += (end - begin);
                        solvedCalc(calc);
                    } else {
                        nCalcFail += 1;
                        tCalcFail += (end - begin);
                    }
                } catch checkFailed(list[FailMessage] fmsgs): {
                    int end = getNanoTime();
                    nCalcSucc += 1;
                    tCalcSucc += (end - begin);
                    failMessages += fmsgs;
                    solvedCalc(calc);
                }
            }
        }

        void evalReqs() {
            for (Requirement req <- requirements) {
                int begin = getNanoTime();
                try {
                    bool b = evalReq(req);
                    int end = getNanoTime();
                    if (b) {
                        nReqSucc += 1;
                        tReqSucc += (end - begin);
                        solvedReq(req);
                    } else {
                        nReqFail += 1;
                        tReqFail += (end - begin);
                    }
                } catch checkFailed(list[FailMessage] fms): {
                    int end = getNanoTime();
                    nReqSucc += 1;
                    tReqSucc += (end - begin);
                    failMessages += fms;
                    solvedReq(req);
                }
            }
        }

        // for(Calculator calc <- calculators){
        //     try {
        //     	clearActiveTriggers();
        //         evalOrScheduleCalc(calc);
        //         // println("calc <calc>:"); iprintln(facts);
        //     } catch checkFailed(list[FailMessage] fms): {
        //         failMessages += fms;
        //     }
        // }

        // Try to evaluate or schedule the requirements

        // for(Requirement req <- requirements){
        //     try {
        //         clearActiveTriggers(); // ? needed
        //         evalOrScheduleReq(req);
        //         // println("req <req>:"); iprintln(facts);
        //     } catch checkFailed(list[FailMessage] fms): {
        //         failMessages += fms;
        //      }
        // }

        // Here we have jobs for calculators and requirements with known dependencies

        /****************** main solve loop *********************************/

        int iterations = 0;
        int ncalculators = size(calculators);
        int nrequirements = size(requirements);
        int nfacts = size(facts);
        int nopenUses = size(openUses);
        int nreferPaths = size(referPaths);

        println("--- <tm.modelName> ---");
        solve(nreferPaths, ncalculators, nrequirements, nfacts, nopenUses){
            println("<iterations>: <ncalculators>, <nrequirements>, <nfacts>, <size(usesWithoutDefs)>, <size(usesWithoutFact)>");
// println("solve #<iterations>, ncalc=<ncalculators>, nreq=<nrequirements>, nfacts=<nfacts>"); iprintln(facts, lineLimit=10000);
            // ---- referPaths

            resolvePaths();
            resolveUses();
            evalCalcs();

            if (
                ncalculators == size(calculators) &&
                nrequirements == size(requirements) &&
                nfacts == size(facts) &&
                nopenUses == size(openUses) &&
                nreferPaths == size(referPaths)
            ) {
                evalReqs();
            }

            // for(u <- notYetDefinedUses){
            //     try {
            //        foundDefs = scopeGraph.lookup(u);
            //         if(isEmpty(foundDefs)){
            //             throw NoBinding();
            //        } else
            //        if(size(foundDefs) == 1 || mayOverloadFun(foundDefs, definitions)){
            //           definedBy[u.occ] = foundDefs;
            //           for(def <- foundDefs) def2uses[def] = (def2uses[def] ? {}) + u;
            //           openUses += u;
            //           notYetDefinedUses -= u;

            //           if({def} := foundDefs, def in facts){
            //             openUses -= u;
            //             addFact(u.occ, facts[def]);
            //             fireTrigger(u.occ);
            //           } else {
            //             if(all(def <- foundDefs, def in facts)){
            //                 openUses -= u;
            //                 addFact(u.occ, overloadedAType({<def, definitions[def].idRole, instantiate(facts[def])> | loc def <- foundDefs}));
            //                 fireTrigger(u.occ);
            //             }
            //           }
            //         } else {
            //             messages += [error("Multiple declarations of `<u.orgId>` apply here", u.occ, 
            //                                causes=[info("Declaration of `<u.orgId>`", d2) | d2 <- foundDefs]) 
            //                         ];
            //         }
            //     } catch NoBinding(): {
            //         ; //ignore until end
            //     } catch TypeUnavailable() : {
            //         ; // ignore until end
            //     }
            // }

            // ---- calculatorJobs

            // for(Calculator calc <- calculatorJobs){
            //      try {
            //      	clearActiveTriggers();
            //         if(evalCalc(calc)){
            //            solvedCalc(calc);
            //         }
            //      } catch checkFailed(list[FailMessage] fms): {
            //             failMessages += fms;
            //             solvedCalc(calc);
            //      }
            // }

            // // ---- requirementJobs

            // for(Requirement req <- requirementJobs){
            //     try {
            //         clearActiveTriggers(); // ? needed
            //         if(evalReq(req)){
            //             solvedReq(req);
            //         }
            //     } catch checkFailed(list[FailMessage] fms): {
            //         failMessages += fms;
            //         solvedReq(req);
            //     }
            // }

            iterations += 1;
            ncalculators = size(calculators);
            nrequirements = size(requirements);
            nfacts = size(facts);
            nopenUses = size(openUses);
            nreferPaths = size(referPaths);
        }

        println();
        println("Calcs: <nCalcSucc> succeeded (<tCalcSucc/1000000>ms), <nCalcFail> failed (<tCalcFail/1000000>ms)");
        println("Reqs: <nReqSucc> succeeded (<tReqSucc/1000000>ms), <nReqFail> failed (<tReqFail/1000000>ms)");
        println();

        /****************** end of main solve loop *****************************/

        checkIllegalOverloadingOfUnusedDefinitions();

        // Eliminate all defTypeCalls before handing control to the postSolver
        for(loc l <- definitions){
            Define def = definitions[l];
            if(defTypeCall(_, AType(Solver s) getAType) := def.defInfo){
                kwparams = getKeywordParameters(def.defInfo);
                try {
                    def.defInfo = newDefInfo(getAType(thisSolver), kwparams);
                    definitions[l] = def;
                } catch _: { // Guard against type incorrect defines, but record for now
                    ; //println("Skipping (type-incorrect) def: <def>\n");
                }
            }
        }
        tm.definitions = definitions;

        newDefines =
            for(def <- defines){
                // All `defTypeCall` values have already been eliminated from
                // `definitions`, so this is a fast(er) way out.
                if (def.defined in definitions) {
                    append definitions[def.defined];
                    continue;
                }
                if(defTypeCall(_, AType(Solver s) getAType) := def.defInfo){
                    kwparams = getKeywordParameters(def.defInfo);
                    try {
                        def.defInfo = newDefInfo(getAType(thisSolver), kwparams);
                    } catch _: { // Guard against type incorrect defines, but record for now
                        ; //println("Skipping (type-incorrect) def: <def>\n");
                    }
                }
                append def;
            }
        tm.defines = toSet(newDefines);

        tm.config.postSolver(namedTrees, thisSolver);

        // Convert all FaillMessages into Messages
        for(fm <- failMessages){
            messages += toMessage(fm, solver_getType);
        }

        notYetDefinedUses = usesWithoutDefs; // TODO: Remove
        openUses = usesWithoutFact<0>; // TODO: Remove

        for(Use u <- openUses){
            try {
                 foundDefs = scopeGraph.lookup(u);
             } catch NoBinding(): {
                roles = size(u.idRoles) > 5 ? "" : (intercalateOr([prettyRole(idRole) | idRole <- u.idRoles]) + " ");
                msg =  error("Undefined <roles>`<getOrgId(u)>`", u.occ);
                if(tm.config.enableErrorFixes){
                    msg.fixes = undefinedNameProposals(u, tm);
                }
                messages += msg;
             }
        }

        for(u <- notYetDefinedUses){
            roles = size(u.idRoles) > 5 ? "" : (intercalateOr([prettyRole(idRole) | idRole <- u.idRoles]) + " ");
            msg = error("Undefined <roles>`<getOrgId(u)>`", u.occ);
            if(tm.config.enableErrorFixes){
                msg.fixes = undefinedNameProposals(u, tm);
            }
            messages += msg;
        }

        error_locations = { src | error(_,loc src) <- messages };

        for(rp <- referPaths){
            switch(rp){
            case referToDef(_, _):
                if(rp.use.occ notin error_locations){
                    messages += error("Reference to name `<rp.use.id>` cannot be resolved", rp.use.occ);
                }
            case referToType(occ, _, _):
                if(occ notin error_locations){
                    messages += error("Reference to type definition cannot be resolved", occ);
                }
            }
        }

        errors = { e | e:error(_,_) <- messages };

        realErrorsFound = !isEmpty(errors);

        reportedLocations = { msg.at | msg <- messages };

        //if(nopenUses + ncalculators + nrequirements > 0){
        //    println("<tm.modelName>, REMAINING <nopenUses> uses; <ncalculators> calculators; <nrequirements> requirements");
        //    //printSolverState();
        //}

        // Only report "derived" messages when no real errors were found
        if(!realErrorsFound){
            for (Use u <- openUses) {
                foundDefs = definedBy[u.occ];
                for(_ <- foundDefs, u.occ notin facts, !alreadyReported(messages, u.occ)) {
                    messages += error("Unresolved type for `<u has id ? u.id : u.ids>`", u.occ);
                }
            }

            calcNoLubs = [calc | calc <- calculators, !(calc is calcLub)];

            for(Calculator clc <- sort(calcNoLubs, bool(Calculator a, Calculator b){ 
                return (a.src in logical2physical ? logical2physical[a.src] : a.src).length 
                         < (b.src in logical2physical ? logical2physical[b.src] : b.src).length; })){
                src = clc.src;
                if(src notin facts, !alreadyReported(messages, src)){
                    set[loc] cdeps = toSet(dependsOn(clc));
                    if(src notin facts && isEmpty(reportedLocations & cdeps)){
                        messages += error("Unresolved type<clc has cname ? " for <clc.cname>" : "">", src);
                        //println("*** Unresolved type calculator:"); iprintln(clc);
                        reportedLocations += src;
                    }
                }
            }

            calcLubs = [calc | calc <- calculators, calc is calcLub];
            for(Calculator clc <- calcLubs){
                csrcs = getCalcSrcs(clc);
                set[loc] cdeps = toSet(dependsOn(clc));
                for(loc src <- csrcs){
                    if(src notin facts && isEmpty(reportedLocations & cdeps)){
                        messages += error("Unresolved type<clc has cname ? " for <clc.cname>" : "">", src);
                        reportedLocations += src;
                    }
                }
            }

            for(Requirement req <- requirements){
                src =  getReqSrc(req);
                if(isEmpty(reportedLocations & toSet(req.dependsOn)) && !alreadyReported(messages, src)){
                    messages += error("Invalid <req.rname>; type of one or more subparts could not be inferred", src);
                    reportedLocations += src;
                }
            }
        }

        tm.calculators = calculators;
        tm.requirements = requirements;

        tm.facts = facts;
        // prune the definedBy relation using the definitions that were selected by specialized facts
        for(loc u <- specializedDefs){
            if(u in definedBy && overloadedAType(org_overloads) := facts[u]){
                definedBy[u] = org_overloads<0> & specializedDefs[u];
            }
        }

        tm.specializedFacts = specializedFacts;

        //println("definedBy;"); iprintln(definedBy);
        tm.useDef = solver_getUseDef();

        // Update `uses` with all uses resolved by the solver
        tm.uses = [*({*tm.uses} + {*def2uses[d] | d <- def2uses})];

        ldefines = for(tup: <loc _, str _, str _, IdRole _, loc defined, DefInfo defInfo> <- tm.defines){
                        if(defInfo has tree){
                            l = getLogicalLoc(defInfo.tree);
                            if(l in facts){
                                tup.defInfo = newDefInfo(facts[l], getKeywordParameters(defInfo));
                            } else {
                                continue;
                            }
                        } else {
                            if(defined in facts){
                                tup.defInfo = newDefInfo(facts[defined], getKeywordParameters(defInfo));
                            } else {
                                continue;
                            }
                         }
                         append tup;
                      };
        tm.defines = toSet(ldefines);

        list[loc] unused = filterUnused([l | Define def <- tm.defines, loc l := solver_toPhysicalLoc(def.defined), l notin def2uses, l notin doubleDefs], tm);
        messages += [warning("Unused <prettyRole(def.idRole)> `<def.id>`", l) | loc l <- unused, Define def := definitions[l]];
        
        messages =  visit(messages) { case loc l => solver_toPhysicalLoc(l) };
        messages = toList(toSet(messages)); // Remove duplicates
        if (tm.config.enableSortedMessages) {
            messages = sortMostPrecise(messages);
        }
        tm.messages = messages;

        assertValidDefines(tm);
        assertValidUseDef(tm, thisSolver);
        return tm;
    }

    // The actual code of newSolver

    ScopeGraph scopeGraph = newScopeGraph(tm, tm.config);
    Solver thisSolver = dummySolver();

    thisSolver =
            solver(
            /* Lifecycle */     solver_run,
            /* Types */         solver_getType,
                                solver_getTypeInScope,
                                solver_getTypeInScopeFromName,
                                solver_all_getTypeInType,
                                solver_getAllDefinedInType,
           /*Fact */            solver_fact,
                                solver_specializedFact,
          /* Calculate & Require */
                                solver_equal,
                                solver_requireEqual,
                                solver_unify,
                                solver_requireUnify,
                                solver_comparable,
                                solver_requireComparable,
                                solver_subtype,
                                solver_requireSubType,
                                solver_lub,
                                solver_lubList,
                                solver_requireTrue,
                                solver_requireFalse,
           /* Inference */      solver_instantiate,
                                solver_isFullyInstantiated,
           /* Reporting */      solver_report,
                                solver_reports,
                                solver_addMessages,
                                solver_reportedErrors,
           /* Global Info */    solver_getConfig,
                                solver_getFacts,
                                solver_getPaths,
                                solver_getPathsByPathRole,
                                solver_getDefinitions,
                                solver_getAllDefines,
                                solver_getDefine,
                                solver_getUseDef,
                                solver_isContainedIn,
                                solver_isBefore,

          /* Nested Info */     solver_push,
                                solver_pop,
                                solver_top,
                                solver_getStack,
                                solver_clearStack
                     );

    scopeGraph.setSolver(thisSolver); // This breaks the circular dependency between ScopeGraph and Solver

    return thisSolver;
}

// CodeActions for errors generated by Solver

list[CodeAction] undefinedNameProposals(Use u, TModel tm)
    =
    [ action(
        title="Replace by `<prop>`", 
        edits=[changed([replace(u.occ, prop)])]
      )
    | str prop <- tm.config.similarNames(u, tm)
    ];