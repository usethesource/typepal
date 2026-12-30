
@license{
Copyright (c) 2017, Paul Klint
All rights reserved.

Redistribution and use in source and binary forms, with or without modification, are permitted provided that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice, this list of conditions and the following disclaimer.

2. Redistributions in binary form must reproduce the above copyright notice, this list of conditions and the following disclaimer in the documentation and/or other materials provided with the distribution.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
}
module analysis::typepal::ConfigurableScopeGraph

/*
    A ScopeGraph is the basis for TypePal's operations. It acts as a lookup function for names.
    It is highly parameterized to reflect properties of different type systems and name binding mechanisms.

    ScopeGraphs are inspired by Kastens & Waite, Name analysis for modern languages: a general solution, SP&E, 2017
*/
extend analysis::typepal::Exception;
extend analysis::typepal::ISolver;

import IO;
import Set;
import Relation;
import Map;
import util::PathConfig;
import String;
extend ParseTree;
import analysis::typepal::StringSimilarity;

public loc anonymousOccurrence = |rascal-typepal:///anonymous_occurrence|(0,1,<2,3>,<2,4>);

AType defaultGetMinAType(){
    throw TypePalUsage("`getMinAType()` called but is not specified in TypePalConfig");
}

AType defaultGetMaxAType(){
    throw TypePalUsage("`getMaxAType()` called but is not specified in TypePalConfig");
}

AType defaultGetLub(AType atype1, AType atype2){
    throw TypePalUsage("`lub(<atype1>, <atype2>)` called but `getLub` is not specified in TypePalConfig");
}

bool defaultIsSubType(AType atype1, AType atype2) {
    throw TypePalUsage("`subtype(<atype1>, <atype2>)` called but `isSubType` is not specified in TypePalConfig");
}

bool defaultMayOverload (set[loc] _, map[loc, Define] _) {
    return false;
}

 AType defaultInstantiateTypeParameters(Tree _, AType def, AType ins, AType act, Solver _){
   throw TypePalUsage("`instantiateTypeParameters(<prettyAType(def)>, <prettyAType(ins)>, <prettyAType(act)>)` called but is not specified in TypePalConfig");
}

tuple[list[str] typeNames, set[IdRole] idRoles] defaultGetTypeNamesAndRole(AType _){
    throw TypePalUsage("`useViaType` used without definition of `getTypeNamesAndRole`");
}

AType defaultGetTypeInNamelessType(AType _, Tree _, loc _, Solver _){
    throw TypePalUsage("`useViaType` used without definition of `getTypeInNamelessType`");
}

AType defaultGetTypeInTypeFromDefine(Define _, str _, set[IdRole] _, Solver _) {
    throw NoBinding();
}

str defaultNormalizeName(str s) { return replaceAll(s, "\\", ""); }

bool defaultReportUnused (loc _, TModel _) {
    return false;
}

list[loc] defaultFilterUnused(list[loc] defs, TModel tm) {
    bool(loc, TModel) reportUnused = tm.config.reportUnused;
    return [d | loc d <- defs, reportUnused(d, tm)];
}

// https://en.wikipedia.org/wiki/Uniform_Resource_Identifier#:~:text=A%20URI%20is%20composed%20from,)%2C%20and%20the%20character%20%25%20.
// gen-delims: : / ? # [ ] @
// sub-delims: ! $ & ' ( ) * + , ;
// unreserved chars: a-z A-Z 0-9 - . _ ~
// percent: %

str legalInURI = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-,_~!$\'()*+;";
public set[str] legalInURIChars = { legalInURI[i] | i <- [0..size(legalInURI)] };

str reduceToURIChars(str s){
    res = "<for(int i <- [0 .. size(s)]){><s[i] in legalInURIChars ? s[i] : "_"><}>";
    //println("reduceToURIChars(<s>) =\> <res>");
    return res;
}

loc defaultLogicalLoc(Define def, str _modelName, PathConfig _pcfg){
   return def.defined; // return original and don't create logical location
}

list[str] defaultSimilarNames(Use u, TModel tm) = similarNames(u, tm);

// Extends TypePalConfig defined in analysis::typepal::ScopeGraph

data TypePalConfig(
        Accept (loc def, Use use, Solver s) isAcceptableSimple
            = defaultIsAcceptableSimple,
        Accept (loc def, Use use, Solver s) isAcceptableQualified
            = defaultIsAcceptableQualified,
        Accept (loc defScope, loc def, Use use, PathRole pathRole, Solver s) isAcceptablePath
            = defaultIsAcceptablePath
        );

data TypePalConfig(
        bool assertValidDefines = false,
        bool assertValidUseDef  = false,

        bool verbose               = false,

        PathConfig typepalPathConfig = pathConfig(),

        AType() getMinAType
            = AType (){  throw TypePalUsage("`getMinAType()` called but is not specified in TypePalConfig"); },

        AType() getMaxAType
            = AType (){ throw TypePalUsage("`getMaxAType()` called but is not specified in TypePalConfig"); },

        bool (AType t1, AType t2) isSubType
            = bool (AType atype1, AType atype2) { throw TypePalUsage("`subtype(<atype1>, <atype2>)` called but `isSubType` is not specified in TypePalConfig"); },

        AType (AType t1, AType t2) getLub
            = AType (AType atype1, AType atype2){ throw TypePalUsage("`lub(<atype1>, <atype2>)` called but `getLub` is not specified in TypePalConfig"); },

        bool (set[loc] defs, map[loc, Define] defines) mayOverload
            = bool (set[loc] _, map[loc, Define] _) { return false; },

        bool (IdRole idRole) isInferrable
            = bool(IdRole _) { return false; },

        str(str) normalizeName
            = defaultNormalizeName,

        AType (Tree selector, AType def, AType ins, AType act, Solver s) instantiateTypeParameters
            = AType(Tree _, AType _, AType _, AType act, Solver _){ return act; },

        tuple[list[str] typeNames, set[IdRole] idRoles] (AType atype) getTypeNamesAndRole
            = tuple[list[str] typeNames, set[IdRole] idRoles](AType _){
                throw TypePalUsage("`useViaType` used without definition of `getTypeNamesAndRole`");
            },

        AType (Define containerDef, str selectorName, set[IdRole] idRolesSel, Solver s) getTypeInTypeFromDefine
            = AType (Define _, str _, set[IdRole] _, Solver _) { throw NoBinding(); },

        AType(AType containerType, Tree selector, loc scope, Solver s) getTypeInNamelessType
            = AType(AType _, Tree _, loc _, Solver _){
                throw TypePalUsage("`useViaType` used without definition of `getTypeInNamelessType`");
            },

        TModel(map[str,Tree] namedTrees, TModel tm) preSolver = TModel(map[str,Tree] _, TModel tm) { return tm; },
        void (map[str,Tree] namedTrees, Solver s) postSolver  = void(map[str,Tree] _, Solver _) { return ; },

        bool(loc def, TModel tm) reportUnused = defaultReportUnused,

        list[loc](list[loc] defs, TModel tm) filterUnused = defaultFilterUnused,

        loc (Define def, str modelName, PathConfig pcfg) createLogicalLoc = defaultLogicalLoc,

        list[str] (Use u, TModel tm) similarNames = defaultSimilarNames,

        bool enableErrorFixes = true,

        bool enableSortedMessages = false,

        int cutoffForNameSimilarity = 3
    );


// Language-specific acceptance in case of multiple outcomes of a lookup

data Accept
    = acceptBinding()
    | ignoreContinue()
    | ignoreSkipPath()
    ;

// isAcceptableSimple

Accept defaultIsAcceptableSimple(loc candidate, Use use, Solver _) {
    //if(wdebug) println("default isAcceptableSimple: <use.id> candidate: <candidate>");
    return acceptBinding();
}

// isAcceptablePath

Accept defaultIsAcceptablePath(loc defScope, loc def, Use use, PathRole _, Solver _) {
    //if(wdebug) println("default isAcceptablePath: <use.id>, defScope: <defScope>, def <def>");
    return acceptBinding();
}

// isAcceptableQualified
Accept defaultIsAcceptableQualified(loc _, Use _, Solver _) = acceptBinding();

default bool checkPaths(TModel tm, loc from, loc to, PathRole pathRole, bool(TModel,loc) pred) {
    current = from;
    path = [from];
    do {
        defs = tm.paths[current, pathRole]; // TODO: avoided set matching in test due to compiler issue
        if(size(defs) == 1){
           def = getFirstFrom(defs);
           path += [def];
           current = def;
        } else {
            throw "isAcceptablePath: <current>, <use>";
        }
    } while(current != to);
    return all(p <- path, pred(tm, p));
}

bool existsPath(TModel tm, loc from, loc to, PathRole pathRole){
    return <from, to> in tm.paths<1,0,2>[pathRole]*;
}

// The ScopeGraph structure that provides lookup operations in a TModel
data ScopeGraph
    = scopegraph(
        set[loc] (loc scope, str id, set[IdRole] idRoles) bind,
        set[loc] (Use u) lookup,
        void (Solver s) setSolver
    );



ScopeGraph newScopeGraph(TModel tm, TypePalConfig config){

// Debug support: prints nicely indented traces of calls.
// It is commented out since it is rather expensive for these
// high-frequency functions

    // bool wdebug = false;
    // str dbg_indent = "";

    // void incr(){ dbg_indent += "    "; }
    // void decr() { dbg_indent = dbg_indent[..-4]; }

    // void dbgEnter(str s) { if(wdebug) { incr(); println("<dbg_indent><s>"); } }
    // void dbg(str s) { if(wdebug) println("<dbg_indent><s>"); }
    // void dbgLeave(str s) { if(wdebug){ println("<dbg_indent><s>"); decr(); } }

    // void dbgPaths(){
    //     incr();
    //     for(p <- tm.paths){ 
    //         dbg("path: <p.from>");
    //         dbg("      <p.pathRole>");
    //         dbg("      <p.to>");
    //     }
    //     decr();
    // }       

    /*************************************************************************/
    /* At the moment we support "classic" scopes from the Kastens & Waite    */
    /* article and "wide" scopes as used for Rascal. We still have to settle */
    /* on the definitive version. For now only wide scopes are used.         */
    /*************************************************************************/

    // Retrieve a unique binding for use in given syntactic scope
    //loc bind(TModel tm, loc scope, str id, set[IdRole] idRoles){
    //    defs = tm.defines[scope, id, idRoles];
    //
    //    if(luDebug) println("\tbind: <scope>, <id>, <idRoles>
    //                       '\tbind: <defs>");
    //
    //    if({<loc res, DefInfo dinfo>} := defs){
    //        if(luDebug) println("\tbind: <scope>, <id>, <idRoles> =\> <res>");
    //        return res;
    //    }
    //    if(size(defs) > 1){
    //       throw AmbiguousDefinition(defs<0>);
    //    }
    //
    //    if(luDebug) println("\t---- bind, NoBinding: <scope>, <id>");
    //    throw NoBinding();
    //}
    //
    //// Lookup use in given syntactic scope
    //private loc lookupScope(TModel tm, loc scope, Use use){
    //    if(luDebug) println("\tlookupScope: <scope>, <use>");
    //    def = bind(tm, scope, use.id, use.idRoles);
    //    if(isAcceptableSimpleFun(tm, def, use) == acceptBinding()){
    //       if(luDebug) println("\tlookupScope, <scope>. <use> ==\> <def>");
    //       return def;
    //    }
    //    if(luDebug) println("\tlookupScope, NoBinding: <use>");
    //    throw NoBinding();
    //}
    //
    //// Find all (semantics induced) bindings for use in given syntactic scope via PathRole
    //private list[loc] lookupPaths(TModel tm, loc scope, Use use, PathRole pathRole){
    //    //println("\tlookupPaths: <use.id> in scope <scope>, pathRole <pathRole>");
    //    res =
    //      for(<scope, pathRole, loc parent> <- tm.paths){
    //        try {
    //            loc def = lookupScope(tm, parent, use);
    //            switch(isAcceptablePathFun(tm, parent, def, use, pathRole)){
    //            case acceptBinding():
    //               append def;
    //             case ignoreContinue():
    //                  continue;
    //             case ignoreSkipPath():
    //                  break;
    //            }
    //        } catch NoBinding():
    //            scope = parent;
    //    }
    //    if(luDebug)println("\t---- lookupPaths: <scope>, <use>, <pathRole> ==\> <res>");
    //    return res;
    //}
    //
    //// Lookup use in syntactic scope and via all semantic paths
    //private loc lookupQual(TModel tm, loc scope, Use u){
    //     try
    //        return lookupScope(tm, scope, u);
    //    catch NoBinding(): {
    //
    //        if(luDebug) println("\tlookupQual: loop over <pathRoles(tm)>");
    //        nextPath:
    //        for(PathRole pathRole <- pathRoles(tm)){
    //           candidates = lookupPaths(tm, scope, u, pathRole);
    //           if(size(candidates) == 1){
    //              return candidates[0];
    //           }
    //           for(loc candidate <- candidates){
    //               switch(isAcceptableSimpleFun(tm, candidate, u)){
    //               case acceptBinding():
    //                  return candidate;
    //               case ignoreContinue():
    //                  continue;
    //               case ignoreSkipPath():
    //                  continue nextPath;
    //               }
    //            }
    //        }
    //    }
    //    if(luDebug) println("\t---- lookupQual, NoBinding: <u>");
    //    throw NoBinding();
    //}
    //
    //// Lookup use in syntactic scope and via all semantic paths,
    //// recur to syntactic parent until found
    //private loc lookupNest(TModel tm, loc scope, Use u){
    //    if(luDebug)println("\tlookupNest: <scope>, <u>");
    //    try
    //        return lookupQual(tm, scope, u);
    //    catch NoBinding(): {
    //        if(tm.scopes[scope] ? && tm.scopes[scope] != scope){
    //           parent = tm.scopes[scope];
    //           if(luDebug)println("\tlookupNest: <scope>, <u> move up to <parent>");
    //           return lookupNest(tm, parent, u);
    //        }
    //        if(luDebug) println("\t---- lookupNest, NoBinding: <u>");
    //        throw NoBinding();
    //    }
    //}
    //
    //public loc lookup1(TModel tm, Use u){
    //    scope = u.scope;
    //    if(luDebug) println("lookup: <u>");
    //    if(!(u has qualifierRoles)){
    //       res = lookupNest(tm, scope, u);
    //       if(isAcceptableSimpleFun(tm, res, u) == acceptBinding()){
    //          if(luDebug) println("lookup: <u> ==\> <res>");
    //          return res;
    //       }
    //    } else {
    //       startScope = scope;
    //       while(true){
    //          scope = startScope;
    //           for(id <- u.ids[0..-1]){
    //               if(luDebug)println("lookup, search for <id>");
    //               scope = lookupNest(tm, scope, use(id, u.occ, scope, u.qualifierRoles));
    //            }
    //
    //            try {
    //                res = lookupNest(tm, scope, use(u.ids[-1], u.occ, scope, u.idRoles));
    //                if(isAcceptableQualifiedFun(tm, res, u) == acceptBinding()){
    //                   if(luDebug) println("lookup: <u> ==\> <res>");
    //                   return res;
    //                }
    //            } catch NoBinding(): {
    //                  if(tm.scopes[startScope]?){
    //                     startScope = tm.scopes[startScope];
    //                     if(luDebug)println("^^^^ lookup move to scope <startScope>");
    //                  } else {
    //                     throw NoBinding();
    //                  }
    //            }
    //        }
    //     }
    //     if(luDebug) println("---- lookup, NoBinding: <u>");
    //     throw NoBinding();
    //}
    //
    //public set[loc] lookup(TModel tm, Use u){
    //    try {
    //        return {lookup1(tm, u)};
    //    } catch AmbiguousDefinition(set[loc] definitions):
    //        return definitions;
    //}

    /************************************************************************************/
    /* "wide" scopes were designed to suit Rascal's scope model where names from        */
    /* imported modules co-exist with names declared in the current module.             */
    /* lookupWide returns all definitions in the current syntactic scope (or its        */
    /* parents) and definitions that can be reached in a single step via semantic links */
    /************************************************************************************/
 
    // Convert `tm.definesMap` to a more efficient representation for the kind
    // of accesses that are performed in `findDefs`. The idea is to convert only
    // once, and enjoy a return on investment each time when a lookup is
    // performed in it (instead of also needing a `domainR` call each time).
    map[loc, map[str, map[IdRole, set[loc]]]] convertDefinesMap() {
        // Conversion function for the outer map
        map[loc, map[str, map[IdRole, set[loc]]]] convertOuter(map[loc, map[str, rel[IdRole, loc]]] scope2id2pairs) {
            return (scope: convertInner(scope2id2pairs[scope]) | loc scope <- scope2id2pairs);
        }
        // Conversion function for the inner maps
        map[str, map[IdRole, set[loc]]] convertInner(map[str, rel[IdRole, loc]] id2pairs) {
            return (id: Relation::index(id2pairs[id]) | str id <- id2pairs);
        }
        return convertOuter(tm.definesMap);
    }

    // Convert only once. (Note: this variable is local to `newScopeGraph`, so
    // always associated with the same TModel.)
    map[loc, map[str, map[IdRole, set[loc]]]] scope2id2role2defs = convertDefinesMap();

    //@memo
    // Retrieve all bindings for use in given syntactic scope
    private set[loc] findDefs(loc scope, str id, set[IdRole] idRoles){
        map[IdRole, set[loc]] role2defs = (scope2id2role2defs[scope] ? ())[id] ? ();
        foundDefs = {*(role2defs[role] ? {}) | IdRole role <- idRoles};
        // dbg("findDefs: <scope>, <id> =\> <foundDefs>");
        return foundDefs;
    }

    // -- Binding --
    // (`bind...` function names are similar to `lookup...` function names)

    private set[loc] bindScopeWide(loc scope, str id, set[IdRole] idRoles){
        return {def | def <- findDefs(scope, id, idRoles)};
    }

    private set[loc] bindPathsWide(loc scope, str id, set[IdRole] idRoles, PathRole pathRole){
        return {*bindScopeWide(parent, id, idRoles) | loc parent <- (pathsByPathRole[pathRole]?{})[scope]};
    }

    private set[loc] bindQualWide(loc scope, str id, set[IdRole] idRoles){
        return bindScopeWide(scope, id, idRoles) + {*bindPathsWide(scope, id, idRoles, pathRole) | PathRole pathRole <- pathRoles};
    }

    private set[loc] bindNestWide(loc scope, str id, set[IdRole] idRoles){
        set[loc] defs = bindQualWide(scope, id, idRoles);
        if ({} == defs && scope in tm.scopes && scope != tm.scopes[scope]){
            defs = bindNestWide(tm.scopes[scope], id, idRoles);
        }
        return defs;
    }

    public set[loc] bindWide(loc scope, str id, set[IdRole] idRoles){
        updateState();
        defs = {def | loc def <- bindNestWide(scope, id, idRoles)};
        if(isEmpty(defs)) throw NoBinding(); else return defs;
    }

    // -- Lookup-ing --

    // Lookup use in the given syntactic scope
    private set[loc] lookupScopeWide(loc scope, Use use){
        // dbgEnter("lookupScopeWide: <use.id> in scope <scope>");
        res = {def | def <- findDefs(scope, use.id, use.idRoles), isAcceptableSimpleFun(def, use, the_solver) == acceptBinding()};
        // dbgLeave("lookupScopeWide: <use.id> in scope <scope> =\> <res>");
        return res;
    }

    //@memo
    // Find all (semantics induced, one-level) bindings for use in given syntactic scope via PathRole
    private set[loc] lookupPathsWide(loc scope, Use use, PathRole pathRole){
        // dbgEnter("lookupPathsWide: <use.id> in scope <scope>, role <pathRole>");;
        res = {};
        for (loc parent <- (pathsByPathRole[pathRole]?{})[scope]) {
            for (loc def <- lookupScopeWide(parent, use)) {
                switch (isAcceptablePathFun(parent, def, use, pathRole, the_solver)) {
                case acceptBinding():
                    res += def;
                case ignoreContinue():
                    continue; // Continue inner loop
                case ignoreSkipPath():
                    break; // Break inner loop (continue outer loop)
                }
            }
        }
        // dbgLeave("lookupPathsWide: <use.id> in scope <scope>, <pathRole> ==\> <res>");
        return res;
    }

    // Lookup use in given syntactic scope and via all semantic paths
    private set[loc] lookupQualWide(loc scope, Use u){
        // dbgEnter("lookupQualWide: <u.id> in scope <scope>");

        res = lookupScopeWide(scope, u);
 
        nextPath:
        for(PathRole pathRole <- pathRoles){
           candidates = lookupPathsWide(scope, u, pathRole);
        //    dbg("lookupQualWide: candidates: <candidates>");
           for(loc candidate <- candidates){
               switch(isAcceptableSimpleFun(candidate, u, the_solver)){
               case acceptBinding():
                  res += candidate;
               case ignoreContinue():
                  continue;
               case ignoreSkipPath():
                  continue nextPath;
               }
            }
        }
        // dbgLeave("lookupQualWide: <u.id> in scope <scope> =\> <res>");
        return res;
    }

    // Lookup use in syntactic scope and via all semantic paths,
    // recur to syntactic parent until found
    private set[loc] lookupNestWide(loc scope, Use u){
        // dbgEnter("lookupNestWide: <u.id> in scope <scope>");

        res = lookupQualWide(scope, u);

        if(!isEmpty(res)) {
            // dbgLeave("lookupNestWide: <u.id> in scope <scope> =\> <res>");
            return res; // <<<
        }

        if(scope in tm.scopes){
          if(scope == tm.scopes[scope]) { 
                // dbg("Identical scope in lookupNestWide: <scope>"); 
                return res; 
           }
           parent = tm.scopes[scope];
           res += lookupNestWide(parent, u);
        }
        // dbgLeave("lookupNestWide: <u.id> in scope <scope> =\> <res>");
        return res;
    }

    public set[loc] lookupWide(Use u){
        updateState();

        if (u in lookupWideCache) {
            set[loc] defs = lookupWideCache[u];
            if (isEmpty(defs)) throw NoBinding(); else return defs;
        }

        scope = u.scope;

        // dbg("\nlookupWide: <u>\n");
        // dbgPaths();
        if(!(u has qualifierRoles)){
           defs = {def | loc def <- lookupNestWide(scope, u), isAcceptableSimpleFun(def, u, the_solver) == acceptBinding()};
           lookupWideCache[u] = defs;
        //    dbg("lookupWide: <u> =\> <defs>");
           if(isEmpty(defs)) throw NoBinding(); else return defs;
        } else {
           startScope = scope;
               qscopes = {};
               for(str id <- u.ids[0..-1]){
                //    dbg("lookup, search for <id>");
                   qscopes = lookupNestWide(scope, use(id, "<u.occ>", u.occ, scope, u.qualifierRoles));
                   if(isEmpty(qscopes)) throw NoBinding();
                }

                defs = {};
                for(loc qscope <- qscopes){
                    scopeLookups = lookupNestWide(qscope, use(u.ids[-1], "<u.occ>", u.occ, qscope, u.idRoles));
                    defs += { def | def <- scopeLookups, isAcceptableQualifiedFun(def, u, the_solver) == acceptBinding()};
                }
                lookupWideCache[u] = defs;
                if(!isEmpty(defs)){
                    // dbg("lookupWide: <u> returns:\n<for(d <- defs){>\t==\> <d><}>");
                    return defs;
                }
         }
         throw NoBinding();
    }

    // -- State management of this scope graph --

    set[PathRole] pathRoles = {};
    map[PathRole,rel[loc,loc]] pathsByPathRole = ();

    Solver the_solver = dummySolver();

    // Cache to store results of `lookupWide`. The assumption is that syntactic
    // scopes will not change between calls, but semantic paths might, so the
    // cache needs to be invalidated when `the_solver.getPathsByPathRole()`
    // returns an updated value (relative to the previous call of `lookupWide`).
    map[Use, set[loc]] lookupWideCache = ();

    private void initializeState() {
        pathsByPathRole = the_solver.getPathsByPathRole();
        pathRoles = domain(pathsByPathRole);
        lookupWideCache = ();
    }

    private void updateState() {
        // Update current paths and pathRoles
        current_pathsByPathRole =  the_solver.getPathsByPathRole();
        if(current_pathsByPathRole != pathsByPathRole){
            pathsByPathRole = current_pathsByPathRole;
            pathRoles = domain(pathsByPathRole);
            lookupWideCache = ();
        }
    }

    public void do_setSolver(Solver s){
        the_solver = s;
        initializeState();
    }

    // Initialize the ScopeGraph context

    Accept (loc def, Use use, Solver s) isAcceptableSimpleFun     = config.isAcceptableSimple;
    Accept (loc def, Use use, Solver s) isAcceptableQualifiedFun  = config.isAcceptableQualified;
    Accept (loc defScope, loc def, Use use, PathRole pathRole, Solver s) isAcceptablePathFun
                                                                  = config.isAcceptablePath;

    return scopegraph(
            bindWide,
            lookupWide,
            do_setSolver
        );
}