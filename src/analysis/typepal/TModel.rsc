@license{
Copyright (c) 2017, Paul Klint
All rights reserved.

Redistribution and use in source and binary forms, with or without modification, are permitted provided that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice, this list of conditions and the following disclaimer.

2. Redistributions in binary form must reproduce the above copyright notice, this list of conditions and the following disclaimer in the documentation and/or other materials provided with the distribution.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
}
module analysis::typepal::TModel

/*
    A TModel (for Type Model) is the basic data structure to represent type information.
    It can be extended to suit the needs of a specific type checker.
*/
import String;
import Location;
import Message;
import Node;
import IO;
import ParseTree;

import analysis::typepal::Version;

data AType;

// IdRole: the various (language-specific) roles identifiers can play.
// Initially IdRole is empty but is extended in a language-specific module

data IdRole
    = variableId()
    ;

str prettyRole(IdRole idRole){
    stripped1 = replaceAll(getName(idRole), "Id", "");
    return visit(stripped1) { case /<ch:[A-Z]>/ => toLowerCase(ch) };
}

// PathRole: the various (language-specific) labelled semantic paths
// between program parts
// Initially PathRole is empty but may be extended in a language-specific module

data PathRole;

// ScopeRole: the various (language-specific) roles scopes can play.
// Initially ScopeRole only provides the rootScope but is extended in a language-specific module

data ScopeRole
    = anonymousScope()
    ;

// Applied occurrence (use) of id for given IdRoles
// IdRoles are used to fold multiple scopeGraphs into one
// (e.g., one for class and package names, one for variable names etc.)
data Use
    = use(str id, str orgId, loc occ, loc scope, set[IdRole] idRoles)
    | useq(list[str] ids, str orgId, loc occ, loc scope, set[IdRole] idRoles, set[IdRole] qualifierRoles)
    ;
alias Uses = list[Use];

str getOrgId(Use u) {
    return u.orgId;
}

str getOrgId(Define d) {
    return d.orgId;
}

data ReferPath
    = referToDef(Use use, PathRole pathRole)
    | referToType(loc occ, loc scope, PathRole pathRole)
    ;

alias ReferPaths = set[ReferPath];

// Language-specific auxiliary associated with a name definition
// Extended in a language-specific module

data DefInfo
    = noDefInfo()
    ;

// A single definition: in scope, id is bound in a IdRole to defined, with DefInfo attached
alias Define  = tuple[loc scope, str id, str orgId, IdRole idRole, loc defined, DefInfo defInfo];
alias Defines = set[Define];                                 // All defines
alias Scopes  = map[loc inner, loc outer];                   // Syntactic containment
alias Paths   = rel[loc from, PathRole pathRole, loc to];    // Semantic containment path

data Solver;
data Calculator;
data Requirement;
data TypePalConfig = tconfig();

// The foundation of a TModel. It can be extended in a TypePal application

data TModel (
    str version = getCurrentTplVersion(),
    Defines defines = {},
    Scopes scopes = (),
    Paths paths = {},
    ReferPaths referPaths = {},
    Uses uses = [],
    map[loc, map[str, rel[IdRole idRole, loc defined]]] definesMap = (),
    str modelName = "",
    map[str,loc] moduleLocs = (),
    set[Calculator] calculators = {},
    map[loc,AType] facts = (),
    map[loc,AType] specializedFacts = (),
    set[Requirement] requirements = {},
    rel[loc, loc] useDef = {},
    list[Message] messages = [],
    map[str,value] store = (),
    map[loc, Define] definitions = (),
    map[loc,loc] logical2physical = (),
    bool usesPhysicalLocs = false, // Are locations in physical format?
    map[loc,loc] define2id = (),
    TypePalConfig config = tconfig()
)   = tmodel();


void printTModel(TModel tm){
    println("TModel(");
    println("  defines = {");
    for(Define d <- tm.defines){
        println("    \<<d.scope>, <d.id>, <d.idRole>, <d.defined>\>");
    }
    println("  },");
    println("  facts = (");
    for(loc key <- tm.facts){
        println("    <key>: <tm.facts[key]>");
    }
    println("  ),");
    println("  scopes = (");
    for(loc inner <- tm.scopes){
        println("    <inner>: <tm.scopes[inner]>");
    }
    println("  ),");
    println("  paths = {");
    for(<loc from, PathRole pathRole, loc to> <- tm.paths){
        println("    \<<from>, <pathRole>, <to>\>");
    }
    println("  },");
    println("  referPath = {");
    for(c <- tm.referPaths){
        println("    <c>");
    }
    println("  },");

    println("  uses = [");
    for(Use u <- tm.uses){
        println("    use(<u.ids? ? u.ids : u.id>, <u.occ>, <u.scope>, <u.idRoles>, <u.qualifierRoles? ? u.qualifierRoles : "">)");
    }
    println("  ]");
    println(");");
}

public map[str, TModel] registry = ();

// @memo
// str share(str s) = s;
// @memo
// loc share(loc l) = l;
// @memo
// AType share(AType t) = visit (t) {
//     case AType u => t == u ? t : share(u)
// };

// @memo
// AType share(AType t) = t;
// AType share(AType t) = top-down-break visit (t) {
//     case AType u => share(u) when t != u
// };

default &T share(&T v) = v;
// default &T share(&T v) = visit (v) {
//     // case str s => share(s)
//     // case loc l => share(l)
//     case AType t => share(t)
// };

// list[&T] share(list[&T] vs) = [share(v) | v <- vs];

// set[&T] share(set[&T] vs) = {share(v) | v <- vs};

// tuple[&T1] share(tuple[&T1] _: <v1>) = <share(v1)>;
// tuple[&T1, &T2] share(tuple[&T1, &T2] _: <v1, v2>) = <share(v1), share(v2)>;
// tuple[&T1, &T2, &T3] share(tuple[&T1, &T2, &T3] _: <v1, v2, v3>) = <share(v1), share(v2), share(v3)>;
// tuple[&T1, &T2, &T3, &T4] share(tuple[&T1, &T2, &T3, &T4] _: <v1, v2, v3, v4>) = <share(v1), share(v2), share(v3), share(v4)>;
// tuple[&T1, &T2, &T3, &T4, &T5] share(tuple[&T1, &T2, &T3, &T4, &T5] _: <v1, v2, v3, v4, v5>) = <share(v1), share(v2), share(v3), share(v4), share(v5)>;
// tuple[&T1, &T2, &T3, &T4, &T5, &T6] share(tuple[&T1, &T2, &T3, &T4, &T5, &T6] _: <v1, v2, v3, v4, v5, v6>) = <share(v1), share(v2), share(v3), share(v4), share(v5), share(v6)>;

// map[&T, &U] share(map[&T, &U] kvs) = (share(k): share(v) | k <- kvs, v := kvs[k]);

// Tree share(Tree t) {
//     return top-down-break visit (t) {
//         case value v => share(v) when t !:= v // Inequality not supported on `Tree` and `value`
//     }
// }

void reportSharing(TModel tm, str label="", bool verbose=false) {
    if (!verbose) return;

    clear();
    int vals = 0;
    int refs = 0;

    set[value] xs = {};

    for (/AType x := tm) {
        vals += x notin xs ? 1 : 0;
        refs += add(x) ? 1 : 0;
        xs += x;
    }

    // if (verbose) {
    //     for (AType x <- xs, list[value] ys := get(x), size(ys) > 1) {
    //         println("SHARING (<tm.modelName>): ⚠ <x> (<size(ys)>x: <[identityHashCode(y) | value y <- ys]>)");
    //     }
    // }

    println("SHARING (<tm.modelName>): <vals> / <refs> = <refs == 0 ? "NaN" : floor((100.0 * vals) / refs)>%<label? ? " (<label>)" : "">");
}

@javaClass{analysis.typepal.TModel}
java void clear();

@javaClass{analysis.typepal.TModel}
java bool add(value v);

@javaClass{analysis.typepal.TModel}
java list[value] get(value v);

@javaClass{analysis.typepal.TModel}
java int identityHashCode(value v);
