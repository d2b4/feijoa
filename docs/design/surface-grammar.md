# Surface Language Grammar

This document describes the tokens and concrete syntax of Feijoa's **surface language** (`.fj`) across fragments `F1`–`F6b`. The lexer and parser define the syntax ([correctness.md](correctness.md)), so where this document disagrees with them, this document is wrong. [The last section](#keeping-this-document-true) lists the files it describes.

For semantics and typing rules of the underlying core calculus, see [rule-sheet.md](rule-sheet.md). For authoring idioms, elaboration rules, tactics, and diagnostics, see [guide.md](../guide.md) and [elaborator.md](elaborator.md). Feijoa also prints modules in its core language (`--emit-core`) but does not read that text back ([ADR-27](../decisions/adr-27-no-core-text-format-no-disk-cache.md)); [language.md](language.md) describes it.

## 1. Lexical structure

- **Whitespace:** space (`' '`), tab (`'\t'`), carriage return (`'\r'`), newline (`'\n'`).
- **Comments:** line comments start with `--` and run to the next `\n`. There are no block comments.
- **Identifiers (`Ident`):** start with an alphabetic character or `_`, followed by zero or more alphanumeric characters or `_` (`[A-Za-z_][A-Za-z0-9_]*`), excluding reserved keywords below. Apostrophes (`'`) are not allowed in identifiers.
- **Decimal numerals (`NatLit`):** one or more ASCII digits `[0-9]+`, terminated at a token boundary (an immediately following identifier character such as `2n` is a lexical error). Leading zeros are accepted (`007` is `7`).
- **Punctuation & operators:**
  `->`, `<-`, `:=`, `:`, `=>`, `=`, `\/`, `/\`, `(`, `)`, `[`, `]`, `{`, `}`, `;`, `?`, `|`, `*`, `,`, `.{`, `.`, `<`, `>`, `@`.

### Reserved keywords

These words cannot be used as identifiers or module-name segments:

- **Modules, items & sections:** `module`, `import`, `def`, `opaque`, `theorem`, `axiom`, `instance`, `structure`, `extends`, `where`, `section`, `universe`, `variable`, `include`, `end`
- **Surface expressions:** `let`, `in`, `match`, `return`, `with`, `by`
- **Type formers & universe codes:** `Empty`, `Unit`, `Bool`, `Nat`, `Sum`, `Pi`, `Sigma`, `PathP`, `U`, `El`, `lift`, `Glue`, `List`, `S1`, `Susp`, `Trunc`, `Id`, `Quot`, `Pushout`, `cEmpty`, `cUnit`, `cBool`, `cNat`, `cSum`, `cPi`, `cSigma`, `cPathP`, `cU`, `cGlue`, `cList`, `cS1`, `cSusp`, `cTrunc`, `cId`, `cQuot`, `cPushout`
- **Binders, constructors & Kan operations:** `fun`, `tt`, `true`, `false`, `zero`, `succ`, `inl`, `inr`, `fst`, `snd`, `abort`, `split`, `forall`, `com`, `fhcom`, `coe`, `hcom`, `glue`, `unglue`, `nil`, `cons`, `base`, `loop`, `north`, `south`, `merid`, `inTrunc`, `squash`, `idIn`, `quotIn`, `quotEq`, `quotTrunc`, `inlP`, `inrP`, `glueP`
- **Eliminators & HIT coercions:** `emptyRec`, `boolRec`, `natRec`, `sumRec`, `listRec`, `s1Rec`, `suspRec`, `truncRec`, `idRec`, `quotRec`, `pushoutRec`, `coeSusp`, `coeTrunc`, `coeId`, `coeQuot`, `coePushout`

### Contextual keywords

Ordinary identifiers everywhere outside their grammatical slot:

- **Import clauses:** `qualified`, `as`, `hiding`
- **Levels:** `max` (when followed by a level atom)
- **Expressions:** `Path` (when followed by an atom start), `_` (wildcard / anonymous hole)
- **Tactics inside `by { ... }`:** `intro`, `exact`, `refine`, `apply`, `rfl`, `sym`, `trans`, `ap`, `cong`, `cases`, `induction`, `rewrite`, `ring`, `linarith` (`split` is also a tactic and is already a reserved keyword)

## 2. Modules, imports, items, structures, and sections

```ebnf
Module        ::= "module" ModName Import* Item*
ModName       ::= Ident ("." Ident)*

Import        ::= "import" "qualified" ModName ("as" ModName)?
                | "import" ModName ("as" ModName)? ImportFilter?
ImportFilter  ::= "(" IdentList? ")"
                | "hiding" "(" IdentList? ")"
IdentList     ::= Ident ("," Ident)*

Item          ::= Decl | StructDecl | UniverseDir | VariableDir | IncludeDir | SectionBlock

Decl          ::= "instance"? "def" Ident LevelParams? Param* ":" Expr ":=" Expr
                | ("opaque" | "theorem") Ident LevelParams? Param* ":" Expr ":=" Expr
                | "axiom" Ident LevelParams? Param* ":" Expr

StructDecl    ::= "structure" Ident LevelParams? NonInstParam* ":" Expr
                  ("extends" StructParent ("," StructParent)*)?
                  "where" StructFields "end"
StructParent  ::= (Ident ":")? Expr               (* Expr head must be a var or qualified var *)
StructFields  ::= (Ident ":" Expr (";" Ident ":" Expr)* ";"?)?

UniverseDir   ::= "universe" Ident+
VariableDir   ::= "variable" Param+
IncludeDir    ::= "include" Ident+
SectionBlock  ::= "section" Ident? Item* "end" Ident?
                  (* if a closing Ident is given, it must match the opening Ident *)

LevelParams   ::= ".{" Ident ("," Ident)* "}"
LevelInst     ::= ".{" Lvl ("," Lvl)* "}"

Param         ::= NonInstParam
                | "[" Ident+ ":" Expr "]"         (* instance binder: declarations & variable only *)
NonInstParam  ::= "(" Ident+ ":" Expr ")"         (* explicit binder *)
                | "{" Ident+ ":" Expr "}"         (* implicit binder *)
```

Additional parser checks on items:
- Conflicting import aliases (`buildModAliasesChecked`) are rejected at parse time (`CONFLICTING_IMPORT_ALIAS`).
- Structure parameters and field names (including parent field names, defaulting to `to<ParentName>`) must not be `_` (`EXPECTED_IDENT`) and must be pairwise distinct (`DUPLICATE_PARAM`).
- Instance binders `[x : A]` are accepted only in declarations and `variable` directives, never in `Pi`, `Sigma`, `fun`, or `structure`.

## 3. Universe levels, dimensions, and cofibrations

```ebnf
Lvl           ::= "succ" LvlAtom
                | "max" LvlAtom LvlAtom           (* contextual when followed by LvlAtom *)
                | LvlAtom
LvlAtom       ::= NatLit | Ident | "(" Lvl ")"

Dim           ::= NatLit | Ident                  (* the NatLit must have the value 0 or 1 *)

(* Precedence (lowest to highest): forall < \/ < /\ < atom *)
Cof           ::= "forall" Ident "." Cof | CofOr
CofOr         ::= CofAnd ("\/" CofOr)?            (* right-associative *)
CofAnd        ::= CofAtom ("/\" CofAnd)?          (* right-associative *)
CofAtom       ::= Dim "=" Dim | "(" Cof ")"
```

Note that `U`, `cEmpty`, `cUnit`, `cBool`, `cNat`, `cS1`, and `cU` take `LvlAtom` arguments (so write `U (succ u)`), whereas `.{...}` takes full `Lvl` expressions (so `.{succ u, max u v}` needs no parentheses).

## 4. Expressions

Operator precedence from lowest to highest:
1. `->` (right-associative non-dependent arrow)
2. `*` (right-associative non-dependent product)
3. `=` and `=[Expr]` (non-associative path equality)
4. Prefix forms (`Pi`, `Sigma`, `fun`, `<i>`, `let`, `match`, `by`, constructors, eliminators, Kan ops) and left-associative application (`f x`, `p @ r`, `f {{e}}`)
5. Atoms and postfix `.field` projections

```ebnf
Expr          ::= ProdExpr ("->" Expr)?
ProdExpr      ::= PathEqExpr ("*" ProdExpr)?
PathEqExpr    ::= CoreExpr ("=" CoreExpr | "=" "[" Expr "]" CoreExpr)?

CoreExpr      ::= "Sum" Atom Atom
                | "Pi" NonInstParam+ "->" Expr
                | "Sigma" NonInstParam+ "*" Expr
                | "PathP" "(" Ident "." Expr ")" Atom Atom
                | "Path" Atom Atom Atom           (* contextual when followed by Atom *)
                | "U" LvlAtom | "El" Atom | "lift" Atom
                | ("cEmpty" | "cUnit" | "cBool" | "cNat" | "cS1") LvlAtom
                | "cU" LvlAtom LvlAtom
                | "cSum" Atom Atom
                | "cPi" "(" Ident ":" Expr ")" "->" Expr
                | "cSigma" "(" Ident ":" Expr ")" "*" Expr
                | "cPathP" "(" Ident "." Expr ")" Atom Atom
                | "Glue"  "[" Cof "->" "(" Expr "," Expr ")" "]" Atom
                | "cGlue" "[" Cof "->" "(" Expr "," Expr ")" "]" Atom
                | "glue"  "[" Cof "->" "(" Expr "," Expr "," Expr ")" "]" Atom Atom
                | "unglue" "[" Cof "->" Expr "]" Atom Atom
                | ("List" | "cList" | "Susp" | "cSusp" | "Trunc" | "cTrunc") Atom
                | ("Id" | "cId") Atom Atom Atom
                | "idIn" "[" Cof "]" Atom
                | ("Quot" | "cQuot") Atom "(" Ident Ident "." Expr ")"
                | "quotIn" Atom
                | "quotEq" Atom Atom Atom Dim
                | "quotTrunc" Atom Atom Atom Atom Dim Dim
                | ("Pushout" | "cPushout") Atom Atom Atom Atom Atom
                | ("inlP" | "inrP") Atom
                | "glueP" Atom Dim                (* short form: f, g inferred from expected type *)
                | "glueP" Atom Atom Atom Dim      (* explicit form: glueP f g c r *)
                | "fun" LamParam+ "=>" Expr
                | "<" Ident ">" Expr
                | ("fst" | "snd") Atom AppTail
                | ("succ" | "inl" | "inr" | "inTrunc") Atom
                | "cons" Atom Atom
                | "loop" Dim
                | "merid" Atom Dim
                | "squash" Atom Atom Dim
                | "emptyRec" OptMotive Atom
                | "boolRec"  OptMotive Atom Atom Atom
                | "natRec"   OptMotive Atom "(" Ident Ident "." Expr ")" Atom
                | "sumRec"   OptMotive "(" Ident "." Expr ")" "(" Ident "." Expr ")" Atom
                | "listRec"  OptMotive Atom "(" Ident Ident Ident "." Expr ")" Atom
                | "s1Rec"    OptMotive Atom "(" Ident "." Expr ")" Atom
                | "suspRec"  OptMotive Atom Atom "(" Ident Ident "." Expr ")" Atom
                | "truncRec" OptMotive "(" Ident "." Expr ")" Atom Atom
                | "idRec"    "(" Ident Ident "." Expr ")" Atom Atom Atom Atom
                | "quotRec"  OptMotive "(" Ident "." Expr ")" Atom Atom Atom
                | "pushoutRec" OptMotive "(" Ident "." Expr ")" "(" Ident "." Expr ")"
                               "(" Ident Ident "." Expr ")" Atom
                | "split" "[" Cof "->" Expr "|" Cof "->" Expr "]"
                | "com"   "(" Ident "." Expr ")" Dim Dim "[" Cof "->" Ident "." Expr "]" Atom
                | ("fhcom" | "hcom") Atom Dim Dim "[" Cof "->" Ident "." Expr "]" Atom
                | ("coe" | "coeSusp" | "coeTrunc") "(" Ident "." Expr ")" Dim Dim Atom
                | "coeId" "(" Ident "." Expr "," Expr "," Expr ")" Dim Dim Atom
                | "coeQuot" "(" Ident "." Expr "," "(" Ident Ident "." Expr ")" ")" Dim Dim Atom
                | "coePushout" "(" Ident "." Expr "," Expr "," Expr "," Expr "," Expr ")" Dim Dim Atom
                | "let" Ident (":" Expr)? ":=" Expr "in" Expr
                | "match" Expr ("return" OptMotive)? "with" Branch* "end"
                | "by" "{" TacticList? "}"
                | App

LamParam      ::= Ident | NonInstParam
OptMotive     ::= "_" | "(" Ident "." Expr ")"

App           ::= Atom AppTail
AppTail       ::= (Atom | "@" Dim | "{" "{" Expr "}" "}")*

Atom          ::= AtomBase ("." Ident)*
AtomBase      ::= "Empty" | "Unit" | "Bool" | "Nat" | "S1"
                | "tt" | "true" | "false" | "zero" | "abort" | "nil" | "base"
                | "north" | "south" | NatLit
                | "_" | "?" Ident
                | "@" ModName LevelInst?
                | ModName LevelInst?
                | "(" Expr "," Expr ")"           (* pair *)
                | "(" Expr ":" Expr ")"           (* type annotation *)
                | "(" Expr ")"                    (* grouping *)
```

**`@` after a function.** In `AppTail`, `@` always starts a path application, so the parser reads `f @g` as `f @ g`, with `g` a dimension. To pass a global with its implicit arguments left explicit, write parentheses: `f (@g)`. The `"@" ModName` form of an atom is read only where no function comes before it: at the head of an application, or directly after a keyword that takes atoms, as in `succ @g`.

**Dotted names and `.field`.** The parser reads `x.y.z`, and an optional `.{...}` after it, as one name. A `.Ident` after that `.{...}`, or after any other atom, is a projection at once: `(e).f`, `x.{0}.f`.

Once it has read the whole module, `rewriteKnownModItems` decides what each dotted name without `@` means:
- If the current module, an imported module or an import alias is a proper prefix of the name, the longest such prefix is the module. The next segment is the declaration, and any segments after it are projections.
- Otherwise the first segment is an unqualified name and the rest are projections.
- A name with `.{...}` is never split into projections this way.

Local variables play no part. Where `x` is both a module or alias and a local variable, `x.f` is the declaration `f` of the module.

## 5. `match` patterns and `by { ... }` tactics

```ebnf
Branch        ::= "|" Pat "=>" Expr
Pat           ::= "true" | "false"
                | "zero" | "succ" Ident
                | "inl" Ident | "inr" Ident
                | "nil" | "cons" Ident Ident
                | "base" | "loop" Ident
                | "north" | "south" | "merid" Ident Ident
                | "inTrunc" Ident | "squash"
```

(`Quot` and `Pushout` eliminate via `quotRec`/`pushoutRec` or `by { cases x }`, not `match` patterns.)

```ebnf
TacticList    ::= Tactic (";" Tactic)* ";"?       (* empty block `{}` also accepted *)
Tactic        ::= "intro" "<" Ident ">"
                | "intro" Ident+
                | ("exact" | "refine" | "apply" | "trans" | "ap" | "cong") Expr
                | "rfl" | "sym" | "split"
                | ("cases" | "induction") Ident
                | "rewrite" "<-"? Expr
                | ("ring" | "linarith") Expr ("," Expr)*
```

## Keeping this document true

This document describes these files. A pull request that changes what one of them accepts updates this document too:

- tokens and reserved words: [`Feijoa/Frontend/Lexer.lean`](../../Feijoa/Frontend/Lexer.lean) and [`Feijoa/Frontend/Surface/Lexer.lean`](../../Feijoa/Frontend/Surface/Lexer.lean);
- productions: [`Feijoa/Frontend/Surface/Parser.lean`](../../Feijoa/Frontend/Surface/Parser.lean);
- how dotted names are read, and structures: [`Feijoa/Frontend/Surface/Struct.lean`](../../Feijoa/Frontend/Surface/Struct.lean);
- sections: [`Feijoa/Frontend/Surface/Section.lean`](../../Feijoa/Frontend/Surface/Section.lean).

Gate `[7/7]` of `scripts/verify.sh` compares the [reserved keywords](#reserved-keywords) with the two lexers. Nothing checks the productions.
