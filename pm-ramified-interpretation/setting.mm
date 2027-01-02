$( ==== setting.mm: what is added to pm-ramified.mm of the Principia formalization (https://github.com/willmcginnis/principia-mathematica-lean, MIT OR Apache-2.0,
   Copyright (c) 2026 Will McGinnis), which has to stand before it. This text is under the same licence. First part: three new kinds of variable, and twelve definitions.
   PM = Principia Mathematica, first edition, Vol. I (1910) and, for *110 to *120, Vol. II (1912). $)

$( ---- Syntax: PM p. 171, a function with functions among its arguments. One kind up from f! x and from f!! x y. $)
$c q1 ab-q1 q2 ab-q2 q3 ab-q3 Rem Eqc Eqn Zero Suc Her Nci Infin Op Recc Recr Recs $.
$( q1: a predicative function of a predicative function: a class of classes; the numbers are among them $)
$v A!' B!' C!' D!' E!' I!' J!' K!' L!' M!' N!' O!' PH1 PS1 $.
v.A_q1 $f q1 A!' $.
v.B_q1 $f q1 B!' $.
v.C_q1 $f q1 C!' $.
v.D_q1 $f q1 D!' $.
v.E_q1 $f q1 E!' $.
v.I_q1 $f q1 I!' $.
v.J_q1 $f q1 J!' $.
v.K_q1 $f q1 K!' $.
v.L_q1 $f q1 L!' $.
v.M_q1 $f q1 M!' $.
v.N_q1 $f q1 N!' $.
v.O_q1 $f q1 O!' $.
v.PH1 $f ab-q1 PH1 $.
v.PS1 $f ab-q1 PS1 $.
$( q2: a predicative function of one q1: a class of classes of classes $)
$v S!'' T!'' U!'' V!'' PH2 PS2 $.
v.S_q2 $f q2 S!'' $.
v.T_q2 $f q2 T!'' $.
v.U_q2 $f q2 U!'' $.
v.V_q2 $f q2 V!'' $.
v.PH2 $f ab-q2 PH2 $.
v.PS2 $f ab-q2 PS2 $.
$( q3: a predicative function of two q1: a relation between classes of classes $)
$v P!!'' Q!!'' R!!'' W!!'' PH3 PS3 $.
v.P_q3 $f q3 P!!'' $.
v.Q_q3 $f q3 Q!!'' $.
v.R_q3 $f q3 R!!'' $.
v.W_q3 $f q3 W!!'' $.
v.PH3 $f ab-q3 PH3 $.
v.PS3 $f ab-q3 PS3 $.
wapp-q1 $a wff ( N!' f! ) $.
wapp-q2 $a wff ( S!'' N!' ) $.
wapp-q3 $a wff ( R!!'' M!' N!' ) $.
wap-q1 $a wff ( PH1 M!' ) $.
wall-q1 $a wff ( all PH1 ) $.
wex-q1 $a wff ( ex PH1 ) $.
tlam-q1 $a ab-q1 ( \ M!' . p ) $.
wap-q2 $a wff ( PH2 S!'' ) $.
wall-q2 $a wff ( all PH2 ) $.
wex-q2 $a wff ( ex PH2 ) $.
tlam-q2 $a ab-q2 ( \ S!'' . p ) $.
wap-q3 $a wff ( PH3 R!!'' ) $.
wall-q3 $a wff ( all PH3 ) $.
wex-q3 $a wff ( ex PH3 ) $.
tlam-q3 $a ab-q3 ( \ R!!'' . p ) $.

$( ---- From PM's text, at the three new kinds. p. 172: our primitive propositions are to apply to variables of any order. $)
ax-10.1-q1 $a |- ( ( all PH1 ) -> ( PH1 M!' ) ) $.
${ $d M!' PH1 $. ax-10.11-q1.1 $e |- ( PH1 M!' ) $. ax-10.11-q1 $a |- ( all PH1 ) $. $}
${ $d M!' p $. $d M!' PH1 $. ax-10.12-q1 $a |- ( ( all ( \ M!' . ( p \/ ( PH1 M!' ) ) ) ) -> ( p \/ ( all PH1 ) ) ) $. $}
${ $d M!' PH1 $. df-ex-q1 $a |- [ ( ex PH1 ) =Df -. ( all ( \ M!' . -. ( PH1 M!' ) ) ) ] $. $}
ax-10.1-q2 $a |- ( ( all PH2 ) -> ( PH2 S!'' ) ) $.
${ $d S!'' PH2 $. ax-10.11-q2.1 $e |- ( PH2 S!'' ) $. ax-10.11-q2 $a |- ( all PH2 ) $. $}
${ $d S!'' p $. $d S!'' PH2 $. ax-10.12-q2 $a |- ( ( all ( \ S!'' . ( p \/ ( PH2 S!'' ) ) ) ) -> ( p \/ ( all PH2 ) ) ) $. $}
${ $d S!'' PH2 $. df-ex-q2 $a |- [ ( ex PH2 ) =Df -. ( all ( \ S!'' . -. ( PH2 S!'' ) ) ) ] $. $}
ax-10.1-q3 $a |- ( ( all PH3 ) -> ( PH3 R!!'' ) ) $.
${ $d R!!'' PH3 $. ax-10.11-q3.1 $e |- ( PH3 R!!'' ) $. ax-10.11-q3 $a |- ( all PH3 ) $. $}
${ $d R!!'' p $. $d R!!'' PH3 $. ax-10.12-q3 $a |- ( ( all ( \ R!!'' . ( p \/ ( PH3 R!!'' ) ) ) ) -> ( p \/ ( all PH3 ) ) ) $. $}
${ $d R!!'' PH3 $. df-ex-q3 $a |- [ ( ex PH3 ) =Df -. ( all ( \ R!!'' . -. ( PH3 R!!'' ) ) ) ] $. $}
$( Reducibility, p. 174, *12.1 and *12.11, `whatever may be the type of their arguments'. PM's phi x is here any formula p. $)
${ $d N!' p $. $d N!' f! $. ax-12.1-q1 $a |- ( ex ( \ N!' . ( all ( \ f! . ( p <-> ( N!' f! ) ) ) ) ) ) $. $}
${ $d S!'' p $. $d S!'' N!' $. ax-12.1-q2 $a |- ( ex ( \ S!'' . ( all ( \ N!' . ( p <-> ( S!'' N!' ) ) ) ) ) ) $. $}
${ $d R!!'' p $. $d R!!'' M!' $. $d R!!'' N!' $. $d M!' N!' $. ax-12.11-q3 $a |- ( ex ( \ R!!'' . ( all ( \ M!' . ( all ( \ N!' . ( p <-> ( R!!'' M!' N!' ) ) ) ) ) ) ) ) $. $}

$( ---- Not from PM's text: judgment rules, as Part 4 of the file has them for f!. Each says that two formulas are one
   formula once a variable is put in or a bound one renamed. $)
${ $d M!' p $. cv-bvac-q1 $a |- [ ( ( \ M!' . p ) N!' ) =Df p ] $. $}
cv-bneg-q1 $a |- [ ( ( \ M!' . -. p ) N!' ) =Df -. ( ( \ M!' . p ) N!' ) ] $.
cv-bor-q1 $a |- [ ( ( \ M!' . ( p \/ q ) ) N!' ) =Df ( ( ( \ M!' . p ) N!' ) \/ ( ( \ M!' . q ) N!' ) ) ] $.
${ $d M!' PH1 $. cv-bap-q1 $a |- [ ( ( \ M!' . ( PH1 M!' ) ) N!' ) =Df ( PH1 N!' ) ] $. $}
${ cv-all-q1.1 $e |- [ p =Df q ] $. cv-all-q1 $a |- [ ( all ( \ M!' . p ) ) =Df ( all ( \ M!' . q ) ) ] $. $}
${ cv-red-q1.1 $e |- [ p =Df q ] $. cv-red-q1 $a |- [ ( ( \ M!' . p ) N!' ) =Df ( ( \ M!' . q ) N!' ) ] $. $}
${ $d M!' N!' $. $d N!' p $. cv-cbv-q1.1 $e |- [ ( ( \ M!' . p ) N!' ) =Df q ] $. cv-cbv-q1 $a |- [ ( all ( \ M!' . p ) ) =Df ( all ( \ N!' . q ) ) ] $. $}
${ $d S!'' p $. cv-bvac-q2 $a |- [ ( ( \ S!'' . p ) T!'' ) =Df p ] $. $}
cv-bneg-q2 $a |- [ ( ( \ S!'' . -. p ) T!'' ) =Df -. ( ( \ S!'' . p ) T!'' ) ] $.
cv-bor-q2 $a |- [ ( ( \ S!'' . ( p \/ q ) ) T!'' ) =Df ( ( ( \ S!'' . p ) T!'' ) \/ ( ( \ S!'' . q ) T!'' ) ) ] $.
${ $d S!'' PH2 $. cv-bap-q2 $a |- [ ( ( \ S!'' . ( PH2 S!'' ) ) T!'' ) =Df ( PH2 T!'' ) ] $. $}
${ cv-all-q2.1 $e |- [ p =Df q ] $. cv-all-q2 $a |- [ ( all ( \ S!'' . p ) ) =Df ( all ( \ S!'' . q ) ) ] $. $}
${ cv-red-q2.1 $e |- [ p =Df q ] $. cv-red-q2 $a |- [ ( ( \ S!'' . p ) T!'' ) =Df ( ( \ S!'' . q ) T!'' ) ] $. $}
${ $d S!'' T!'' $. $d T!'' p $. cv-cbv-q2.1 $e |- [ ( ( \ S!'' . p ) T!'' ) =Df q ] $. cv-cbv-q2 $a |- [ ( all ( \ S!'' . p ) ) =Df ( all ( \ T!'' . q ) ) ] $. $}
${ $d R!!'' p $. cv-bvac-q3 $a |- [ ( ( \ R!!'' . p ) Q!!'' ) =Df p ] $. $}
cv-bneg-q3 $a |- [ ( ( \ R!!'' . -. p ) Q!!'' ) =Df -. ( ( \ R!!'' . p ) Q!!'' ) ] $.
cv-bor-q3 $a |- [ ( ( \ R!!'' . ( p \/ q ) ) Q!!'' ) =Df ( ( ( \ R!!'' . p ) Q!!'' ) \/ ( ( \ R!!'' . q ) Q!!'' ) ) ] $.
${ $d R!!'' PH3 $. cv-bap-q3 $a |- [ ( ( \ R!!'' . ( PH3 R!!'' ) ) Q!!'' ) =Df ( PH3 Q!!'' ) ] $. $}
${ cv-all-q3.1 $e |- [ p =Df q ] $. cv-all-q3 $a |- [ ( all ( \ R!!'' . p ) ) =Df ( all ( \ R!!'' . q ) ) ] $. $}
${ cv-red-q3.1 $e |- [ p =Df q ] $. cv-red-q3 $a |- [ ( ( \ R!!'' . p ) Q!!'' ) =Df ( ( \ R!!'' . q ) Q!!'' ) ] $. $}
${ $d R!!'' Q!!'' $. $d Q!!'' p $. cv-cbv-q3.1 $e |- [ ( ( \ R!!'' . p ) Q!!'' ) =Df q ] $. cv-cbv-q3 $a |- [ ( all ( \ R!!'' . p ) ) =Df ( all ( \ Q!!'' . q ) ) ] $. $}
cv-ball-0-q1 $a |- [ ( ( \ x . ( all ( \ K!' . p ) ) ) y ) =Df ( all ( \ K!' . ( ( \ x . p ) y ) ) ) ] $.
cv-ball-0-q2 $a |- [ ( ( \ x . ( all ( \ U!'' . p ) ) ) y ) =Df ( all ( \ U!'' . ( ( \ x . p ) y ) ) ) ] $.
cv-ball-0-q3 $a |- [ ( ( \ x . ( all ( \ P!!'' . p ) ) ) y ) =Df ( all ( \ P!!'' . ( ( \ x . p ) y ) ) ) ] $.
cv-ball-1-q1 $a |- [ ( ( \ x! . ( all ( \ K!' . p ) ) ) y! ) =Df ( all ( \ K!' . ( ( \ x! . p ) y! ) ) ) ] $.
cv-ball-1-q2 $a |- [ ( ( \ x! . ( all ( \ U!'' . p ) ) ) y! ) =Df ( all ( \ U!'' . ( ( \ x! . p ) y! ) ) ) ] $.
cv-ball-1-q3 $a |- [ ( ( \ x! . ( all ( \ P!!'' . p ) ) ) y! ) =Df ( all ( \ P!!'' . ( ( \ x! . p ) y! ) ) ) ] $.
cv-ball-q1-0 $a |- [ ( ( \ M!' . ( all ( \ z . p ) ) ) N!' ) =Df ( all ( \ z . ( ( \ M!' . p ) N!' ) ) ) ] $.
cv-ball-q1-1 $a |- [ ( ( \ M!' . ( all ( \ z! . p ) ) ) N!' ) =Df ( all ( \ z! . ( ( \ M!' . p ) N!' ) ) ) ] $.
${ $d M!' K!' $. $d N!' K!' $. cv-ball-q1-q1 $a |- [ ( ( \ M!' . ( all ( \ K!' . p ) ) ) N!' ) =Df ( all ( \ K!' . ( ( \ M!' . p ) N!' ) ) ) ] $. $}
cv-ball-q1-q2 $a |- [ ( ( \ M!' . ( all ( \ U!'' . p ) ) ) N!' ) =Df ( all ( \ U!'' . ( ( \ M!' . p ) N!' ) ) ) ] $.
cv-ball-q1-q3 $a |- [ ( ( \ M!' . ( all ( \ P!!'' . p ) ) ) N!' ) =Df ( all ( \ P!!'' . ( ( \ M!' . p ) N!' ) ) ) ] $.
cv-ball-q2-0 $a |- [ ( ( \ S!'' . ( all ( \ z . p ) ) ) T!'' ) =Df ( all ( \ z . ( ( \ S!'' . p ) T!'' ) ) ) ] $.
cv-ball-q2-1 $a |- [ ( ( \ S!'' . ( all ( \ z! . p ) ) ) T!'' ) =Df ( all ( \ z! . ( ( \ S!'' . p ) T!'' ) ) ) ] $.
cv-ball-q2-q1 $a |- [ ( ( \ S!'' . ( all ( \ K!' . p ) ) ) T!'' ) =Df ( all ( \ K!' . ( ( \ S!'' . p ) T!'' ) ) ) ] $.
${ $d S!'' U!'' $. $d T!'' U!'' $. cv-ball-q2-q2 $a |- [ ( ( \ S!'' . ( all ( \ U!'' . p ) ) ) T!'' ) =Df ( all ( \ U!'' . ( ( \ S!'' . p ) T!'' ) ) ) ] $. $}
cv-ball-q2-q3 $a |- [ ( ( \ S!'' . ( all ( \ P!!'' . p ) ) ) T!'' ) =Df ( all ( \ P!!'' . ( ( \ S!'' . p ) T!'' ) ) ) ] $.
cv-ball-q3-0 $a |- [ ( ( \ R!!'' . ( all ( \ z . p ) ) ) Q!!'' ) =Df ( all ( \ z . ( ( \ R!!'' . p ) Q!!'' ) ) ) ] $.
cv-ball-q3-1 $a |- [ ( ( \ R!!'' . ( all ( \ z! . p ) ) ) Q!!'' ) =Df ( all ( \ z! . ( ( \ R!!'' . p ) Q!!'' ) ) ) ] $.
cv-ball-q3-q1 $a |- [ ( ( \ R!!'' . ( all ( \ K!' . p ) ) ) Q!!'' ) =Df ( all ( \ K!' . ( ( \ R!!'' . p ) Q!!'' ) ) ) ] $.
cv-ball-q3-q2 $a |- [ ( ( \ R!!'' . ( all ( \ U!'' . p ) ) ) Q!!'' ) =Df ( all ( \ U!'' . ( ( \ R!!'' . p ) Q!!'' ) ) ) ] $.
${ $d R!!'' P!!'' $. $d Q!!'' P!!'' $. cv-ball-q3-q3 $a |- [ ( ( \ R!!'' . ( all ( \ P!!'' . p ) ) ) Q!!'' ) =Df ( all ( \ P!!'' . ( ( \ R!!'' . p ) Q!!'' ) ) ) ] $. $}
$( Into the places of the new atoms. $)
cv-bapp-q1 $a |- [ ( ( \ M!' . ( M!' f! ) ) N!' ) =Df ( N!' f! ) ] $.
cv-bapp-q1a $a |- [ ( ( \ f! . ( N!' f! ) ) g! ) =Df ( N!' g! ) ] $.
cv-bapp-q2 $a |- [ ( ( \ S!'' . ( S!'' N!' ) ) T!'' ) =Df ( T!'' N!' ) ] $.
cv-bapp-q2a $a |- [ ( ( \ M!' . ( S!'' M!' ) ) N!' ) =Df ( S!'' N!' ) ] $.
cv-bapp-q3 $a |- [ ( ( \ R!!'' . ( R!!'' M!' N!' ) ) Q!!'' ) =Df ( Q!!'' M!' N!' ) ] $.
${ $d M!' K!' $. cv-bapp-q3a $a |- [ ( ( \ M!' . ( R!!'' M!' K!' ) ) N!' ) =Df ( R!!'' N!' K!' ) ] $. $}
${ $d M!' K!' $. cv-bapp-q3b $a |- [ ( ( \ M!' . ( R!!'' K!' M!' ) ) N!' ) =Df ( R!!'' K!' N!' ) ] $. $}

$( ---- Definitions. Each right side has only the variables of the left side free; $d keeps each bound one
   apart from these and from the other bound ones. $)
$( g is f without the member y. xi - iota'y, as in *110.632, p. 86; the sign of classes, *22.05 and *51.01, is written out $)
wrem $a wff ( Rem g! f! y ) $.
${ $d g! u $. $d f! u $. $d y u $. df-rem $a |- [ ( Rem g! f! y ) =Df ( all ( \ u . ( ( g! u ) <-> ( ( f! u ) /\ -. ( u = y ) ) ) ) ) ] $. $}
$( f and g have the same members. equality of classes, *20.43 $)
weqc $a wff ( Eqc f! g! ) $.
${ $d f! u $. $d g! u $. df-eqc $a |- [ ( Eqc f! g! ) =Df ( all ( \ u . ( ( f! u ) <-> ( g! u ) ) ) ) ] $. $}
$( M and N have the same members. the same, one kind up $)
weqn $a wff ( Eqn M!' N!' ) $.
${ $d M!' f! $. $d N!' f! $. df-eqn $a |- [ ( Eqn M!' N!' ) =Df ( all ( \ f! . ( ( M!' f! ) <-> ( N!' f! ) ) ) ) ] $. $}
$( N holds of the empty classes and of nothing else. 0 = iota'Lambda, *54.01; *101.1, p. 19 $)
wzero $a wff ( Zero N!' ) $.
${ $d N!' f! u $. df-zero $a |- [ ( Zero N!' ) =Df ( all ( \ f! . ( ( N!' f! ) <-> -. ( ex ( \ u . ( f! u ) ) ) ) ) ) ] $. $}
$( M is N + 1: a class is in M when it has a member without which it is in N. *110.632, p. 86; there mu stands under sm, which changes nothing for an inductive number within one type; for any other class of classes this is our extension $)
wsuc $a wff ( Suc N!' M!' ) $.
${ $d N!' f! y g! $. $d M!' f! y g! $. df-suc $a |- [ ( Suc N!' M!' ) =Df ( all ( \ f! . ( ( M!' f! ) <-> ( ex ( \ y . ( ( f! y ) /\ ( ex ( \ g! . ( ( Rem g! f! y ) /\ ( N!' g! ) ) ) ) ) ) ) ) ) ) ] $. $}
$( S contains 0 and, with N, also N + 1. the hypothesis in *120.101, p. 211 $)
wher $a wff ( Her S!'' ) $.
${ $d S!'' N!' M!' $. df-her $a |- [ ( Her S!'' ) =Df ( ( all ( \ N!' . ( ( Zero N!' ) -> ( S!'' N!' ) ) ) ) /\ ( all ( \ N!' . ( all ( \ M!' . ( ( ( S!'' N!' ) /\ ( Suc N!' M!' ) ) -> ( S!'' M!' ) ) ) ) ) ) ) ] $. $}
$( N is an inductive number. NC induct, *120.01, p. 210, as *120.101, p. 211, writes it out $)
wnci $a wff ( Nci N!' ) $.
${ $d N!' S!'' $. df-nci $a |- [ ( Nci N!' ) =Df ( all ( \ S!'' . ( ( Her S!'' ) -> ( S!'' N!' ) ) ) ) ] $. $}
$( every inductive number has a class with that many members. Infin ax, *120.03, p. 210, for classes of individuals $)
winfin $a wff Infin $.
${ $d N!' f! $. df-infin $a |- [ Infin =Df ( all ( \ N!' . ( ( Nci N!' ) -> ( ex ( \ f! . ( N!' f! ) ) ) ) ) ) ] $. $}
$( W is a function on the inductive numbers, with inductive numbers as values, and does not tell equal numbers apart. ours $)
wop $a wff ( Op W!!'' ) $.
${ $d W!!'' K!' J!' L!' I!' $. df-op $a |- [ ( Op W!!'' ) =Df ( ( all ( \ K!' . ( ( Nci K!' ) -> ( ex ( \ J!' . ( ( ( Nci J!' ) /\ ( W!!'' K!' J!' ) ) /\ ( all ( \ L!' . ( ( W!!'' K!' L!' ) -> ( Eqn L!' J!' ) ) ) ) ) ) ) ) ) ) /\ ( all ( \ K!' . ( all ( \ L!' . ( all ( \ J!' . ( all ( \ I!' . ( ( ( ( Eqn K!' L!' ) /\ ( Eqn J!' I!' ) ) /\ ( W!!'' K!' J!' ) ) -> ( W!!'' L!' I!' ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( Q takes 0 to N and, when it takes M to K, takes M + 1 to W of K. ours; the pattern of *90.01 $)
wrecc $a wff ( Recc N!' W!!'' Q!!'' ) $.
${ $d N!' M!' K!' I!' J!' $. $d W!!'' M!' K!' I!' J!' $. $d Q!!'' M!' K!' I!' J!' $. df-recc $a |- [ ( Recc N!' W!!'' Q!!'' ) =Df ( ( all ( \ M!' . ( all ( \ K!' . ( ( ( Zero M!' ) /\ ( Eqn K!' N!' ) ) -> ( Q!!'' M!' K!' ) ) ) ) ) ) /\ ( all ( \ M!' . ( all ( \ K!' . ( all ( \ I!' . ( all ( \ J!' . ( ( ( Q!!'' M!' K!' ) /\ ( ( Suc M!' I!' ) /\ ( W!!'' K!' J!' ) ) ) -> ( Q!!'' I!' J!' ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( every such Q takes M to K. ours; the pattern of *90.01 $)
wrecr $a wff ( Recr N!' W!!'' M!' K!' ) $.
${ $d N!' Q!!'' $. $d W!!'' Q!!'' $. $d M!' Q!!'' $. $d K!' Q!!'' $. df-recr $a |- [ ( Recr N!' W!!'' M!' K!' ) =Df ( all ( \ Q!!'' . ( ( Recc N!' W!!'' Q!!'' ) -> ( Q!!'' M!' K!' ) ) ) ) ] $. $}
$( R is the function that starts at N and goes on by W: R of 0 is N, R of M + 1 is W of (R of M), and on inductive numbers R has one value, an inductive number. ours; the book has no general recursion here $)
wrecs $a wff ( Recs N!' W!!'' R!!'' ) $.
${ $d N!' M!' K!' L!' J!' $. $d W!!'' M!' K!' L!' J!' $. $d R!!'' M!' K!' L!' J!' $. df-recs $a |- [ ( Recs N!' W!!'' R!!'' ) =Df ( ( all ( \ M!' . ( all ( \ K!' . ( ( Zero M!' ) -> ( ( R!!'' M!' K!' ) <-> ( Eqn K!' N!' ) ) ) ) ) ) ) /\ ( ( all ( \ M!' . ( all ( \ K!' . ( all ( \ L!' . ( ( ( Nci M!' ) /\ ( Suc M!' K!' ) ) -> ( ( R!!'' K!' L!' ) <-> ( ex ( \ J!' . ( ( R!!'' M!' J!' ) /\ ( W!!'' J!' L!' ) ) ) ) ) ) ) ) ) ) ) ) /\ ( all ( \ M!' . ( ( Nci M!' ) -> ( ex ( \ K!' . ( ( ( Nci K!' ) /\ ( R!!'' M!' K!' ) ) /\ ( all ( \ L!' . ( ( R!!'' M!' L!' ) -> ( Eqn L!' K!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}

$( ==== Second part: pairs of numbers, codes of formulas, and the signs for what PM.t2_01 to PM.t2_08 of the file need. No line that asserts a proposition. $)
$c One Two Dbl Pair Var Neg Dis Imp Fcl Fml Sb08 Sb05 Sb06 Sb04 Sb02 Sb03 Sb01 Sb07 Tcl Thm Nrec Frec Ncl Nval Gcl Fval $.
$v P!' Q!' R!' X!' Y!' Z!' F!' G!' H!' S!' T!' U!' V!' W!' $.
v.P_q1 $f q1 P!' $.
v.Q_q1 $f q1 Q!' $.
v.R_q1 $f q1 R!' $.
v.X_q1 $f q1 X!' $.
v.Y_q1 $f q1 Y!' $.
v.Z_q1 $f q1 Z!' $.
v.F_q1 $f q1 F!' $.
v.G_q1 $f q1 G!' $.
v.H_q1 $f q1 H!' $.
v.S_q1 $f q1 S!' $.
v.T_q1 $f q1 T!' $.
v.U_q1 $f q1 U!' $.
v.V_q1 $f q1 V!' $.
v.W_q1 $f q1 W!' $.
$v F!!'' G!!'' H!!'' U!!'' V!!'' $.
v.F_q3 $f q3 F!!'' $.
v.G_q3 $f q3 G!!'' $.
v.H_q3 $f q3 H!!'' $.
v.U_q3 $f q3 U!!'' $.
v.V_q3 $f q3 V!!'' $.
$( 1 $)
ws-one $a wff ( One M!' ) $.
${ $d M!' Z!' $. df-s-one $a |- [ ( One M!' ) =Df ( ex ( \ Z!' . ( ( Zero Z!' ) /\ ( Suc Z!' M!' ) ) ) ) ] $. $}
$( N is M + 2 $)
ws-two $a wff ( Two M!' N!' ) $.
${ $d M!' K!' $. $d N!' K!' $. df-s-two $a |- [ ( Two M!' N!' ) =Df ( ex ( \ K!' . ( ( Suc M!' K!' ) /\ ( Suc K!' N!' ) ) ) ) ] $. $}
$( N is 2M $)
ws-dbl $a wff ( Dbl M!' N!' ) $.
${ $d M!' W!!'' K!' I!' Z!' $. $d N!' W!!'' K!' I!' Z!' $. df-s-dbl $a |- [ ( Dbl M!' N!' ) =Df ( ex ( \ W!!'' . ( ( all ( \ K!' . ( all ( \ I!' . ( ( W!!'' K!' I!' ) <-> ( Two K!' I!' ) ) ) ) ) ) /\ ( ex ( \ Z!' . ( ( Zero Z!' ) /\ ( Recr Z!' W!!'' M!' N!' ) ) ) ) ) ) ) ] $. $}
$( K is the pair of M and N, 2^M (2N + 1) $)
ws-pair $a wff ( Pair M!' N!' K!' ) $.
${ $d M!' W!!'' I!' J!' D!' E!' $. $d N!' W!!'' I!' J!' D!' E!' $. $d K!' W!!'' I!' J!' D!' E!' $. df-s-pair $a |- [ ( Pair M!' N!' K!' ) =Df ( ex ( \ W!!'' . ( ( all ( \ I!' . ( all ( \ J!' . ( ( W!!'' I!' J!' ) <-> ( Dbl I!' J!' ) ) ) ) ) ) /\ ( ex ( \ D!' . ( ( Dbl N!' D!' ) /\ ( ex ( \ E!' . ( ( Suc D!' E!' ) /\ ( Recr E!' W!!'' M!' K!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the code of the variable N $)
ws-var $a wff ( Var N!' C!' ) $.
${ $d N!' Z!' $. $d C!' Z!' $. df-s-var $a |- [ ( Var N!' C!' ) =Df ( ex ( \ Z!' . ( ( Zero Z!' ) /\ ( Pair Z!' N!' C!' ) ) ) ) ] $. $}
$( C is the code of not-P $)
ws-neg $a wff ( Neg P!' C!' ) $.
${ $d P!' O!' $. $d C!' O!' $. df-s-neg $a |- [ ( Neg P!' C!' ) =Df ( ex ( \ O!' . ( ( One O!' ) /\ ( Pair O!' P!' C!' ) ) ) ) ] $. $}
$( C is the code of P-or-Q $)
ws-dis $a wff ( Dis P!' Q!' C!' ) $.
${ $d P!' T!' $. $d Q!' T!' $. $d C!' T!' $. df-s-dis $a |- [ ( Dis P!' Q!' C!' ) =Df ( ex ( \ T!' . ( ( Two P!' T!' ) /\ ( Pair T!' Q!' C!' ) ) ) ) ] $. $}
$( C is the code of not-P-or-Q, PM.F.imp $)
ws-imp $a wff ( Imp P!' Q!' C!' ) $.
${ $d P!' M!' $. $d Q!' M!' $. $d C!' M!' $. df-s-imp $a |- [ ( Imp P!' Q!' C!' ) =Df ( ex ( \ M!' . ( ( Neg P!' M!' ) /\ ( Dis M!' Q!' C!' ) ) ) ) ] $. $}
$( S has the variables and, with formulas, what is made of them $)
ws-fcl $a wff ( Fcl S!'' ) $.
${ $d S!'' N!' C!' P!' Q!' $. df-s-fcl $a |- [ ( Fcl S!'' ) =Df ( ( all ( \ N!' . ( all ( \ C!' . ( ( ( Nci N!' ) /\ ( Var N!' C!' ) ) -> ( S!'' C!' ) ) ) ) ) ) /\ ( ( all ( \ P!' . ( all ( \ C!' . ( ( ( S!'' P!' ) /\ ( Neg P!' C!' ) ) -> ( S!'' C!' ) ) ) ) ) ) /\ ( all ( \ P!' . ( all ( \ Q!' . ( all ( \ C!' . ( ( ( ( S!'' P!' ) /\ ( S!'' Q!' ) ) /\ ( Dis P!' Q!' C!' ) ) -> ( S!'' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the code of a formula, PM.F $)
ws-fml $a wff ( Fml C!' ) $.
${ $d C!' S!'' $. df-s-fml $a |- [ ( Fml C!' ) =Df ( all ( \ S!'' . ( ( Fcl S!'' ) -> ( S!'' C!' ) ) ) ) ] $. $}
$( C is the value of PM.s2_08 $)
ws-sb08 $a wff ( Sb08 P!' C!' ) $.
${  df-s-sb08 $a |- [ ( Sb08 P!' C!' ) =Df ( Imp P!' P!' C!' ) ] $. $}
$( C is the value of PM.s2_05 $)
ws-sb05 $a wff ( Sb05 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sb05 $a |- [ ( Sb05 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp Q!' R!' A!' ) /\ ( Imp P!' Q!' B!' ) ) /\ ( Imp P!' R!' D!' ) ) /\ ( Imp B!' D!' E!' ) ) /\ ( Imp A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_06 $)
ws-sb06 $a wff ( Sb06 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sb06 $a |- [ ( Sb06 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Imp Q!' R!' B!' ) ) /\ ( Imp P!' R!' D!' ) ) /\ ( Imp B!' D!' E!' ) ) /\ ( Imp A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_04 $)
ws-sb04 $a wff ( Sb04 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sb04 $a |- [ ( Sb04 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp Q!' R!' A!' ) /\ ( Imp P!' A!' B!' ) ) /\ ( Imp P!' R!' D!' ) ) /\ ( Imp Q!' D!' E!' ) ) /\ ( Imp B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_02 $)
ws-sb02 $a wff ( Sb02 P!' Q!' C!' ) $.
${ $d P!' A!' $. $d Q!' A!' $. $d C!' A!' $. df-s-sb02 $a |- [ ( Sb02 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ( Imp P!' Q!' A!' ) /\ ( Imp Q!' A!' C!' ) ) ) ) ] $. $}
$( C is the value of PM.s2_03 $)
ws-sb03 $a wff ( Sb03 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sb03 $a |- [ ( Sb03 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Neg Q!' A!' ) /\ ( Imp P!' A!' B!' ) ) /\ ( Neg P!' D!' ) ) /\ ( Imp Q!' D!' E!' ) ) /\ ( Imp B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_01 $)
ws-sb01 $a wff ( Sb01 P!' C!' ) $.
${ $d P!' A!' B!' $. $d C!' A!' B!' $. df-s-sb01 $a |- [ ( Sb01 P!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Neg P!' A!' ) /\ ( Imp P!' A!' B!' ) ) /\ ( Imp B!' A!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_07 $)
ws-sb07 $a wff ( Sb07 P!' C!' ) $.
${ $d P!' A!' $. $d C!' A!' $. df-s-sb07 $a |- [ ( Sb07 P!' C!' ) =Df ( ex ( \ A!' . ( ( Dis P!' P!' A!' ) /\ ( Imp P!' A!' C!' ) ) ) ) ] $. $}
$( S has the axioms and, with two premises, what mp gives $)
ws-tcl $a wff ( Tcl S!'' ) $.
${ $d S!'' P!' Q!' I!' A!' C!' B!' R!' D!' E!' $. df-s-tcl $a |- [ ( Tcl S!'' ) =Df ( ( all ( \ P!' . ( all ( \ Q!' . ( all ( \ I!' . ( ( ( ( ( Fml P!' ) /\ ( Fml Q!' ) ) /\ ( Imp P!' Q!' I!' ) ) /\ ( ( S!'' P!' ) /\ ( S!'' I!' ) ) ) -> ( S!'' Q!' ) ) ) ) ) ) ) ) /\ ( ( all ( \ P!' . ( all ( \ A!' . ( all ( \ C!' . ( ( ( Fml P!' ) /\ ( ( Dis P!' P!' A!' ) /\ ( Imp A!' P!' C!' ) ) ) -> ( S!'' C!' ) ) ) ) ) ) ) ) /\ ( ( all ( \ P!' . ( all ( \ Q!' . ( all ( \ A!' . ( all ( \ C!' . ( ( ( ( Fml P!' ) /\ ( Fml Q!' ) ) /\ ( ( Dis P!' Q!' A!' ) /\ ( Imp Q!' A!' C!' ) ) ) -> ( S!'' C!' ) ) ) ) ) ) ) ) ) ) /\ ( ( all ( \ P!' . ( all ( \ Q!' . ( all ( \ A!' . ( all ( \ B!' . ( all ( \ C!' . ( ( ( ( Fml P!' ) /\ ( Fml Q!' ) ) /\ ( ( ( Dis P!' Q!' A!' ) /\ ( Dis Q!' P!' B!' ) ) /\ ( Imp A!' B!' C!' ) ) ) -> ( S!'' C!' ) ) ) ) ) ) ) ) ) ) ) ) /\ ( ( all ( \ P!' . ( all ( \ Q!' . ( all ( \ R!' . ( all ( \ A!' . ( all ( \ B!' . ( all ( \ D!' . ( all ( \ E!' . ( all ( \ C!' . ( ( ( ( ( Fml P!' ) /\ ( Fml Q!' ) ) /\ ( Fml R!' ) ) /\ ( ( ( ( ( Dis Q!' R!' A!' ) /\ ( Dis P!' A!' B!' ) ) /\ ( Dis P!' R!' D!' ) ) /\ ( Dis Q!' D!' E!' ) ) /\ ( Imp B!' E!' C!' ) ) ) -> ( S!'' C!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) /\ ( all ( \ P!' . ( all ( \ Q!' . ( all ( \ R!' . ( all ( \ A!' . ( all ( \ B!' . ( all ( \ D!' . ( all ( \ E!' . ( all ( \ C!' . ( ( ( ( ( Fml P!' ) /\ ( Fml Q!' ) ) /\ ( Fml R!' ) ) /\ ( ( ( ( ( Imp Q!' R!' A!' ) /\ ( Dis P!' Q!' B!' ) ) /\ ( Dis P!' R!' D!' ) ) /\ ( Imp B!' D!' E!' ) ) /\ ( Imp A!' E!' C!' ) ) ) -> ( S!'' C!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the code of a theorem, PM.Thm $)
ws-thm $a wff ( Thm C!' ) $.
${ $d C!' S!'' $. df-s-thm $a |- [ ( Thm C!' ) =Df ( all ( \ S!'' . ( ( Tcl S!'' ) -> ( S!'' C!' ) ) ) ) ] $. $}
$( R is what Nat.rec makes of N and W $)
ws-nrec $a wff ( Nrec N!' W!!'' R!!'' ) $.
${ $d N!' M!' K!' I!' J!' X!' P!' C!' D!' $. $d W!!'' M!' K!' I!' J!' X!' P!' C!' D!' $. $d R!!'' M!' K!' I!' J!' X!' P!' C!' D!' $. df-s-nrec $a |- [ ( Nrec N!' W!!'' R!!'' ) =Df ( ( all ( \ M!' . ( all ( \ K!' . ( ( Zero M!' ) -> ( ( R!!'' M!' K!' ) <-> ( Eqn K!' N!' ) ) ) ) ) ) ) /\ ( ( all ( \ M!' . ( all ( \ I!' . ( all ( \ K!' . ( ( ( Nci M!' ) /\ ( Suc M!' I!' ) ) -> ( ( R!!'' I!' K!' ) <-> ( ex ( \ J!' . ( ex ( \ X!' . ( ( ( R!!'' M!' J!' ) /\ ( Pair M!' J!' X!' ) ) /\ ( W!!'' X!' K!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) /\ ( ( all ( \ P!' . ( ( Nci P!' ) -> ( ex ( \ C!' . ( ( ( Nci C!' ) /\ ( R!!'' P!' C!' ) ) /\ ( all ( \ D!' . ( ( R!!'' P!' D!' ) -> ( Eqn D!' C!' ) ) ) ) ) ) ) ) ) ) /\ ( all ( \ P!' . ( all ( \ I!' . ( all ( \ C!' . ( all ( \ J!' . ( ( ( ( Eqn P!' I!' ) /\ ( Eqn C!' J!' ) ) /\ ( R!!'' P!' C!' ) ) -> ( R!!'' I!' J!' ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( R is what PM.F.rec makes of V, G and H $)
ws-frec $a wff ( Frec V!!'' G!!'' H!!'' R!!'' ) $.
${ $d V!!'' N!' C!' K!' P!' A!' X!' Q!' B!' Y!' Z!' D!' I!' J!' $. $d G!!'' N!' C!' K!' P!' A!' X!' Q!' B!' Y!' Z!' D!' I!' J!' $. $d H!!'' N!' C!' K!' P!' A!' X!' Q!' B!' Y!' Z!' D!' I!' J!' $. $d R!!'' N!' C!' K!' P!' A!' X!' Q!' B!' Y!' Z!' D!' I!' J!' $. df-s-frec $a |- [ ( Frec V!!'' G!!'' H!!'' R!!'' ) =Df ( ( all ( \ N!' . ( all ( \ C!' . ( all ( \ K!' . ( ( ( Nci N!' ) /\ ( Var N!' C!' ) ) -> ( ( R!!'' C!' K!' ) <-> ( V!!'' N!' K!' ) ) ) ) ) ) ) ) ) /\ ( ( all ( \ P!' . ( all ( \ C!' . ( all ( \ K!' . ( ( ( Fml P!' ) /\ ( Neg P!' C!' ) ) -> ( ( R!!'' C!' K!' ) <-> ( ex ( \ A!' . ( ex ( \ X!' . ( ( ( R!!'' P!' A!' ) /\ ( Pair P!' A!' X!' ) ) /\ ( G!!'' X!' K!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) /\ ( ( all ( \ P!' . ( all ( \ Q!' . ( all ( \ C!' . ( all ( \ K!' . ( ( ( ( Fml P!' ) /\ ( Fml Q!' ) ) /\ ( Dis P!' Q!' C!' ) ) -> ( ( R!!'' C!' K!' ) <-> ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ X!' . ( ex ( \ Y!' . ( ex ( \ Z!' . ( ( ( ( R!!'' P!' A!' ) /\ ( R!!'' Q!' B!' ) ) /\ ( ( ( Pair P!' Q!' X!' ) /\ ( Pair A!' B!' Y!' ) ) /\ ( Pair X!' Y!' Z!' ) ) ) /\ ( H!!'' Z!' K!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) /\ ( ( all ( \ P!' . ( ( Fml P!' ) -> ( ex ( \ C!' . ( ( ( Nci C!' ) /\ ( R!!'' P!' C!' ) ) /\ ( all ( \ D!' . ( ( R!!'' P!' D!' ) -> ( Eqn D!' C!' ) ) ) ) ) ) ) ) ) ) /\ ( all ( \ P!' . ( all ( \ I!' . ( all ( \ C!' . ( all ( \ J!' . ( ( ( ( Eqn P!' I!' ) /\ ( Eqn C!' J!' ) ) /\ ( R!!'' P!' C!' ) ) -> ( R!!'' I!' J!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( U has the pairs that Nat.rec asks for $)
ws-ncl $a wff ( Ncl N!' W!!'' U!!'' ) $.
${ $d N!' M!' K!' I!' J!' X!' $. $d W!!'' M!' K!' I!' J!' X!' $. $d U!!'' M!' K!' I!' J!' X!' $. df-s-ncl $a |- [ ( Ncl N!' W!!'' U!!'' ) =Df ( ( all ( \ M!' . ( all ( \ K!' . ( ( ( Zero M!' ) /\ ( Eqn K!' N!' ) ) -> ( U!!'' M!' K!' ) ) ) ) ) ) /\ ( all ( \ M!' . ( all ( \ I!' . ( all ( \ J!' . ( all ( \ X!' . ( all ( \ K!' . ( ( ( ( ( U!!'' M!' J!' ) /\ ( Suc M!' I!' ) ) /\ ( Pair M!' J!' X!' ) ) /\ ( W!!'' X!' K!' ) ) -> ( U!!'' I!' K!' ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( the smallest such relation $)
ws-nval $a wff ( Nval N!' W!!'' M!' K!' ) $.
${ $d N!' U!!'' $. $d W!!'' U!!'' $. $d M!' U!!'' $. $d K!' U!!'' $. df-s-nval $a |- [ ( Nval N!' W!!'' M!' K!' ) =Df ( all ( \ U!!'' . ( ( Ncl N!' W!!'' U!!'' ) -> ( U!!'' M!' K!' ) ) ) ) ] $. $}
$( U has the pairs that PM.F.rec asks for $)
ws-gcl $a wff ( Gcl V!!'' G!!'' H!!'' U!!'' ) $.
${ $d V!!'' N!' C!' K!' P!' A!' X!' Q!' B!' Y!' Z!' $. $d G!!'' N!' C!' K!' P!' A!' X!' Q!' B!' Y!' Z!' $. $d H!!'' N!' C!' K!' P!' A!' X!' Q!' B!' Y!' Z!' $. $d U!!'' N!' C!' K!' P!' A!' X!' Q!' B!' Y!' Z!' $. df-s-gcl $a |- [ ( Gcl V!!'' G!!'' H!!'' U!!'' ) =Df ( ( all ( \ N!' . ( all ( \ C!' . ( all ( \ K!' . ( ( ( ( Nci N!' ) /\ ( Var N!' C!' ) ) /\ ( V!!'' N!' K!' ) ) -> ( U!!'' C!' K!' ) ) ) ) ) ) ) ) /\ ( ( all ( \ P!' . ( all ( \ C!' . ( all ( \ A!' . ( all ( \ X!' . ( all ( \ K!' . ( ( ( ( ( Fml P!' ) /\ ( Neg P!' C!' ) ) /\ ( ( U!!'' P!' A!' ) /\ ( Pair P!' A!' X!' ) ) ) /\ ( G!!'' X!' K!' ) ) -> ( U!!'' C!' K!' ) ) ) ) ) ) ) ) ) ) ) ) /\ ( all ( \ P!' . ( all ( \ Q!' . ( all ( \ C!' . ( all ( \ A!' . ( all ( \ B!' . ( all ( \ X!' . ( all ( \ Y!' . ( all ( \ Z!' . ( all ( \ K!' . ( ( ( ( ( ( Fml P!' ) /\ ( Fml Q!' ) ) /\ ( Dis P!' Q!' C!' ) ) /\ ( ( ( U!!'' P!' A!' ) /\ ( U!!'' Q!' B!' ) ) /\ ( ( ( Pair P!' Q!' X!' ) /\ ( Pair A!' B!' Y!' ) ) /\ ( Pair X!' Y!' Z!' ) ) ) ) /\ ( H!!'' Z!' K!' ) ) -> ( U!!'' C!' K!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( the smallest such relation $)
ws-fval $a wff ( Fval V!!'' G!!'' H!!'' C!' K!' ) $.
${ $d V!!'' U!!'' $. $d G!!'' U!!'' $. $d H!!'' U!!'' $. $d C!' U!!'' $. $d K!' U!!'' $. df-s-fval $a |- [ ( Fval V!!'' G!!'' H!!'' C!' K!' ) =Df ( all ( \ U!!'' . ( ( Gcl V!!'' G!!'' H!!'' U!!'' ) -> ( U!!'' C!' K!' ) ) ) ) ] $. $}

$( ==== Third part: more letters, and the signs for the other functions of the file. No line that asserts a proposition. $)
$c Cnj Sc32 Sc312 Sc211 Sc21 Sc232 Sc23 Bic Sc439 Sc326 Sc231 Sc253 Sc212 Sc238 Sc237 Sc432 Sc415 Sc327 Sc322 Sc216 Sc314 Sc31 Sc215 Sc214 Sc213 Sc217 Sc313 Sc311 Sc236 Sc414 Sc337 Sc33 Sc331 Sc413 Sc411 Sc347 Sc345 Sc283 Sc282 Sc28 Sc281 Sc276 Sc275 Sc274 Sc273 Sc2621 Sc262 Sc26 Sc348 Sc532 Sc476 Sc441 Sc343 Sc277 Sc254 Sc53 Sc438 Sc422 Sc335 Sc227 Sc226 Sc225 Sc43 Sc412 Sc221 Sc22 Sc42 Sc421 Sc486 Sc436 Sc484 Sc485 Sc477 Sc344 Sc333 Sc525 Sc431 Sc462 Sc46 Sc451 Sc5501 Sc51 Sc34 Sc251 Sc248 Sc246 Sc44 Sc453 Sc452 Sc45 Sc437 Sc425 Sc424 Sc243 Sc242 Sc24 Sc522 Sc461 Sc48 Sc464 Sc544 Sc535 Sc512 Sc324 Sc536 Sc456 Sc454 Sc41 Sc487 Sc224 Sc218 Sc342 Sc481 Sc542 Sc463 Sc265 Sc286 Sc285 Sc255 Sc252 Sc249 Sc245 Sc445 Sc511 Sc25 Sc247 Sc56 Sc442 Sc321 Sc457 Sc268 Sc267 Sc455 Sc482 Sc513 Sc2521 Sc443 Sc264 Sc263 Sc514 Sc531 Sc562 Sc256 Sc465 Sc521 Sc483 Sc261 Sc241 Sc466 Sc444 Sc55 Sc433 Sc563 Sc269 Sc334 Sc467 Sc341 Sc541 Sc553 Sc54 $.
$v AA!' AB!' AC!' AD!' AE!' AF!' AG!' AH!' AI!' AJ!' AK!' AL!' AM!' AN!' AO!' AP!' AQ!' AR!' AS!' AT!' AU!' AV!' AW!' AX!' AY!' AZ!' BA!' BB!' BC!' BD!' BE!' BF!' BG!' BH!' BI!' BJ!' BK!' BL!' BM!' BN!' BO!' BP!' BQ!' BR!' BS!' BT!' BU!' BV!' BW!' BX!' BY!' BZ!' CA!' CB!' CC!' CD!' CE!' CF!' CG!' CH!' CI!' CJ!' CK!' CL!' CM!' CN!' CO!' CP!' CQ!' CR!' CS!' CT!' CU!' CV!' CW!' CX!' CY!' CZ!' DA!' DB!' DC!' DD!' DE!' DF!' DG!' DH!' DI!' DJ!' DK!' DL!' DM!' DN!' DO!' DP!' DQ!' DR!' DS!' DT!' DU!' DV!' DW!' DX!' DY!' DZ!' EA!' EB!' EC!' ED!' EE!' EF!' EG!' EH!' EI!' EJ!' EK!' EL!' EM!' EN!' EO!' EP!' EQ!' ER!' ES!' ET!' EU!' EV!' EW!' EX!' EY!' EZ!' FA!' FB!' FC!' FD!' FE!' FF!' FG!' FH!' FI!' FJ!' FK!' FL!' FM!' FN!' FO!' FP!' FQ!' FR!' FS!' FT!' FU!' FV!' FW!' FX!' FY!' FZ!' $.
v.AA_q1 $f q1 AA!' $.
v.AB_q1 $f q1 AB!' $.
v.AC_q1 $f q1 AC!' $.
v.AD_q1 $f q1 AD!' $.
v.AE_q1 $f q1 AE!' $.
v.AF_q1 $f q1 AF!' $.
v.AG_q1 $f q1 AG!' $.
v.AH_q1 $f q1 AH!' $.
v.AI_q1 $f q1 AI!' $.
v.AJ_q1 $f q1 AJ!' $.
v.AK_q1 $f q1 AK!' $.
v.AL_q1 $f q1 AL!' $.
v.AM_q1 $f q1 AM!' $.
v.AN_q1 $f q1 AN!' $.
v.AO_q1 $f q1 AO!' $.
v.AP_q1 $f q1 AP!' $.
v.AQ_q1 $f q1 AQ!' $.
v.AR_q1 $f q1 AR!' $.
v.AS_q1 $f q1 AS!' $.
v.AT_q1 $f q1 AT!' $.
v.AU_q1 $f q1 AU!' $.
v.AV_q1 $f q1 AV!' $.
v.AW_q1 $f q1 AW!' $.
v.AX_q1 $f q1 AX!' $.
v.AY_q1 $f q1 AY!' $.
v.AZ_q1 $f q1 AZ!' $.
v.BA_q1 $f q1 BA!' $.
v.BB_q1 $f q1 BB!' $.
v.BC_q1 $f q1 BC!' $.
v.BD_q1 $f q1 BD!' $.
v.BE_q1 $f q1 BE!' $.
v.BF_q1 $f q1 BF!' $.
v.BG_q1 $f q1 BG!' $.
v.BH_q1 $f q1 BH!' $.
v.BI_q1 $f q1 BI!' $.
v.BJ_q1 $f q1 BJ!' $.
v.BK_q1 $f q1 BK!' $.
v.BL_q1 $f q1 BL!' $.
v.BM_q1 $f q1 BM!' $.
v.BN_q1 $f q1 BN!' $.
v.BO_q1 $f q1 BO!' $.
v.BP_q1 $f q1 BP!' $.
v.BQ_q1 $f q1 BQ!' $.
v.BR_q1 $f q1 BR!' $.
v.BS_q1 $f q1 BS!' $.
v.BT_q1 $f q1 BT!' $.
v.BU_q1 $f q1 BU!' $.
v.BV_q1 $f q1 BV!' $.
v.BW_q1 $f q1 BW!' $.
v.BX_q1 $f q1 BX!' $.
v.BY_q1 $f q1 BY!' $.
v.BZ_q1 $f q1 BZ!' $.
v.CA_q1 $f q1 CA!' $.
v.CB_q1 $f q1 CB!' $.
v.CC_q1 $f q1 CC!' $.
v.CD_q1 $f q1 CD!' $.
v.CE_q1 $f q1 CE!' $.
v.CF_q1 $f q1 CF!' $.
v.CG_q1 $f q1 CG!' $.
v.CH_q1 $f q1 CH!' $.
v.CI_q1 $f q1 CI!' $.
v.CJ_q1 $f q1 CJ!' $.
v.CK_q1 $f q1 CK!' $.
v.CL_q1 $f q1 CL!' $.
v.CM_q1 $f q1 CM!' $.
v.CN_q1 $f q1 CN!' $.
v.CO_q1 $f q1 CO!' $.
v.CP_q1 $f q1 CP!' $.
v.CQ_q1 $f q1 CQ!' $.
v.CR_q1 $f q1 CR!' $.
v.CS_q1 $f q1 CS!' $.
v.CT_q1 $f q1 CT!' $.
v.CU_q1 $f q1 CU!' $.
v.CV_q1 $f q1 CV!' $.
v.CW_q1 $f q1 CW!' $.
v.CX_q1 $f q1 CX!' $.
v.CY_q1 $f q1 CY!' $.
v.CZ_q1 $f q1 CZ!' $.
v.DA_q1 $f q1 DA!' $.
v.DB_q1 $f q1 DB!' $.
v.DC_q1 $f q1 DC!' $.
v.DD_q1 $f q1 DD!' $.
v.DE_q1 $f q1 DE!' $.
v.DF_q1 $f q1 DF!' $.
v.DG_q1 $f q1 DG!' $.
v.DH_q1 $f q1 DH!' $.
v.DI_q1 $f q1 DI!' $.
v.DJ_q1 $f q1 DJ!' $.
v.DK_q1 $f q1 DK!' $.
v.DL_q1 $f q1 DL!' $.
v.DM_q1 $f q1 DM!' $.
v.DN_q1 $f q1 DN!' $.
v.DO_q1 $f q1 DO!' $.
v.DP_q1 $f q1 DP!' $.
v.DQ_q1 $f q1 DQ!' $.
v.DR_q1 $f q1 DR!' $.
v.DS_q1 $f q1 DS!' $.
v.DT_q1 $f q1 DT!' $.
v.DU_q1 $f q1 DU!' $.
v.DV_q1 $f q1 DV!' $.
v.DW_q1 $f q1 DW!' $.
v.DX_q1 $f q1 DX!' $.
v.DY_q1 $f q1 DY!' $.
v.DZ_q1 $f q1 DZ!' $.
v.EA_q1 $f q1 EA!' $.
v.EB_q1 $f q1 EB!' $.
v.EC_q1 $f q1 EC!' $.
v.ED_q1 $f q1 ED!' $.
v.EE_q1 $f q1 EE!' $.
v.EF_q1 $f q1 EF!' $.
v.EG_q1 $f q1 EG!' $.
v.EH_q1 $f q1 EH!' $.
v.EI_q1 $f q1 EI!' $.
v.EJ_q1 $f q1 EJ!' $.
v.EK_q1 $f q1 EK!' $.
v.EL_q1 $f q1 EL!' $.
v.EM_q1 $f q1 EM!' $.
v.EN_q1 $f q1 EN!' $.
v.EO_q1 $f q1 EO!' $.
v.EP_q1 $f q1 EP!' $.
v.EQ_q1 $f q1 EQ!' $.
v.ER_q1 $f q1 ER!' $.
v.ES_q1 $f q1 ES!' $.
v.ET_q1 $f q1 ET!' $.
v.EU_q1 $f q1 EU!' $.
v.EV_q1 $f q1 EV!' $.
v.EW_q1 $f q1 EW!' $.
v.EX_q1 $f q1 EX!' $.
v.EY_q1 $f q1 EY!' $.
v.EZ_q1 $f q1 EZ!' $.
v.FA_q1 $f q1 FA!' $.
v.FB_q1 $f q1 FB!' $.
v.FC_q1 $f q1 FC!' $.
v.FD_q1 $f q1 FD!' $.
v.FE_q1 $f q1 FE!' $.
v.FF_q1 $f q1 FF!' $.
v.FG_q1 $f q1 FG!' $.
v.FH_q1 $f q1 FH!' $.
v.FI_q1 $f q1 FI!' $.
v.FJ_q1 $f q1 FJ!' $.
v.FK_q1 $f q1 FK!' $.
v.FL_q1 $f q1 FL!' $.
v.FM_q1 $f q1 FM!' $.
v.FN_q1 $f q1 FN!' $.
v.FO_q1 $f q1 FO!' $.
v.FP_q1 $f q1 FP!' $.
v.FQ_q1 $f q1 FQ!' $.
v.FR_q1 $f q1 FR!' $.
v.FS_q1 $f q1 FS!' $.
v.FT_q1 $f q1 FT!' $.
v.FU_q1 $f q1 FU!' $.
v.FV_q1 $f q1 FV!' $.
v.FW_q1 $f q1 FW!' $.
v.FX_q1 $f q1 FX!' $.
v.FY_q1 $f q1 FY!' $.
v.FZ_q1 $f q1 FZ!' $.
$( C is the value of PM.F.and $)
ws-cnj $a wff ( Cnj P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-cnj $a |- [ ( Cnj P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Neg P!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Dis A!' B!' D!' ) ) /\ ( Neg D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_2 $)
ws-sc32 $a wff ( Sc32 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc32 $a |- [ ( Sc32 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Cnj P!' Q!' A!' ) /\ ( Imp Q!' A!' B!' ) ) /\ ( Imp P!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_12 $)
ws-sc312 $a wff ( Sc312 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc312 $a |- [ ( Sc312 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Neg P!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Dis A!' B!' D!' ) ) /\ ( Cnj P!' Q!' E!' ) ) /\ ( Dis D!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_11 $)
ws-sc211 $a wff ( Sc211 P!' C!' ) $.
${ $d P!' A!' $. $d C!' A!' $. df-s-sc211 $a |- [ ( Sc211 P!' C!' ) =Df ( ex ( \ A!' . ( ( Neg P!' A!' ) /\ ( Dis P!' A!' C!' ) ) ) ) ] $. $}
$( C is the value of PM.s2_1 $)
ws-sc21 $a wff ( Sc21 P!' C!' ) $.
${ $d P!' A!' $. $d C!' A!' $. df-s-sc21 $a |- [ ( Sc21 P!' C!' ) =Df ( ex ( \ A!' . ( ( Neg P!' A!' ) /\ ( Dis A!' P!' C!' ) ) ) ) ] $. $}
$( C is the value of PM.s2_32 $)
ws-sc232 $a wff ( Sc232 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc232 $a |- [ ( Sc232 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Dis P!' Q!' A!' ) /\ ( Dis A!' R!' B!' ) ) /\ ( Dis Q!' R!' D!' ) ) /\ ( Dis P!' D!' E!' ) ) /\ ( Imp B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_3 $)
ws-sc23 $a wff ( Sc23 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc23 $a |- [ ( Sc23 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Dis Q!' R!' A!' ) /\ ( Dis P!' A!' B!' ) ) /\ ( Dis R!' Q!' D!' ) ) /\ ( Dis P!' D!' E!' ) ) /\ ( Imp B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.F.iff $)
ws-bic $a wff ( Bic P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-bic $a |- [ ( Bic P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Imp P!' Q!' A!' ) /\ ( Imp Q!' P!' B!' ) ) /\ ( Cnj A!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_39 $)
ws-sc439 $a wff ( Sc439 P!' Q!' R!' M!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' H!' $. $d Q!' A!' B!' D!' E!' G!' H!' $. $d R!' A!' B!' D!' E!' G!' H!' $. $d M!' A!' B!' D!' E!' G!' H!' $. $d C!' A!' B!' D!' E!' G!' H!' $. df-s-sc439 $a |- [ ( Sc439 P!' Q!' R!' M!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ex ( \ H!' . ( ( ( ( ( ( ( Bic P!' R!' A!' ) /\ ( Bic Q!' M!' B!' ) ) /\ ( Cnj A!' B!' D!' ) ) /\ ( Dis P!' Q!' E!' ) ) /\ ( Dis R!' M!' G!' ) ) /\ ( Bic E!' G!' H!' ) ) /\ ( Imp D!' H!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_26 $)
ws-sc326 $a wff ( Sc326 P!' Q!' C!' ) $.
${ $d P!' A!' $. $d Q!' A!' $. $d C!' A!' $. df-s-sc326 $a |- [ ( Sc326 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ( Cnj P!' Q!' A!' ) /\ ( Imp A!' P!' C!' ) ) ) ) ] $. $}
$( C is the value of PM.s2_31 $)
ws-sc231 $a wff ( Sc231 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc231 $a |- [ ( Sc231 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Dis Q!' R!' A!' ) /\ ( Dis P!' A!' B!' ) ) /\ ( Dis P!' Q!' D!' ) ) /\ ( Dis D!' R!' E!' ) ) /\ ( Imp B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_53 $)
ws-sc253 $a wff ( Sc253 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc253 $a |- [ ( Sc253 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Dis P!' Q!' A!' ) /\ ( Neg P!' B!' ) ) /\ ( Imp B!' Q!' D!' ) ) /\ ( Imp A!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_12 $)
ws-sc212 $a wff ( Sc212 P!' C!' ) $.
${ $d P!' A!' B!' $. $d C!' A!' B!' $. df-s-sc212 $a |- [ ( Sc212 P!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Neg P!' A!' ) /\ ( Neg A!' B!' ) ) /\ ( Imp P!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_38 $)
ws-sc238 $a wff ( Sc238 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc238 $a |- [ ( Sc238 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp Q!' R!' A!' ) /\ ( Dis Q!' P!' B!' ) ) /\ ( Dis R!' P!' D!' ) ) /\ ( Imp B!' D!' E!' ) ) /\ ( Imp A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_37 $)
ws-sc237 $a wff ( Sc237 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc237 $a |- [ ( Sc237 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp Q!' R!' A!' ) /\ ( Dis Q!' P!' B!' ) ) /\ ( Dis P!' R!' D!' ) ) /\ ( Imp B!' D!' E!' ) ) /\ ( Imp A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_32 $)
ws-sc432 $a wff ( Sc432 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc432 $a |- [ ( Sc432 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Cnj P!' Q!' A!' ) /\ ( Cnj A!' R!' B!' ) ) /\ ( Cnj Q!' R!' D!' ) ) /\ ( Cnj P!' D!' E!' ) ) /\ ( Bic B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_15 $)
ws-sc415 $a wff ( Sc415 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' H!' $. $d Q!' A!' B!' D!' E!' G!' H!' $. $d R!' A!' B!' D!' E!' G!' H!' $. $d C!' A!' B!' D!' E!' G!' H!' $. df-s-sc415 $a |- [ ( Sc415 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ex ( \ H!' . ( ( ( ( ( ( ( Cnj P!' Q!' A!' ) /\ ( Neg R!' B!' ) ) /\ ( Imp A!' B!' D!' ) ) /\ ( Cnj Q!' R!' E!' ) ) /\ ( Neg P!' G!' ) ) /\ ( Imp E!' G!' H!' ) ) /\ ( Bic D!' H!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_27 $)
ws-sc327 $a wff ( Sc327 P!' Q!' C!' ) $.
${ $d P!' A!' $. $d Q!' A!' $. $d C!' A!' $. df-s-sc327 $a |- [ ( Sc327 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ( Cnj P!' Q!' A!' ) /\ ( Imp A!' Q!' C!' ) ) ) ) ] $. $}
$( C is the value of PM.s3_22 $)
ws-sc322 $a wff ( Sc322 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc322 $a |- [ ( Sc322 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Cnj P!' Q!' A!' ) /\ ( Cnj Q!' P!' B!' ) ) /\ ( Imp A!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_16 $)
ws-sc216 $a wff ( Sc216 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc216 $a |- [ ( Sc216 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Neg P!' D!' ) ) /\ ( Imp B!' D!' E!' ) ) /\ ( Imp A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_14 $)
ws-sc314 $a wff ( Sc314 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc314 $a |- [ ( Sc314 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Neg P!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Dis A!' B!' D!' ) ) /\ ( Cnj P!' Q!' E!' ) ) /\ ( Neg E!' G!' ) ) /\ ( Imp D!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_1 $)
ws-sc31 $a wff ( Sc31 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc31 $a |- [ ( Sc31 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Cnj P!' Q!' A!' ) /\ ( Neg P!' B!' ) ) /\ ( Neg Q!' D!' ) ) /\ ( Dis B!' D!' E!' ) ) /\ ( Neg E!' G!' ) ) /\ ( Imp A!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_15 $)
ws-sc215 $a wff ( Sc215 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc215 $a |- [ ( Sc215 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Neg P!' A!' ) /\ ( Imp A!' Q!' B!' ) ) /\ ( Neg Q!' D!' ) ) /\ ( Imp D!' P!' E!' ) ) /\ ( Imp B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_14 $)
ws-sc214 $a wff ( Sc214 P!' C!' ) $.
${ $d P!' A!' B!' $. $d C!' A!' B!' $. df-s-sc214 $a |- [ ( Sc214 P!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Neg P!' A!' ) /\ ( Neg A!' B!' ) ) /\ ( Imp B!' P!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_13 $)
ws-sc213 $a wff ( Sc213 P!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc213 $a |- [ ( Sc213 P!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Neg P!' A!' ) /\ ( Neg A!' B!' ) ) /\ ( Neg B!' D!' ) ) /\ ( Dis P!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_17 $)
ws-sc217 $a wff ( Sc217 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc217 $a |- [ ( Sc217 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Neg Q!' A!' ) /\ ( Neg P!' B!' ) ) /\ ( Imp A!' B!' D!' ) ) /\ ( Imp P!' Q!' E!' ) ) /\ ( Imp D!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_13 $)
ws-sc313 $a wff ( Sc313 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc313 $a |- [ ( Sc313 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Cnj P!' Q!' A!' ) /\ ( Neg A!' B!' ) ) /\ ( Neg P!' D!' ) ) /\ ( Neg Q!' E!' ) ) /\ ( Dis D!' E!' G!' ) ) /\ ( Imp B!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_11 $)
ws-sc311 $a wff ( Sc311 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc311 $a |- [ ( Sc311 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Neg P!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Dis A!' B!' D!' ) ) /\ ( Neg D!' E!' ) ) /\ ( Cnj P!' Q!' G!' ) ) /\ ( Imp E!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_36 $)
ws-sc236 $a wff ( Sc236 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc236 $a |- [ ( Sc236 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp Q!' R!' A!' ) /\ ( Dis P!' Q!' B!' ) ) /\ ( Dis R!' P!' D!' ) ) /\ ( Imp B!' D!' E!' ) ) /\ ( Imp A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_14 $)
ws-sc414 $a wff ( Sc414 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' H!' $. $d Q!' A!' B!' D!' E!' G!' H!' $. $d R!' A!' B!' D!' E!' G!' H!' $. $d C!' A!' B!' D!' E!' G!' H!' $. df-s-sc414 $a |- [ ( Sc414 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ex ( \ H!' . ( ( ( ( ( ( ( Cnj P!' Q!' A!' ) /\ ( Imp A!' R!' B!' ) ) /\ ( Neg R!' D!' ) ) /\ ( Cnj P!' D!' E!' ) ) /\ ( Neg Q!' G!' ) ) /\ ( Imp E!' G!' H!' ) ) /\ ( Bic B!' H!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_37 $)
ws-sc337 $a wff ( Sc337 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' H!' $. $d Q!' A!' B!' D!' E!' G!' H!' $. $d R!' A!' B!' D!' E!' G!' H!' $. $d C!' A!' B!' D!' E!' G!' H!' $. df-s-sc337 $a |- [ ( Sc337 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ex ( \ H!' . ( ( ( ( ( ( ( Cnj P!' Q!' A!' ) /\ ( Imp A!' R!' B!' ) ) /\ ( Neg R!' D!' ) ) /\ ( Cnj P!' D!' E!' ) ) /\ ( Neg Q!' G!' ) ) /\ ( Imp E!' G!' H!' ) ) /\ ( Imp B!' H!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_3 $)
ws-sc33 $a wff ( Sc33 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc33 $a |- [ ( Sc33 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Cnj P!' Q!' A!' ) /\ ( Imp A!' R!' B!' ) ) /\ ( Imp Q!' R!' D!' ) ) /\ ( Imp P!' D!' E!' ) ) /\ ( Imp B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_31 $)
ws-sc331 $a wff ( Sc331 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc331 $a |- [ ( Sc331 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp Q!' R!' A!' ) /\ ( Imp P!' A!' B!' ) ) /\ ( Cnj P!' Q!' D!' ) ) /\ ( Imp D!' R!' E!' ) ) /\ ( Imp B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_13 $)
ws-sc413 $a wff ( Sc413 P!' C!' ) $.
${ $d P!' A!' B!' $. $d C!' A!' B!' $. df-s-sc413 $a |- [ ( Sc413 P!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Neg P!' A!' ) /\ ( Neg A!' B!' ) ) /\ ( Bic P!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_11 $)
ws-sc411 $a wff ( Sc411 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc411 $a |- [ ( Sc411 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Bic P!' Q!' A!' ) /\ ( Neg P!' B!' ) ) /\ ( Neg Q!' D!' ) ) /\ ( Bic B!' D!' E!' ) ) /\ ( Bic A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_47 $)
ws-sc347 $a wff ( Sc347 P!' Q!' R!' M!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' H!' $. $d Q!' A!' B!' D!' E!' G!' H!' $. $d R!' A!' B!' D!' E!' G!' H!' $. $d M!' A!' B!' D!' E!' G!' H!' $. $d C!' A!' B!' D!' E!' G!' H!' $. df-s-sc347 $a |- [ ( Sc347 P!' Q!' R!' M!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ex ( \ H!' . ( ( ( ( ( ( ( Imp P!' R!' A!' ) /\ ( Imp Q!' M!' B!' ) ) /\ ( Cnj A!' B!' D!' ) ) /\ ( Cnj P!' Q!' E!' ) ) /\ ( Cnj R!' M!' G!' ) ) /\ ( Imp E!' G!' H!' ) ) /\ ( Imp D!' H!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_45 $)
ws-sc345 $a wff ( Sc345 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc345 $a |- [ ( Sc345 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Cnj P!' R!' B!' ) ) /\ ( Cnj Q!' R!' D!' ) ) /\ ( Imp B!' D!' E!' ) ) /\ ( Imp A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_83 $)
ws-sc283 $a wff ( Sc283 P!' Q!' R!' M!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' H!' I!' $. $d Q!' A!' B!' D!' E!' G!' H!' I!' $. $d R!' A!' B!' D!' E!' G!' H!' I!' $. $d M!' A!' B!' D!' E!' G!' H!' I!' $. $d C!' A!' B!' D!' E!' G!' H!' I!' $. df-s-sc283 $a |- [ ( Sc283 P!' Q!' R!' M!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ex ( \ H!' . ( ex ( \ I!' . ( ( ( ( ( ( ( ( Imp Q!' R!' A!' ) /\ ( Imp P!' A!' B!' ) ) /\ ( Imp R!' M!' D!' ) ) /\ ( Imp P!' D!' E!' ) ) /\ ( Imp Q!' M!' G!' ) ) /\ ( Imp P!' G!' H!' ) ) /\ ( Imp E!' H!' I!' ) ) /\ ( Imp B!' I!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_82 $)
ws-sc282 $a wff ( Sc282 P!' Q!' R!' M!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' H!' I!' $. $d Q!' A!' B!' D!' E!' G!' H!' I!' $. $d R!' A!' B!' D!' E!' G!' H!' I!' $. $d M!' A!' B!' D!' E!' G!' H!' I!' $. $d C!' A!' B!' D!' E!' G!' H!' I!' $. df-s-sc282 $a |- [ ( Sc282 P!' Q!' R!' M!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ex ( \ H!' . ( ex ( \ I!' . ( ( ( ( ( ( ( ( Dis P!' Q!' A!' ) /\ ( Dis A!' R!' B!' ) ) /\ ( Neg R!' D!' ) ) /\ ( Dis P!' D!' E!' ) ) /\ ( Dis E!' M!' G!' ) ) /\ ( Dis A!' M!' H!' ) ) /\ ( Imp G!' H!' I!' ) ) /\ ( Imp B!' I!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_8 $)
ws-sc28 $a wff ( Sc28 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc28 $a |- [ ( Sc28 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Dis P!' Q!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Dis B!' R!' D!' ) ) /\ ( Dis P!' R!' E!' ) ) /\ ( Imp D!' E!' G!' ) ) /\ ( Imp A!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_81 $)
ws-sc281 $a wff ( Sc281 P!' Q!' R!' M!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' H!' I!' $. $d Q!' A!' B!' D!' E!' G!' H!' I!' $. $d R!' A!' B!' D!' E!' G!' H!' I!' $. $d M!' A!' B!' D!' E!' G!' H!' I!' $. $d C!' A!' B!' D!' E!' G!' H!' I!' $. df-s-sc281 $a |- [ ( Sc281 P!' Q!' R!' M!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ex ( \ H!' . ( ex ( \ I!' . ( ( ( ( ( ( ( ( Imp R!' M!' A!' ) /\ ( Imp Q!' A!' B!' ) ) /\ ( Dis P!' Q!' D!' ) ) /\ ( Dis P!' R!' E!' ) ) /\ ( Dis P!' M!' G!' ) ) /\ ( Imp E!' G!' H!' ) ) /\ ( Imp D!' H!' I!' ) ) /\ ( Imp B!' I!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_76 $)
ws-sc276 $a wff ( Sc276 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc276 $a |- [ ( Sc276 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Imp Q!' R!' A!' ) /\ ( Dis P!' A!' B!' ) ) /\ ( Dis P!' Q!' D!' ) ) /\ ( Dis P!' R!' E!' ) ) /\ ( Imp D!' E!' G!' ) ) /\ ( Imp B!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_75 $)
ws-sc275 $a wff ( Sc275 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc275 $a |- [ ( Sc275 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Dis P!' Q!' A!' ) /\ ( Imp Q!' R!' B!' ) ) /\ ( Dis P!' B!' D!' ) ) /\ ( Dis P!' R!' E!' ) ) /\ ( Imp D!' E!' G!' ) ) /\ ( Imp A!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_74 $)
ws-sc274 $a wff ( Sc274 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc274 $a |- [ ( Sc274 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Imp Q!' P!' A!' ) /\ ( Dis P!' Q!' B!' ) ) /\ ( Dis B!' R!' D!' ) ) /\ ( Dis P!' R!' E!' ) ) /\ ( Imp D!' E!' G!' ) ) /\ ( Imp A!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_73 $)
ws-sc273 $a wff ( Sc273 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc273 $a |- [ ( Sc273 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Dis P!' Q!' B!' ) ) /\ ( Dis B!' R!' D!' ) ) /\ ( Dis Q!' R!' E!' ) ) /\ ( Imp D!' E!' G!' ) ) /\ ( Imp A!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_621 $)
ws-sc2621 $a wff ( Sc2621 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc2621 $a |- [ ( Sc2621 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Imp P!' Q!' A!' ) /\ ( Dis P!' Q!' B!' ) ) /\ ( Imp B!' Q!' D!' ) ) /\ ( Imp A!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_62 $)
ws-sc262 $a wff ( Sc262 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc262 $a |- [ ( Sc262 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Dis P!' Q!' A!' ) /\ ( Imp P!' Q!' B!' ) ) /\ ( Imp B!' Q!' D!' ) ) /\ ( Imp A!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_6 $)
ws-sc26 $a wff ( Sc26 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc26 $a |- [ ( Sc26 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Neg P!' A!' ) /\ ( Imp A!' Q!' B!' ) ) /\ ( Imp P!' Q!' D!' ) ) /\ ( Imp D!' Q!' E!' ) ) /\ ( Imp B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_48 $)
ws-sc348 $a wff ( Sc348 P!' Q!' R!' M!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' H!' $. $d Q!' A!' B!' D!' E!' G!' H!' $. $d R!' A!' B!' D!' E!' G!' H!' $. $d M!' A!' B!' D!' E!' G!' H!' $. $d C!' A!' B!' D!' E!' G!' H!' $. df-s-sc348 $a |- [ ( Sc348 P!' Q!' R!' M!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ex ( \ H!' . ( ( ( ( ( ( ( Imp P!' R!' A!' ) /\ ( Imp Q!' M!' B!' ) ) /\ ( Cnj A!' B!' D!' ) ) /\ ( Dis P!' Q!' E!' ) ) /\ ( Dis R!' M!' G!' ) ) /\ ( Imp E!' G!' H!' ) ) /\ ( Imp D!' H!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_32 $)
ws-sc532 $a wff ( Sc532 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc532 $a |- [ ( Sc532 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Bic Q!' R!' A!' ) /\ ( Imp P!' A!' B!' ) ) /\ ( Cnj P!' Q!' D!' ) ) /\ ( Cnj P!' R!' E!' ) ) /\ ( Bic D!' E!' G!' ) ) /\ ( Bic B!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_76 $)
ws-sc476 $a wff ( Sc476 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc476 $a |- [ ( Sc476 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Imp P!' R!' B!' ) ) /\ ( Cnj A!' B!' D!' ) ) /\ ( Cnj Q!' R!' E!' ) ) /\ ( Imp P!' E!' G!' ) ) /\ ( Bic D!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_41 $)
ws-sc441 $a wff ( Sc441 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc441 $a |- [ ( Sc441 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Cnj Q!' R!' A!' ) /\ ( Dis P!' A!' B!' ) ) /\ ( Dis P!' Q!' D!' ) ) /\ ( Dis P!' R!' E!' ) ) /\ ( Cnj D!' E!' G!' ) ) /\ ( Bic B!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_43 $)
ws-sc343 $a wff ( Sc343 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc343 $a |- [ ( Sc343 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Imp P!' R!' B!' ) ) /\ ( Cnj A!' B!' D!' ) ) /\ ( Cnj Q!' R!' E!' ) ) /\ ( Imp P!' E!' G!' ) ) /\ ( Imp D!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_77 $)
ws-sc277 $a wff ( Sc277 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc277 $a |- [ ( Sc277 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Imp Q!' R!' A!' ) /\ ( Imp P!' A!' B!' ) ) /\ ( Imp P!' Q!' D!' ) ) /\ ( Imp P!' R!' E!' ) ) /\ ( Imp D!' E!' G!' ) ) /\ ( Imp B!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_54 $)
ws-sc254 $a wff ( Sc254 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc254 $a |- [ ( Sc254 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Neg P!' A!' ) /\ ( Imp A!' Q!' B!' ) ) /\ ( Dis P!' Q!' D!' ) ) /\ ( Imp B!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_3 $)
ws-sc53 $a wff ( Sc53 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc53 $a |- [ ( Sc53 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Cnj P!' Q!' A!' ) /\ ( Imp A!' R!' B!' ) ) /\ ( Cnj P!' R!' D!' ) ) /\ ( Imp A!' D!' E!' ) ) /\ ( Bic B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_38 $)
ws-sc438 $a wff ( Sc438 P!' Q!' R!' M!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' H!' $. $d Q!' A!' B!' D!' E!' G!' H!' $. $d R!' A!' B!' D!' E!' G!' H!' $. $d M!' A!' B!' D!' E!' G!' H!' $. $d C!' A!' B!' D!' E!' G!' H!' $. df-s-sc438 $a |- [ ( Sc438 P!' Q!' R!' M!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ex ( \ H!' . ( ( ( ( ( ( ( Bic P!' R!' A!' ) /\ ( Bic Q!' M!' B!' ) ) /\ ( Cnj A!' B!' D!' ) ) /\ ( Cnj P!' Q!' E!' ) ) /\ ( Cnj R!' M!' G!' ) ) /\ ( Bic E!' G!' H!' ) ) /\ ( Imp D!' H!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_22 $)
ws-sc422 $a wff ( Sc422 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc422 $a |- [ ( Sc422 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Bic P!' Q!' A!' ) /\ ( Bic Q!' R!' B!' ) ) /\ ( Cnj A!' B!' D!' ) ) /\ ( Bic P!' R!' E!' ) ) /\ ( Imp D!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_35 $)
ws-sc335 $a wff ( Sc335 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc335 $a |- [ ( Sc335 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Imp P!' Q!' A!' ) /\ ( Cnj P!' A!' B!' ) ) /\ ( Imp B!' Q!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_27 $)
ws-sc227 $a wff ( Sc227 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc227 $a |- [ ( Sc227 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Imp P!' Q!' A!' ) /\ ( Imp A!' Q!' B!' ) ) /\ ( Imp P!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_26 $)
ws-sc226 $a wff ( Sc226 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc226 $a |- [ ( Sc226 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Neg P!' A!' ) /\ ( Imp P!' Q!' B!' ) ) /\ ( Imp B!' Q!' D!' ) ) /\ ( Dis A!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_25 $)
ws-sc225 $a wff ( Sc225 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc225 $a |- [ ( Sc225 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Dis P!' Q!' A!' ) /\ ( Imp A!' Q!' B!' ) ) /\ ( Dis P!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_3 $)
ws-sc43 $a wff ( Sc43 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc43 $a |- [ ( Sc43 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Cnj P!' Q!' A!' ) /\ ( Cnj Q!' P!' B!' ) ) /\ ( Bic A!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_12 $)
ws-sc412 $a wff ( Sc412 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc412 $a |- [ ( Sc412 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Neg Q!' A!' ) /\ ( Bic P!' A!' B!' ) ) /\ ( Neg P!' D!' ) ) /\ ( Bic Q!' D!' E!' ) ) /\ ( Bic B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_21 $)
ws-sc221 $a wff ( Sc221 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc221 $a |- [ ( Sc221 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Neg P!' A!' ) /\ ( Imp P!' Q!' B!' ) ) /\ ( Imp A!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_2 $)
ws-sc22 $a wff ( Sc22 P!' Q!' C!' ) $.
${ $d P!' A!' $. $d Q!' A!' $. $d C!' A!' $. df-s-sc22 $a |- [ ( Sc22 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ( Dis P!' Q!' A!' ) /\ ( Imp P!' A!' C!' ) ) ) ) ] $. $}
$( C is the value of PM.s4_2 $)
ws-sc42 $a wff ( Sc42 P!' C!' ) $.
${  df-s-sc42 $a |- [ ( Sc42 P!' C!' ) =Df ( Bic P!' P!' C!' ) ] $. $}
$( C is the value of PM.s4_21 $)
ws-sc421 $a wff ( Sc421 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc421 $a |- [ ( Sc421 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Bic P!' Q!' A!' ) /\ ( Bic Q!' P!' B!' ) ) /\ ( Bic A!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_86 $)
ws-sc486 $a wff ( Sc486 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc486 $a |- [ ( Sc486 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Bic P!' Q!' A!' ) /\ ( Bic P!' R!' B!' ) ) /\ ( Bic Q!' R!' D!' ) ) /\ ( Bic B!' D!' E!' ) ) /\ ( Imp A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_36 $)
ws-sc436 $a wff ( Sc436 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc436 $a |- [ ( Sc436 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Bic P!' Q!' A!' ) /\ ( Cnj P!' R!' B!' ) ) /\ ( Cnj Q!' R!' D!' ) ) /\ ( Bic B!' D!' E!' ) ) /\ ( Imp A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_84 $)
ws-sc484 $a wff ( Sc484 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc484 $a |- [ ( Sc484 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Bic P!' Q!' A!' ) /\ ( Imp P!' R!' B!' ) ) /\ ( Imp Q!' R!' D!' ) ) /\ ( Bic B!' D!' E!' ) ) /\ ( Imp A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_85 $)
ws-sc485 $a wff ( Sc485 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc485 $a |- [ ( Sc485 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Bic P!' Q!' A!' ) /\ ( Imp R!' P!' B!' ) ) /\ ( Imp R!' Q!' D!' ) ) /\ ( Bic B!' D!' E!' ) ) /\ ( Imp A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_77 $)
ws-sc477 $a wff ( Sc477 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc477 $a |- [ ( Sc477 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Imp Q!' P!' A!' ) /\ ( Imp R!' P!' B!' ) ) /\ ( Cnj A!' B!' D!' ) ) /\ ( Dis Q!' R!' E!' ) ) /\ ( Imp E!' P!' G!' ) ) /\ ( Bic D!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_44 $)
ws-sc344 $a wff ( Sc344 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc344 $a |- [ ( Sc344 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Imp Q!' P!' A!' ) /\ ( Imp R!' P!' B!' ) ) /\ ( Cnj A!' B!' D!' ) ) /\ ( Dis Q!' R!' E!' ) ) /\ ( Imp E!' P!' G!' ) ) /\ ( Imp D!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_33 $)
ws-sc333 $a wff ( Sc333 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc333 $a |- [ ( Sc333 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Imp Q!' R!' B!' ) ) /\ ( Cnj A!' B!' D!' ) ) /\ ( Imp P!' R!' E!' ) ) /\ ( Imp D!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_25 $)
ws-sc525 $a wff ( Sc525 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc525 $a |- [ ( Sc525 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Dis P!' Q!' A!' ) /\ ( Imp P!' Q!' B!' ) ) /\ ( Imp B!' Q!' D!' ) ) /\ ( Bic A!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_31 $)
ws-sc431 $a wff ( Sc431 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc431 $a |- [ ( Sc431 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Dis P!' Q!' A!' ) /\ ( Dis Q!' P!' B!' ) ) /\ ( Bic A!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_62 $)
ws-sc462 $a wff ( Sc462 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc462 $a |- [ ( Sc462 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Neg Q!' A!' ) /\ ( Imp P!' A!' B!' ) ) /\ ( Neg P!' D!' ) ) /\ ( Dis D!' A!' E!' ) ) /\ ( Bic B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_6 $)
ws-sc46 $a wff ( Sc46 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc46 $a |- [ ( Sc46 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Imp P!' Q!' A!' ) /\ ( Neg P!' B!' ) ) /\ ( Dis B!' Q!' D!' ) ) /\ ( Bic A!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_51 $)
ws-sc451 $a wff ( Sc451 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc451 $a |- [ ( Sc451 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Cnj P!' Q!' A!' ) /\ ( Neg A!' B!' ) ) /\ ( Neg P!' D!' ) ) /\ ( Neg Q!' E!' ) ) /\ ( Dis D!' E!' G!' ) ) /\ ( Bic B!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_501 $)
ws-sc5501 $a wff ( Sc5501 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc5501 $a |- [ ( Sc5501 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Bic P!' Q!' A!' ) /\ ( Bic Q!' A!' B!' ) ) /\ ( Imp P!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_1 $)
ws-sc51 $a wff ( Sc51 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc51 $a |- [ ( Sc51 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Cnj P!' Q!' A!' ) /\ ( Bic P!' Q!' B!' ) ) /\ ( Imp A!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_4 $)
ws-sc34 $a wff ( Sc34 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc34 $a |- [ ( Sc34 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Cnj P!' Q!' A!' ) /\ ( Imp P!' Q!' B!' ) ) /\ ( Imp A!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_51 $)
ws-sc251 $a wff ( Sc251 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc251 $a |- [ ( Sc251 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Neg A!' B!' ) ) /\ ( Neg Q!' D!' ) ) /\ ( Imp P!' D!' E!' ) ) /\ ( Imp B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_48 $)
ws-sc248 $a wff ( Sc248 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc248 $a |- [ ( Sc248 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Dis P!' Q!' A!' ) /\ ( Neg A!' B!' ) ) /\ ( Neg Q!' D!' ) ) /\ ( Dis P!' D!' E!' ) ) /\ ( Imp B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_46 $)
ws-sc246 $a wff ( Sc246 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc246 $a |- [ ( Sc246 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Dis P!' Q!' A!' ) /\ ( Neg A!' B!' ) ) /\ ( Neg Q!' D!' ) ) /\ ( Imp B!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_4 $)
ws-sc44 $a wff ( Sc44 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc44 $a |- [ ( Sc44 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Dis Q!' R!' A!' ) /\ ( Cnj P!' A!' B!' ) ) /\ ( Cnj P!' Q!' D!' ) ) /\ ( Cnj P!' R!' E!' ) ) /\ ( Dis D!' E!' G!' ) ) /\ ( Bic B!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_53 $)
ws-sc453 $a wff ( Sc453 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc453 $a |- [ ( Sc453 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Neg Q!' A!' ) /\ ( Cnj P!' A!' B!' ) ) /\ ( Neg B!' D!' ) ) /\ ( Neg P!' E!' ) ) /\ ( Dis E!' Q!' G!' ) ) /\ ( Bic D!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_52 $)
ws-sc452 $a wff ( Sc452 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc452 $a |- [ ( Sc452 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Neg Q!' A!' ) /\ ( Cnj P!' A!' B!' ) ) /\ ( Neg P!' D!' ) ) /\ ( Dis D!' Q!' E!' ) ) /\ ( Neg E!' G!' ) ) /\ ( Bic B!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_5 $)
ws-sc45 $a wff ( Sc45 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc45 $a |- [ ( Sc45 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Cnj P!' Q!' A!' ) /\ ( Neg P!' B!' ) ) /\ ( Neg Q!' D!' ) ) /\ ( Dis B!' D!' E!' ) ) /\ ( Neg E!' G!' ) ) /\ ( Bic A!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_37 $)
ws-sc437 $a wff ( Sc437 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc437 $a |- [ ( Sc437 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Bic P!' Q!' A!' ) /\ ( Dis P!' R!' B!' ) ) /\ ( Dis Q!' R!' D!' ) ) /\ ( Bic B!' D!' E!' ) ) /\ ( Imp A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_25 $)
ws-sc425 $a wff ( Sc425 P!' C!' ) $.
${ $d P!' A!' $. $d C!' A!' $. df-s-sc425 $a |- [ ( Sc425 P!' C!' ) =Df ( ex ( \ A!' . ( ( Dis P!' P!' A!' ) /\ ( Bic P!' A!' C!' ) ) ) ) ] $. $}
$( C is the value of PM.s4_24 $)
ws-sc424 $a wff ( Sc424 P!' C!' ) $.
${ $d P!' A!' $. $d C!' A!' $. df-s-sc424 $a |- [ ( Sc424 P!' C!' ) =Df ( ex ( \ A!' . ( ( Cnj P!' P!' A!' ) /\ ( Bic P!' A!' C!' ) ) ) ) ] $. $}
$( C is the value of PM.s2_43 $)
ws-sc243 $a wff ( Sc243 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc243 $a |- [ ( Sc243 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Imp P!' Q!' A!' ) /\ ( Imp P!' A!' B!' ) ) /\ ( Imp B!' A!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_42 $)
ws-sc242 $a wff ( Sc242 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc242 $a |- [ ( Sc242 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Neg P!' A!' ) /\ ( Imp P!' Q!' B!' ) ) /\ ( Dis A!' B!' D!' ) ) /\ ( Imp D!' B!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_4 $)
ws-sc24 $a wff ( Sc24 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc24 $a |- [ ( Sc24 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Dis P!' Q!' A!' ) /\ ( Dis P!' A!' B!' ) ) /\ ( Imp B!' A!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_22 $)
ws-sc522 $a wff ( Sc522 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' H!' I!' $. $d Q!' A!' B!' D!' E!' G!' H!' I!' $. $d C!' A!' B!' D!' E!' G!' H!' I!' $. df-s-sc522 $a |- [ ( Sc522 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ex ( \ H!' . ( ex ( \ I!' . ( ( ( ( ( ( ( ( Bic P!' Q!' A!' ) /\ ( Neg A!' B!' ) ) /\ ( Neg Q!' D!' ) ) /\ ( Cnj P!' D!' E!' ) ) /\ ( Neg P!' G!' ) ) /\ ( Cnj Q!' G!' H!' ) ) /\ ( Dis E!' H!' I!' ) ) /\ ( Bic B!' I!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_61 $)
ws-sc461 $a wff ( Sc461 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc461 $a |- [ ( Sc461 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Neg A!' B!' ) ) /\ ( Neg Q!' D!' ) ) /\ ( Cnj P!' D!' E!' ) ) /\ ( Bic B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_8 $)
ws-sc48 $a wff ( Sc48 P!' C!' ) $.
${ $d P!' A!' B!' $. $d C!' A!' B!' $. df-s-sc48 $a |- [ ( Sc48 P!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Neg P!' A!' ) /\ ( Imp P!' A!' B!' ) ) /\ ( Bic B!' A!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_64 $)
ws-sc464 $a wff ( Sc464 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc464 $a |- [ ( Sc464 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Neg P!' A!' ) /\ ( Imp A!' Q!' B!' ) ) /\ ( Dis P!' Q!' D!' ) ) /\ ( Bic B!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_44 $)
ws-sc544 $a wff ( Sc544 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc544 $a |- [ ( Sc544 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Imp P!' R!' B!' ) ) /\ ( Cnj Q!' R!' D!' ) ) /\ ( Imp P!' D!' E!' ) ) /\ ( Bic B!' E!' G!' ) ) /\ ( Imp A!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_35 $)
ws-sc535 $a wff ( Sc535 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc535 $a |- [ ( Sc535 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Imp P!' R!' B!' ) ) /\ ( Cnj A!' B!' D!' ) ) /\ ( Bic Q!' R!' E!' ) ) /\ ( Imp P!' E!' G!' ) ) /\ ( Imp D!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_12 $)
ws-sc512 $a wff ( Sc512 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc512 $a |- [ ( Sc512 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Imp P!' Q!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Imp P!' B!' D!' ) ) /\ ( Dis A!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_24 $)
ws-sc324 $a wff ( Sc324 P!' C!' ) $.
${ $d P!' A!' B!' $. $d C!' A!' B!' $. df-s-sc324 $a |- [ ( Sc324 P!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Neg P!' A!' ) /\ ( Cnj P!' A!' B!' ) ) /\ ( Neg B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_36 $)
ws-sc536 $a wff ( Sc536 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc536 $a |- [ ( Sc536 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Bic P!' Q!' A!' ) /\ ( Cnj P!' A!' B!' ) ) /\ ( Cnj Q!' A!' D!' ) ) /\ ( Bic B!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_56 $)
ws-sc456 $a wff ( Sc456 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc456 $a |- [ ( Sc456 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Neg P!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Cnj A!' B!' D!' ) ) /\ ( Dis P!' Q!' E!' ) ) /\ ( Neg E!' G!' ) ) /\ ( Bic D!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_54 $)
ws-sc454 $a wff ( Sc454 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc454 $a |- [ ( Sc454 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Neg P!' A!' ) /\ ( Cnj A!' Q!' B!' ) ) /\ ( Neg Q!' D!' ) ) /\ ( Dis P!' D!' E!' ) ) /\ ( Neg E!' G!' ) ) /\ ( Bic B!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_1 $)
ws-sc41 $a wff ( Sc41 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc41 $a |- [ ( Sc41 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Neg P!' D!' ) ) /\ ( Imp B!' D!' E!' ) ) /\ ( Bic A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_87 $)
ws-sc487 $a wff ( Sc487 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' H!' I!' J!' K!' L!' M!' N!' $. $d Q!' A!' B!' D!' E!' G!' H!' I!' J!' K!' L!' M!' N!' $. $d R!' A!' B!' D!' E!' G!' H!' I!' J!' K!' L!' M!' N!' $. $d C!' A!' B!' D!' E!' G!' H!' I!' J!' K!' L!' M!' N!' $. df-s-sc487 $a |- [ ( Sc487 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ex ( \ H!' . ( ex ( \ I!' . ( ex ( \ J!' . ( ex ( \ K!' . ( ex ( \ L!' . ( ex ( \ M!' . ( ex ( \ N!' . ( ( ( ( ( ( ( ( ( ( ( ( ( Cnj P!' Q!' A!' ) /\ ( Imp A!' R!' B!' ) ) /\ ( Imp Q!' R!' D!' ) ) /\ ( Imp P!' D!' E!' ) ) /\ ( Bic B!' E!' G!' ) ) /\ ( Imp P!' R!' H!' ) ) /\ ( Imp Q!' H!' I!' ) ) /\ ( Bic E!' I!' J!' ) ) /\ ( Cnj G!' J!' K!' ) ) /\ ( Cnj Q!' P!' L!' ) ) /\ ( Imp L!' R!' M!' ) ) /\ ( Bic I!' M!' N!' ) ) /\ ( Cnj K!' N!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_24 $)
ws-sc224 $a wff ( Sc224 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc224 $a |- [ ( Sc224 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Neg P!' A!' ) /\ ( Imp A!' Q!' B!' ) ) /\ ( Imp P!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_18 $)
ws-sc218 $a wff ( Sc218 P!' C!' ) $.
${ $d P!' A!' B!' $. $d C!' A!' B!' $. df-s-sc218 $a |- [ ( Sc218 P!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Neg P!' A!' ) /\ ( Imp A!' P!' B!' ) ) /\ ( Imp B!' P!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_42 $)
ws-sc342 $a wff ( Sc342 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d R!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc342 $a |- [ ( Sc342 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Imp Q!' R!' A!' ) /\ ( Cnj P!' Q!' B!' ) ) /\ ( Imp B!' R!' D!' ) ) /\ ( Imp A!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_81 $)
ws-sc481 $a wff ( Sc481 P!' C!' ) $.
${ $d P!' A!' B!' $. $d C!' A!' B!' $. df-s-sc481 $a |- [ ( Sc481 P!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Neg P!' A!' ) /\ ( Imp A!' P!' B!' ) ) /\ ( Bic B!' P!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_42 $)
ws-sc542 $a wff ( Sc542 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc542 $a |- [ ( Sc542 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Imp Q!' R!' A!' ) /\ ( Imp P!' A!' B!' ) ) /\ ( Cnj P!' R!' D!' ) ) /\ ( Imp Q!' D!' E!' ) ) /\ ( Imp P!' E!' G!' ) ) /\ ( Bic B!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_63 $)
ws-sc463 $a wff ( Sc463 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc463 $a |- [ ( Sc463 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Neg Q!' A!' ) /\ ( Imp P!' A!' B!' ) ) /\ ( Neg B!' D!' ) ) /\ ( Cnj P!' Q!' E!' ) ) /\ ( Bic D!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_65 $)
ws-sc265 $a wff ( Sc265 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc265 $a |- [ ( Sc265 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Imp P!' B!' D!' ) ) /\ ( Neg P!' E!' ) ) /\ ( Imp D!' E!' G!' ) ) /\ ( Imp A!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_86 $)
ws-sc286 $a wff ( Sc286 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc286 $a |- [ ( Sc286 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Imp P!' R!' B!' ) ) /\ ( Imp A!' B!' D!' ) ) /\ ( Imp Q!' R!' E!' ) ) /\ ( Imp P!' E!' G!' ) ) /\ ( Imp D!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_85 $)
ws-sc285 $a wff ( Sc285 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc285 $a |- [ ( Sc285 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Dis P!' Q!' A!' ) /\ ( Dis P!' R!' B!' ) ) /\ ( Imp A!' B!' D!' ) ) /\ ( Imp Q!' R!' E!' ) ) /\ ( Dis P!' E!' G!' ) ) /\ ( Imp D!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_55 $)
ws-sc255 $a wff ( Sc255 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc255 $a |- [ ( Sc255 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Neg P!' A!' ) /\ ( Dis P!' Q!' B!' ) ) /\ ( Imp B!' Q!' D!' ) ) /\ ( Imp A!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_52 $)
ws-sc252 $a wff ( Sc252 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc252 $a |- [ ( Sc252 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Neg A!' B!' ) ) /\ ( Neg P!' D!' ) ) /\ ( Neg Q!' E!' ) ) /\ ( Imp D!' E!' G!' ) ) /\ ( Imp B!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_49 $)
ws-sc249 $a wff ( Sc249 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc249 $a |- [ ( Sc249 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Dis P!' Q!' A!' ) /\ ( Neg A!' B!' ) ) /\ ( Neg P!' D!' ) ) /\ ( Neg Q!' E!' ) ) /\ ( Dis D!' E!' G!' ) ) /\ ( Imp B!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_45 $)
ws-sc245 $a wff ( Sc245 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc245 $a |- [ ( Sc245 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Dis P!' Q!' A!' ) /\ ( Neg A!' B!' ) ) /\ ( Neg P!' D!' ) ) /\ ( Imp B!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_45 $)
ws-sc445 $a wff ( Sc445 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc445 $a |- [ ( Sc445 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Dis P!' Q!' A!' ) /\ ( Cnj P!' A!' B!' ) ) /\ ( Bic P!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_11 $)
ws-sc511 $a wff ( Sc511 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc511 $a |- [ ( Sc511 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Imp P!' Q!' A!' ) /\ ( Neg P!' B!' ) ) /\ ( Imp B!' Q!' D!' ) ) /\ ( Dis A!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_5 $)
ws-sc25 $a wff ( Sc25 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc25 $a |- [ ( Sc25 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Neg A!' B!' ) ) /\ ( Neg P!' D!' ) ) /\ ( Imp D!' Q!' E!' ) ) /\ ( Imp B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_47 $)
ws-sc247 $a wff ( Sc247 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc247 $a |- [ ( Sc247 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Dis P!' Q!' A!' ) /\ ( Neg A!' B!' ) ) /\ ( Neg P!' D!' ) ) /\ ( Dis D!' Q!' E!' ) ) /\ ( Imp B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_6 $)
ws-sc56 $a wff ( Sc56 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc56 $a |- [ ( Sc56 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Neg Q!' A!' ) /\ ( Cnj P!' A!' B!' ) ) /\ ( Imp B!' R!' D!' ) ) /\ ( Dis Q!' R!' E!' ) ) /\ ( Imp P!' E!' G!' ) ) /\ ( Bic D!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_42 $)
ws-sc442 $a wff ( Sc442 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc442 $a |- [ ( Sc442 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Cnj P!' Q!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Cnj P!' B!' D!' ) ) /\ ( Dis A!' D!' E!' ) ) /\ ( Bic P!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_21 $)
ws-sc321 $a wff ( Sc321 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc321 $a |- [ ( Sc321 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Cnj P!' Q!' A!' ) /\ ( Imp P!' A!' B!' ) ) /\ ( Imp Q!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_57 $)
ws-sc457 $a wff ( Sc457 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc457 $a |- [ ( Sc457 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Neg P!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Cnj A!' B!' D!' ) ) /\ ( Neg D!' E!' ) ) /\ ( Dis P!' Q!' G!' ) ) /\ ( Bic E!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_68 $)
ws-sc268 $a wff ( Sc268 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc268 $a |- [ ( Sc268 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Imp P!' Q!' A!' ) /\ ( Imp A!' Q!' B!' ) ) /\ ( Dis P!' Q!' D!' ) ) /\ ( Imp B!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_67 $)
ws-sc267 $a wff ( Sc267 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc267 $a |- [ ( Sc267 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Dis P!' Q!' A!' ) /\ ( Imp A!' Q!' B!' ) ) /\ ( Imp P!' Q!' D!' ) ) /\ ( Imp B!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_55 $)
ws-sc455 $a wff ( Sc455 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc455 $a |- [ ( Sc455 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Neg P!' A!' ) /\ ( Cnj A!' Q!' B!' ) ) /\ ( Neg B!' D!' ) ) /\ ( Neg Q!' E!' ) ) /\ ( Dis P!' E!' G!' ) ) /\ ( Bic D!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_82 $)
ws-sc482 $a wff ( Sc482 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc482 $a |- [ ( Sc482 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Imp P!' B!' D!' ) ) /\ ( Cnj A!' D!' E!' ) ) /\ ( Neg P!' G!' ) ) /\ ( Bic E!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_13 $)
ws-sc513 $a wff ( Sc513 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc513 $a |- [ ( Sc513 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Imp P!' Q!' A!' ) /\ ( Imp Q!' P!' B!' ) ) /\ ( Dis A!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_521 $)
ws-sc2521 $a wff ( Sc2521 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc2521 $a |- [ ( Sc2521 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Imp P!' Q!' A!' ) /\ ( Neg A!' B!' ) ) /\ ( Imp Q!' P!' D!' ) ) /\ ( Imp B!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_43 $)
ws-sc443 $a wff ( Sc443 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc443 $a |- [ ( Sc443 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Dis P!' Q!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Dis P!' B!' D!' ) ) /\ ( Cnj A!' D!' E!' ) ) /\ ( Bic P!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_64 $)
ws-sc264 $a wff ( Sc264 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc264 $a |- [ ( Sc264 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Dis P!' Q!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Dis P!' B!' D!' ) ) /\ ( Imp D!' P!' E!' ) ) /\ ( Imp A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_63 $)
ws-sc263 $a wff ( Sc263 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc263 $a |- [ ( Sc263 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Dis P!' Q!' A!' ) /\ ( Neg P!' B!' ) ) /\ ( Dis B!' Q!' D!' ) ) /\ ( Imp D!' Q!' E!' ) ) /\ ( Imp A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_14 $)
ws-sc514 $a wff ( Sc514 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d R!' A!' B!' $. $d C!' A!' B!' $. df-s-sc514 $a |- [ ( Sc514 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Imp P!' Q!' A!' ) /\ ( Imp Q!' R!' B!' ) ) /\ ( Dis A!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_31 $)
ws-sc531 $a wff ( Sc531 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc531 $a |- [ ( Sc531 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Cnj R!' A!' B!' ) ) /\ ( Cnj Q!' R!' D!' ) ) /\ ( Imp P!' D!' E!' ) ) /\ ( Imp B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_62 $)
ws-sc562 $a wff ( Sc562 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc562 $a |- [ ( Sc562 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Cnj P!' Q!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Dis A!' B!' D!' ) ) /\ ( Dis P!' B!' E!' ) ) /\ ( Bic D!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_56 $)
ws-sc256 $a wff ( Sc256 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc256 $a |- [ ( Sc256 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Neg Q!' A!' ) /\ ( Dis P!' Q!' B!' ) ) /\ ( Imp B!' P!' D!' ) ) /\ ( Imp A!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_65 $)
ws-sc465 $a wff ( Sc465 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc465 $a |- [ ( Sc465 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Neg P!' A!' ) /\ ( Imp A!' Q!' B!' ) ) /\ ( Neg B!' D!' ) ) /\ ( Neg Q!' E!' ) ) /\ ( Cnj A!' E!' G!' ) ) /\ ( Bic D!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_21 $)
ws-sc521 $a wff ( Sc521 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc521 $a |- [ ( Sc521 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Neg P!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Cnj A!' B!' D!' ) ) /\ ( Bic P!' Q!' E!' ) ) /\ ( Imp D!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_83 $)
ws-sc483 $a wff ( Sc483 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc483 $a |- [ ( Sc483 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Neg P!' B!' ) ) /\ ( Imp B!' Q!' D!' ) ) /\ ( Cnj A!' D!' E!' ) ) /\ ( Bic E!' Q!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_61 $)
ws-sc261 $a wff ( Sc261 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc261 $a |- [ ( Sc261 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Neg P!' B!' ) ) /\ ( Imp B!' Q!' D!' ) ) /\ ( Imp D!' Q!' E!' ) ) /\ ( Imp A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_41 $)
ws-sc241 $a wff ( Sc241 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc241 $a |- [ ( Sc241 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Dis P!' Q!' A!' ) /\ ( Dis Q!' A!' B!' ) ) /\ ( Imp B!' A!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_66 $)
ws-sc466 $a wff ( Sc466 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc466 $a |- [ ( Sc466 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Neg P!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Imp A!' B!' D!' ) ) /\ ( Dis P!' B!' E!' ) ) /\ ( Bic D!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_44 $)
ws-sc444 $a wff ( Sc444 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc444 $a |- [ ( Sc444 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Cnj P!' Q!' A!' ) /\ ( Dis P!' A!' B!' ) ) /\ ( Bic P!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_5 $)
ws-sc55 $a wff ( Sc55 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc55 $a |- [ ( Sc55 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Imp P!' Q!' A!' ) /\ ( Bic A!' Q!' B!' ) ) /\ ( Imp P!' B!' C!' ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_33 $)
ws-sc433 $a wff ( Sc433 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc433 $a |- [ ( Sc433 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Dis P!' Q!' A!' ) /\ ( Dis A!' R!' B!' ) ) /\ ( Dis Q!' R!' D!' ) ) /\ ( Dis P!' D!' E!' ) ) /\ ( Bic B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_63 $)
ws-sc563 $a wff ( Sc563 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc563 $a |- [ ( Sc563 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Dis P!' Q!' A!' ) /\ ( Neg P!' B!' ) ) /\ ( Cnj B!' Q!' D!' ) ) /\ ( Dis P!' D!' E!' ) ) /\ ( Bic A!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s2_69 $)
ws-sc269 $a wff ( Sc269 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc269 $a |- [ ( Sc269 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Imp A!' Q!' B!' ) ) /\ ( Imp Q!' P!' D!' ) ) /\ ( Imp D!' P!' E!' ) ) /\ ( Imp B!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_34 $)
ws-sc334 $a wff ( Sc334 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' $. $d Q!' A!' B!' D!' E!' $. $d R!' A!' B!' D!' E!' $. $d C!' A!' B!' D!' E!' $. df-s-sc334 $a |- [ ( Sc334 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ( ( ( ( Imp Q!' R!' A!' ) /\ ( Imp P!' Q!' B!' ) ) /\ ( Cnj A!' B!' D!' ) ) /\ ( Imp P!' R!' E!' ) ) /\ ( Imp D!' E!' C!' ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s4_67 $)
ws-sc467 $a wff ( Sc467 P!' Q!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc467 $a |- [ ( Sc467 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Neg P!' A!' ) /\ ( Neg Q!' B!' ) ) /\ ( Imp A!' B!' D!' ) ) /\ ( Neg D!' E!' ) ) /\ ( Cnj A!' Q!' G!' ) ) /\ ( Bic E!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s3_41 $)
ws-sc341 $a wff ( Sc341 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' $. $d Q!' A!' B!' D!' $. $d R!' A!' B!' D!' $. $d C!' A!' B!' D!' $. df-s-sc341 $a |- [ ( Sc341 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ( ( ( Imp P!' R!' A!' ) /\ ( Cnj P!' Q!' B!' ) ) /\ ( Imp B!' R!' D!' ) ) /\ ( Imp A!' D!' C!' ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_41 $)
ws-sc541 $a wff ( Sc541 P!' Q!' R!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' $. $d Q!' A!' B!' D!' E!' G!' $. $d R!' A!' B!' D!' E!' G!' $. $d C!' A!' B!' D!' E!' G!' $. df-s-sc541 $a |- [ ( Sc541 P!' Q!' R!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ( ( ( ( ( Imp P!' Q!' A!' ) /\ ( Imp P!' R!' B!' ) ) /\ ( Imp A!' B!' D!' ) ) /\ ( Imp Q!' R!' E!' ) ) /\ ( Imp P!' E!' G!' ) ) /\ ( Bic D!' G!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_53 $)
ws-sc553 $a wff ( Sc553 P!' Q!' R!' M!' C!' ) $.
${ $d P!' A!' B!' D!' E!' G!' H!' I!' J!' $. $d Q!' A!' B!' D!' E!' G!' H!' I!' J!' $. $d R!' A!' B!' D!' E!' G!' H!' I!' J!' $. $d M!' A!' B!' D!' E!' G!' H!' I!' J!' $. $d C!' A!' B!' D!' E!' G!' H!' I!' J!' $. df-s-sc553 $a |- [ ( Sc553 P!' Q!' R!' M!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ex ( \ D!' . ( ex ( \ E!' . ( ex ( \ G!' . ( ex ( \ H!' . ( ex ( \ I!' . ( ex ( \ J!' . ( ( ( ( ( ( ( ( ( Dis P!' Q!' A!' ) /\ ( Dis A!' R!' B!' ) ) /\ ( Imp B!' M!' D!' ) ) /\ ( Imp P!' M!' E!' ) ) /\ ( Imp Q!' M!' G!' ) ) /\ ( Cnj E!' G!' H!' ) ) /\ ( Imp R!' M!' I!' ) ) /\ ( Cnj H!' I!' J!' ) ) /\ ( Bic D!' J!' C!' ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ] $. $}
$( C is the value of PM.s5_4 $)
ws-sc54 $a wff ( Sc54 P!' Q!' C!' ) $.
${ $d P!' A!' B!' $. $d Q!' A!' B!' $. $d C!' A!' B!' $. df-s-sc54 $a |- [ ( Sc54 P!' Q!' C!' ) =Df ( ex ( \ A!' . ( ex ( \ B!' . ( ( ( Imp P!' Q!' A!' ) /\ ( Imp P!' A!' B!' ) ) /\ ( Bic B!' A!' C!' ) ) ) ) ) ) ] $. $}
