$( The same database with one wrong proof: every verifier must REJECT it.
   `wph wph ax-1` proves |- ( ph -> ( ph -> ph ) ), not the stated |- ( ph -> ( ps -> ph ) ). $)
$c ( ) -> wff |- $.
$v ph ps $.
wph $f wff ph $.
wps $f wff ps $.
wi $a wff ( ph -> ps ) $.
ax-1 $a |- ( ph -> ( ps -> ph ) ) $.
${
  mp.1 $e |- ph $.
  mp.2 $e |- ( ph -> ps ) $.
  ax-mp $a |- ps $.
$}
th1 $p |- ( ph -> ( ps -> ph ) ) $= wph wph ax-1 $.
