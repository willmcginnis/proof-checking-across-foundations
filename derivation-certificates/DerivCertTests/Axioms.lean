-- derivation-certificates: `#print axioms` for every name in
-- DerivCertTests/axioms-required-names.txt (run by the build script with `lake env lean`).
import DerivCert
import DerivCertTests

#print axioms DerivCert.Formula.subst
#print axioms DerivCert.Entry.Valid
#print axioms DerivCert.check_sound
#print axioms DerivCert.check_sound_get
#print axioms DerivCert.check
#print axioms DerivCert.checkEntry
#print axioms DerivCert.checkFrom
#print axioms DerivCert.runLines
#print axioms DerivCert.stepLine
#print axioms DerivCert.matchPrems
#print axioms DerivCert.mpResult
#print axioms DerivCert.mpNeg
#print axioms DerivCert.lookup
#print axioms DerivCert.listGetD
#print axioms DerivCert.instOf
#print axioms DerivCert.Formula.beq
#print axioms DerivCert.Formula.beq_iff
#print axioms DerivCert.Formula.subst_subst
#print axioms DerivCert.ctxF_subst
#print axioms DerivCert.Deriv.subst
#print axioms DerivCert.Formula.eval
#print axioms DerivCert.deriv_sound_eval
#print axioms DerivCert.not_deriv_var
#print axioms DerivCert.allDeriv_mem
#print axioms DerivCert.sigmaOf
#print axioms DerivCertTests.testLib_check
#print axioms DerivCertTests.testLib_valid
#print axioms DerivCertTests.c_t2_01
#print axioms DerivCertTests.c_t2_02
#print axioms DerivCertTests.c_t2_04
#print axioms DerivCertTests.c_t2_05
#print axioms DerivCertTests.c_t2_06
#print axioms DerivCertTests.c_syl
#print axioms DerivCertTests.c_sylMid
#print axioms DerivCertTests.c_t2_06_id
#print axioms DerivCertTests.ctl_corruptAxiom
#print axioms DerivCertTests.ctl_wrongGoal
#print axioms DerivCertTests.ctl_forwardMp
#print axioms DerivCertTests.ctl_selfMp
#print axioms DerivCertTests.ctl_hypRange
#print axioms DerivCertTests.ctl_lemLater
#print axioms DerivCertTests.ctl_lemSelf
#print axioms DerivCertTests.ctl_lemMissing
#print axioms DerivCertTests.ctl_lemSigma
#print axioms DerivCertTests.ctl_lemPremsOrder
#print axioms DerivCertTests.ctl_lemPremsCount
#print axioms DerivCertTests.ctl_mpMinor
#print axioms DerivCertTests.ctl_var0
#print axioms DerivCertTests.ctl_noSteps
#print axioms DerivCertTests.ctl_positive
