/-! ## The file of all propositions

This is no file of its own: this project's build script, which is not published, puts it behind the first part of RecordsInKernel.lean and runs both as one file, with the namespace of the release for RELEASE_NAMESPACE. -/

/-- The records that Lean's kernel refuses as our reader wrote them: a projection of a class with a universe parameter, written as the recursor. -/
def refusedOnes : List Name := [`LT.lt, `Pow.pow, `NatPow.pow, `LE.le, `List.hasDecEq._f]

run_cmd Lean.Elab.Command.liftCoreM do
  let some file ← IO.getEnv "EXPORT" | throwError "EXPORT: the export"
  let some roots ← IO.getEnv "ROOTS" | throwError "ROOTS: the names of the propositions"
  RecordsInKernel.go file ``RELEASE_NAMESPACE.File.decls roots refusedOnes
  -- a control: with the statement of ✱54·42 for ✱54·43 one term differs, and the kernel refuses that record as well
  KernelAcceptancePropositionsTests.alter5443 `RELEASE_NAMESPACE
  let ds := ``RELEASE_NAMESPACE.File.decls
  let ci ← getConstInfoDefn ds
  let (_, r) ← KernelAcceptancePropositionsTests.recordOf ds "PM.q54_43"
  addDecl (.defnDecl { ci with name := `withStatementDecls, value := ci.value.replace fun e => if e.isConstOf r then some (.const `badStatement []) else none, all := [`withStatementDecls] })
  RecordsInKernel.go file `withStatementDecls roots (refusedOnes ++ [`PM.q54_43]) 1
