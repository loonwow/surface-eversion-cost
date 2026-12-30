import Statement2
/-- the computation for the straight line, done by compiled code -/
theorem computedLine : Cert.checkLine 30 = true := by native_decide
#print axioms computedLine
