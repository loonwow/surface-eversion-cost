# Lean checks for the 16π draft (29 Dec 2026, by Claude)
Lean 4.37.1, no Mathlib, no `sorry`; `leanchecker` accepts all three files. Run: `lean Halfway.lean` and so on (seconds). Eight versions with a planted error were rejected.
- `Halfway.lean`: exact algebra of the halfway shape (null curve, simple zeros, N·N, |A|² = |D|²C, both symmetries), the algebra behind "no pinch point and C > 0", the second-order algebra, and 12 + 4 = 16.
- `Hughes.lean`: the parity step of Hughes 1985. Smale's classification by two integers, invariance, additivity, the reflected sphere and one odd eversion are HYPOTHESES.
- `Assembly.lean`: the steps join up. All geometry, quoted theorems and computed bounds are HYPOTHESES; Lean shows they give an eversion that stays below 16π except at one moment, and that 16π is then the least peak.
Not checked: the programs and their bounds, any geometry or analysis, any quoted theorem.
