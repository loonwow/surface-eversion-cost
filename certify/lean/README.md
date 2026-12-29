# Lean checks for the 16π draft (29 Dec 2026, by Claude)
Lean 4.37.1, no Mathlib, no `sorry`; `leanchecker` accepts both files. Run: `lean Halfway.lean`, `lean Assembly.lean` (seconds). Four versions with a planted error were rejected.
- `Halfway.lean`: exact algebra of the halfway shape (null curve, simple zeros, N·N, |A|² = |D|²C, both symmetries), the second-order algebra, and 12 + 4 = 16.
- `Assembly.lean`: the steps join up. All geometry, all quoted theorems and the computed bounds are HYPOTHESES; Lean shows they give an eversion with energy at most 16π, and that 16π is then the least peak. It does not show the strict "below 16π except at one moment".
Not checked: the programs and their bounds, any geometry or analysis, any quoted theorem.
