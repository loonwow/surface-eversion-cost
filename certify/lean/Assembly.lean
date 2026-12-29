/- Do the steps of the 16π draft join up?  29 Dec 2026, core Lean, no Mathlib.
   Everything geometric is a HYPOTHESIS here. What is proved: these hypotheses, and nothing else,
   give an eversion with energy at most 16π, and that 16π is then the least possible peak. -/
structure Setup where
  Imm : Type                       -- smooth immersions S² → R³
  Dif : Type                       -- diffeomorphisms of S²
  mul : Dif → Dif → Dif
  inv : Dif → Dif
  one : Dif
  act : Imm → Dif → Imm            -- f ↦ f ∘ k
  J   : Imm → Imm → Prop           -- joined by a path of immersions with energy ≤ 16π throughout
  turn : Imm → Imm                 -- f ↦ R ∘ f, the quarter turn R
  pos : Dif → Bool                 -- preserves orientation?
  Psi : Imm
  S4  : Imm
  iota : Imm                       -- the standard round sphere
  sig : Dif                        -- σ
  a   : Dif                        -- antipodal map
  -- elementary facts
  act_mul : ∀ f k l, act (act f k) l = act f (mul k l)
  act_one : ∀ f, act f one = f
  mul_assoc : ∀ k l m, mul (mul k l) m = mul k (mul l m)
  mul_inv : ∀ k, mul k (inv k) = one
  J_symm : ∀ {f g}, J f g → J g f                       -- run a path backwards
  J_trans : ∀ {f g h}, J f g → J g h → J f h            -- one path after another
  J_act : ∀ {f g} k, J f g → J (act f k) (act g k)      -- energy ignores relabelling
  J_turn : ∀ {f g}, J f g → J (turn f) (turn g)         -- and rotations
  turn_act : ∀ f k, turn (act f k) = act (turn f) k
  turn_back : ∀ {f g}, J f g → J (turn f) f             -- turn R back to the identity
  pos_mul : ∀ k l, pos (mul k l) = (pos k == pos l)
  pos_inv : ∀ k, pos (inv k) = pos k
  aa : mul a a = one
  a_rev : pos a = false
  sig_rev : pos sig = false
  -- the halfway surface (Lemma 3.1(3)):  Ψ = R ∘ Ψ ∘ σ⁻¹
  Psi_sym : act (turn Psi) (inv sig) = Psi
  -- COMPUTED (Propositions 4.1, 4.2)
  computed : J Psi S4
  -- Kuwert-Schätzle and the small C² ball, then moving and scaling the round sphere
  finish : ∃ k : Dif, J S4 (act iota k)
  -- Smale 1959: orientation-preserving diffeomorphisms are joined to the identity
  smale : ∀ k, pos k = true → J (act iota k) iota

namespace Setup
/-- Claim 1.1: the sphere is joined to its reversal with energy at most 16π throughout. -/
theorem eversion (S : Setup) : S.J S.iota (S.act S.iota S.a) := by
  obtain ⟨k, hk⟩ := S.finish
  have h1 : S.J S.Psi (S.act S.iota k) := S.J_trans S.computed hk
  -- the other half, by symmetry
  have h2 := S.J_act (S.inv S.sig) (S.J_turn h1)
  rw [S.Psi_sym] at h2
  have h3 := S.J_trans h2 (S.J_act (S.inv S.sig) (S.turn_back (S.J_symm h1)))
  have h4 : S.J (S.act S.iota k) (S.act (S.act S.iota k) (S.inv S.sig)) := S.J_trans (S.J_symm h1) h3
  have h5 := S.J_act (S.inv k) h4
  rw [S.act_mul, S.mul_inv, S.act_one, S.act_mul, S.act_mul] at h5
  -- h5 : ι is joined to ι ∘ τ with τ = k σ⁻¹ k⁻¹, which reverses orientation
  have hp : S.pos (S.mul (S.mul k (S.mul (S.inv S.sig) (S.inv k))) S.a) = true := by
    rw [S.pos_mul, S.pos_mul, S.pos_mul, S.pos_inv, S.pos_inv, S.a_rev, S.sig_rev]
    cases S.pos k <;> rfl
  have h6 := S.J_act S.a (S.smale _ hp)
  rw [S.act_mul, S.mul_assoc _ S.a S.a, S.aa, ← S.act_mul, S.act_one] at h6
  exact S.J_trans h5 h6
end Setup

/-- Claim 1.2. Energies are measured in whole units of π only at the point where Li-Yau is used.
    `peak` of a path is any upper bound of its energies; `E` is the set of eversions. -/
theorem least_peak {Path Moment : Type} (E : Path → Prop) (on : Moment → Path → Prop)
    (W : Moment → Int) (sheets : Moment → Nat → Prop)
    (quad : ∀ p, E p → ∃ m, on m p ∧ sheets m 4)        -- Lemma 7.4 (Max-Banchoff + density + limit)
    (liyau : ∀ m k, sheets m k → 4 * (k:Int) ≤ W m)      -- Li-Yau, Theorem 6
    (claim : ∃ p, E p ∧ ∀ m, on m p → W m ≤ 16) :        -- Claim 1.1
    (∀ p b, E p → (∀ m, on m p → W m ≤ b) → 16 ≤ b) ∧ ∃ p, E p ∧ ∀ m, on m p → W m ≤ 16 := by
  refine ⟨fun p b hp hb => ?_, claim⟩
  obtain ⟨m, hm, h4⟩ := quad p hp
  have := liyau m 4 h4; have := hb m hm; omega
#print axioms Setup.eversion
#print axioms least_peak
