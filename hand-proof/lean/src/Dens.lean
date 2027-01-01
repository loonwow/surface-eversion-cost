/- Lemma 2.3 of the proof by hand, first half: the density (H² - K)dA of a graph, and its sum over two opposite points of an end. -/
import Cx
open Lean Lean.Grind Std Spec Cert
open Cert hiding dot
universe w
namespace Hand
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
/-- the first and second partial derivatives of a height function u(x, y) at a point -/
structure J2 (α : Type w) where
  (x y xx xy yy : α)
/-- the partial derivatives of its graph (x, y, u(x, y)) -/
def graph (j : J2 α) : Parts α where
  x := fun c => match c with | 0 => 1 | 1 => 0 | 2 => j.x
  y := fun c => match c with | 0 => 0 | 1 => 1 | 2 => j.y
  xx := fun c => match c with | 0 => 0 | 1 => 0 | 2 => j.xx
  xy := fun c => match c with | 0 => 0 | 1 => 0 | 2 => j.xy
  yy := fun c => match c with | 0 => 0 | 1 => 0 | 2 => j.yy
/-- K dA for a surface with the partial derivatives d: (L N - M²)/g times √g with L = d.xx · n/√g, ...; g² pow52 g = 1/√g -/
noncomputable def KdA (d : Parts α) : α :=
  (Spec.dot d.xx (normal d) * Spec.dot d.yy (normal d) - Spec.dot d.xy (normal d) ^ 2) * (g d * pow52 (g d))
/-- (H² - K) dA -/
noncomputable def dens (d : Parts α) : α := Spec.h d pow52 - KdA d
/-- the density of ∫ (H² - K) dA for the flat metric: ((u_xx - u_yy)² + 4u_xy²)/4 -/
def quad (j : J2 α) : α := ((j.xx - j.yy) ^ 2 + 4 * j.xy ^ 2) / 4
theorem sq_le_one {G r : α} (h0 : 0 ≤ G) (h1 : G ≤ 1) (r0 : 0 < r) (e : r ^ 2 * (1 + G) ^ 5 = 1) : 1 - 31 * G ≤ r ∧ r ≤ 1 := by
  have g2 := mul_nn h0 h0; have g3 := mul_nn g2 h0; have g4 := mul_nn g3 h0; have g5 := mul_nn g4 h0
  have k := show 0 ≤ 1 - G by grind
  have k2 := mul_nn h0 k; have k3 := mul_nn g2 k; have k4 := mul_nn g3 k; have k5 := mul_nn g4 k
  have a : 1 + 5 * G ≤ (1 + G) ^ 5 ∧ (1 + G) ^ 5 ≤ 1 + 31 * G := by clear e r0; constructor <;> grind
  clear g2 g3 g4 g5 k k2 k3 k4 k5
  have r1 : r ≤ 1 := Classical.byContradiction fun n => by
    have b := OrderedRing.mul_pos (show 0 < r - 1 by grind) (show 0 < r + 1 by grind)
    have c := mul_nn (show 0 ≤ r ^ 2 by have := sqs r; grind) (show 0 ≤ (1 + G) ^ 5 - 1 by grind); grind
  refine ⟨?_, r1⟩
  have b := mul_nn (lle r0) (show 0 ≤ 1 - r by grind)
  have c := mul_nn (show 0 ≤ r ^ 2 by have := sqs r; grind) (show 0 ≤ 1 + 31 * G - (1 + G) ^ 5 by grind)
  have d := mul_nn (show 0 ≤ 1 - r ^ 2 by grind) h0; grind
/-- for slopes at most 1 the density differs from `quad` by at most 19 |Du|² |D²u|² -/
theorem dens_quad (H : Complete α) (j : J2 α) (h : j.x ^ 2 + j.y ^ 2 ≤ 1) :
    Bd (dens (graph j) - quad j) (19 * (j.x ^ 2 + j.y ^ 2) * (j.xx ^ 2 + 2 * j.xy ^ 2 + j.yy ^ 2)) := by
  obtain ⟨p, q, a, b, c⟩ := j
  have G0 : 0 ≤ p ^ 2 + q ^ 2 := by have := sqs p; have := sqs q; grind
  have eg : g (graph ⟨p, q, a, b, c⟩) = 1 + (p ^ 2 + q ^ 2) := by simp only [g, E1, F1, G1, Spec.dot, graph]; grind
  obtain ⟨r0, r1⟩ := pow52_ok H (1 + (p ^ 2 + q ^ 2)) (by grind)
  have ed : dens (graph ⟨p, q, a, b, c⟩) = ((a + c + (q ^ 2 * a - 2 * p * q * b + p ^ 2 * c)) ^ 2 - 4 * (1 + (p ^ 2 + q ^ 2)) * (a * c - b ^ 2)) * pow52 (1 + (p ^ 2 + q ^ 2)) / 4 := by
    unfold dens Spec.h KdA; rw [eg]; generalize (pow52 _ : α) = r; simp only [M, E1, F1, G1, normal, cross, Spec.dot, graph]; grind
  rw [ed]; clear ed eg
  obtain ⟨s0, s1⟩ := sq_le_one G0 h r0 r1
  generalize pow52 (1 + (p ^ 2 + q ^ 2)) = r at *; clear r1
  simp only [quad] at *
  have N0 : 0 ≤ a ^ 2 + 2 * b ^ 2 + c ^ 2 := by have := sqs a; have := sqs b; have := sqs c; grind
  have GN := mul_nn G0 N0
  have GGN := mul_nn GN (show 0 ≤ 1 - (p ^ 2 + q ^ 2) by grind)
  -- the three parts of the error
  have m2 : (q ^ 2 * a - 2 * p * q * b + p ^ 2 * c) ^ 2 ≤ (p ^ 2 + q ^ 2) * (a ^ 2 + 2 * b ^ 2 + c ^ 2) := by
    have := mul_nn (sqs q) (sqs (q * b + p * a)); have := mul_nn (sqs p) (sqs (q * c + p * b)); have := sqs (q ^ 2 * c - p ^ 2 * a)
    clear s0 s1 r0; grind
  have ms : Bd (2 * (a + c) * (q ^ 2 * a - 2 * p * q * b + p ^ 2 * c)) (8 * ((p ^ 2 + q ^ 2) * (a ^ 2 + 2 * b ^ 2 + c ^ 2))) := by
    have i := fun x y : α => mul_nn (sqs x) (sqs y)
    have := i q (a + c - a); have := i q (a + c + a); have := i p (a + c - c); have := i p (a + c + c); have := sqs (p * (a + c) + q * b); have := sqs (p * (a + c) - q * b)
    have := i p (a - c); have := i q (a - c); have := i p a; have := i p b; have := i p c; have := i q a; have := i q b; have := i q c
    clear s0 s1 r0 m2 i GN GGN N0 G0 h H; constructor <;> grind
  have mk : Bd (4 * (p ^ 2 + q ^ 2) * (a * c - b ^ 2)) (2 * ((p ^ 2 + q ^ 2) * (a ^ 2 + 2 * b ^ 2 + c ^ 2))) := by
    have := mul_nn G0 (sqs (a - c)); have := mul_nn G0 (sqs (a + c)); have := mul_nn G0 (sqs b); clear s0 s1 r0 m2 ms; constructor <;> grind
  have Q0 : 0 ≤ ((a - c) ^ 2 + 4 * b ^ 2) / 4 ∧ ((a - c) ^ 2 + 4 * b ^ 2) / 4 ≤ (a ^ 2 + 2 * b ^ 2 + c ^ 2) / 2 := by
    have := sqs (a - c); have := sqs b; have := sqs (a + c); constructor <;> grind
  have m0 := sqs (q ^ 2 * a - 2 * p * q * b + p ^ 2 * c)
  have E : Bd ((a + c + (q ^ 2 * a - 2 * p * q * b + p ^ 2 * c)) ^ 2 - 4 * (1 + (p ^ 2 + q ^ 2)) * (a * c - b ^ 2) - 4 * (((a - c) ^ 2 + 4 * b ^ 2) / 4)) (11 * ((p ^ 2 + q ^ 2) * (a ^ 2 + 2 * b ^ 2 + c ^ 2))) := by
    clear s0 s1 r0 GGN; generalize q ^ 2 * a - 2 * p * q * b + p ^ 2 * c = m at *; generalize p ^ 2 + q ^ 2 = G at *; generalize hN : a ^ 2 + 2 * b ^ 2 + c ^ 2 = N at *; grind [Bd]
  have F := E.mul (show Bd r 1 by constructor <;> grind)
  have R := (Bd.self Q0.1).mul (show Bd (1 - r) (31 * (p ^ 2 + q ^ 2)) by constructor <;> grind)
  have S := mul_nn G0 (show 0 ≤ (a ^ 2 + 2 * b ^ 2 + c ^ 2) / 2 - ((a - c) ^ 2 + 4 * b ^ 2) / 4 by grind)
  clear E mk ms m2 m0 Q0 GGN s0 s1 r0
  generalize ((a - c) ^ 2 + 4 * b ^ 2) / 4 = Q at *; generalize (a + c + _) ^ 2 - _ = D at *; generalize p ^ 2 + q ^ 2 = G at *; generalize a ^ 2 + 2 * b ^ 2 + c ^ 2 = N at *
  grind [Bd]
/-! ## Two opposite points
At an end, with μ = 1/(wρ) and q = w/ρ², the slopes are μ·(bounded), and the second derivatives are q·(leading + μ·odd + μ²·bounded), where `leading` belongs to
w log ρ and `odd` changes sign at the opposite point. So the cross term of first order cancels in the sum over two opposite points. -/
theorem quad_pair {C μ q a b : α} (C0 : 0 ≤ C) (m0 : 0 ≤ μ) (m1 : μ ≤ 1) (e : a ^ 2 + b ^ 2 = 1) {g1 g2 g3 r1 r2 r3 s1 s2 s3 x y x' y' : α}
    (hg1 : Bd g1 C) (hg2 : Bd g2 C) (hg3 : Bd g3 C) (h1 : Bd r1 C) (h2 : Bd r2 C) (h3 : Bd r3 C) (k1 : Bd s1 C) (k2 : Bd s2 C) (k3 : Bd s3 C) :
    Bd (quad ⟨x, y, q * (a + μ * g1 + μ ^ 2 * r1), q * (b + μ * g2 + μ ^ 2 * r2), q * (-a + μ * g3 + μ ^ 2 * r3)⟩ +
      quad ⟨x', y', q * (a - μ * g1 + μ ^ 2 * s1), q * (b - μ * g2 + μ ^ 2 * s2), q * (-a - μ * g3 + μ ^ 2 * s3)⟩ - 2 * q ^ 2) ((8 * C + 16 * C * C) * (μ ^ 2 * q ^ 2)) := by
  have M : Bd μ 1 := ⟨by grind, m1⟩
  have A : Bd a 1 ∧ Bd b 1 := by
    have := sqs a; have := sqs b; have := sqs (a - 1); have := sqs (a + 1); have := sqs (b - 1); have := sqs (b + 1); constructor <;> constructor <;> grind
  have f : ∀ {a g r s : α}, Bd a 1 → Bd g (2 * C) → Bd r (2 * C) → Bd s (2 * C) → Bd (4 * (a * (r + s)) + ((g + μ * r) * (g + μ * r) + (g + -(μ * s)) * (g + -(μ * s)))) (4 * (1 * (2 * C + 2 * C)) + ((2 * C + 1 * (2 * C)) * (2 * C + 1 * (2 * C)) + (2 * C + 1 * (2 * C)) * (2 * C + 1 * (2 * C)))) :=
    fun ha hg hr hs => ((Bd.self (show (0 : α) ≤ 4 by grind)).mul (ha.mul (hr.add hs))).add (((hg.add (M.mul hr)).mul (hg.add (M.mul hr))).add ((hg.add (M.mul hs).neg).mul (hg.add (M.mul hs).neg)))
  have F := f A.1 (g := g1 - g3) (r := r1 - r3) (s := s1 - s3) (by grind [Bd]) (by grind [Bd]) (by grind [Bd])
  have G := f A.2 (g := 2 * g2) (r := 2 * r2) (s := 2 * s2) (by grind [Bd]) (by grind [Bd]) (by grind [Bd])
  have K := (F.add G).mul (Bd.self (show 0 ≤ μ ^ 2 * q ^ 2 / 4 by have := mul_nn (sqs μ) (sqs q); grind))
  clear F G f M A hg1 hg2 hg3 h1 h2 h3 k1 k2 k3 m1 m0
  refine cast ?_ K; congr 1
  · simp only [quad]; grind
  · grind
theorem sq_bd {x c : α} (h : Bd x c) : x * x ≤ c * c := by have := mul_nn (show 0 ≤ c - x by grind [Bd]) (show 0 ≤ c + x by grind [Bd]); grind
/-- the sum of the true densities at two opposite points is 2q² up to a multiple of μ²q² that depends only on the bound C -/
theorem dens_pair (H : Complete α) {C μ q a b : α} (C0 : 0 ≤ C) (m0 : 0 ≤ μ) (m1 : μ * (2 * C * C + 1) ≤ 1) (e : a ^ 2 + b ^ 2 = 1) {g1 g2 g3 r1 r2 r3 s1 s2 s3 x y x' y' : α}
    (hg1 : Bd g1 C) (hg2 : Bd g2 C) (hg3 : Bd g3 C) (h1 : Bd r1 C) (h2 : Bd r2 C) (h3 : Bd r3 C) (k1 : Bd s1 C) (k2 : Bd s2 C) (k3 : Bd s3 C)
    (hx : Bd x C) (hy : Bd y C) (hx' : Bd x' C) (hy' : Bd y' C) :
    Bd (dens (graph ⟨μ * x, μ * y, q * (a + μ * g1 + μ ^ 2 * r1), q * (b + μ * g2 + μ ^ 2 * r2), q * (-a + μ * g3 + μ ^ 2 * r3)⟩) +
      dens (graph ⟨μ * x', μ * y', q * (a - μ * g1 + μ ^ 2 * s1), q * (b - μ * g2 + μ ^ 2 * s2), q * (-a - μ * g3 + μ ^ 2 * s3)⟩) - 2 * q ^ 2)
      ((8 * C + 16 * C * C + 304 * C * C * ((1 + 2 * C) * (1 + 2 * C))) * (μ ^ 2 * q ^ 2)) := by
  have CC := mul_nn C0 C0; have mC := mul_nn m0 CC
  have m1' : μ ≤ 1 := by grind
  have M : Bd μ 1 := ⟨by grind, m1'⟩
  have A : Bd a 1 ∧ Bd b 1 := by
    have := sqs a; have := sqs b; have := sqs (a - 1); have := sqs (a + 1); have := sqs (b - 1); have := sqs (b + 1); constructor <;> constructor <;> grind
  have P := quad_pair C0 m0 m1' e (q := q) (x := μ * x) (y := μ * y) (x' := μ * x') (y' := μ * y') hg1 hg2 hg3 h1 h2 h3 k1 k2 k3
  have mm : 0 ≤ μ ^ 2 ∧ μ ^ 2 ≤ 1 ∧ 2 * C * C * μ ^ 2 ≤ 1 := by
    have := mul_nn m0 (show 0 ≤ 1 - μ by grind); have := mul_nn mC (show 0 ≤ 1 - μ by grind); have := sqs μ; exact ⟨by grind, by grind, by grind⟩
  have qq : 0 ≤ q ^ 2 := by have := sqs q; grind
  -- one point
  have one : ∀ {x y u v w : α}, Bd x C → Bd y C → Bd u (1 + 2 * C) → Bd v (1 + 2 * C) → Bd w (1 + 2 * C) →
      Bd (dens (graph ⟨μ * x, μ * y, q * u, q * v, q * w⟩) - quad ⟨μ * x, μ * y, q * u, q * v, q * w⟩) (152 * C * C * ((1 + 2 * C) * (1 + 2 * C)) * (μ ^ 2 * q ^ 2)) := fun {x y u v w} hx hy hu hv hw => by
    have hx := sq_bd hx; have hy := sq_bd hy; have hu := sq_bd hu; have hv := sq_bd hv; have hw := sq_bd hw
    have G := OrderedRing.mul_le_mul_of_nonneg_left (show x * x + y * y ≤ 2 * C * C by grind) mm.1
    have N := OrderedRing.mul_le_mul_of_nonneg_left (show u * u + 2 * (v * v) + w * w ≤ 4 * ((1 + 2 * C) * (1 + 2 * C)) by grind) qq
    have D := dens_quad H ⟨μ * x, μ * y, q * u, q * v, q * w⟩ (by dsimp only; grind)
    refine D.mono ?_
    have := mle G N (mul_nn mm.1 (by have := sqs x; have := sqs y; grind)) (mul_nn qq (by have := sqs (1 + 2 * C); grind))
    dsimp only; clear D hx hy hu hv hw G N P; grind
  have B := fun {a g r : α} (ha : Bd a 1) (hg : Bd g C) (hr : Bd r C) => (ha.add (M.mul hg)).add ((show Bd (μ ^ 2) 1 by constructor <;> grind).mul hr)
  have B' : ∀ {a g r : α}, Bd a 1 → Bd g C → Bd r C → Bd (a + μ * g + μ ^ 2 * r) (1 + 2 * C) := fun ha hg hr => (B ha hg hr).mono (by grind)
  have B'' : ∀ {a g r : α}, Bd a 1 → Bd g C → Bd r C → Bd (a - μ * g + μ ^ 2 * r) (1 + 2 * C) := fun ha hg hr => cast (by congr 1; grind) (B' ha hg.neg hr)
  have O := one hx hy (B' A.1 hg1 h1) (B' A.2 hg2 h2) (B' A.1.neg hg3 h3)
  have O' := one hx' hy' (B'' A.1 hg1 k1) (B'' A.2 hg2 k2) (B'' A.1.neg hg3 k3)
  have S := (O.add O').add P
  clear one B B' B'' O O' P A hg1 hg2 hg3 h1 h2 h3 k1 k2 k3 M; exact cast (by congr 1 <;> grind) S
end Hand
