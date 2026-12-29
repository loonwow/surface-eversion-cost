/- Soundness of the model operations of Fast.lean except the product, part 2. -/
import FA
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]

variable {u v : α}
section
theorem rnd_sound (a : Array Int64) {k : Nat} (hk0 : 1 ≤ k) (hk : k ≤ 50) (hu : Bd u 1) (hv : Bd v 1) :
    ∀ n i r d, r.size = i → (∀ j, j < n → (z a[i + j]!).natAbs < 2 ^ 62) →
      let q := rnd a (Int64.ofNat k) (Int64.ofNat (2 ^ (k - 1))) n i r d
      Bd (S n (fun j => ((z a[i + j]! : Int) : α) * mon u v (i + j)) - 2 ^ k * (evA u v q.1 - evA u v r)) (nc q.2 - nc d) := by
  intro n; induction n with
  | zero => intro i r d _ _; simp only [rnd, S]; have e : ∀ x p d: α, 0 - p * (x - x) = 0 ∧ d - d = 0 := by intros; grind
            rw [(e _ _ (nc d)).1, (e 0 0 _).2]; exact Bd.zero
  | succ n ih =>
    intro i r d hr hb
    simp only [rnd]
    have hx := hb 0 (by omega); rw [Nat.add_zero] at hx
    have st := rnd_step hk0 hk hx
    simp only at st
    generalize (a[i]! + Int64.ofNat (2 ^ (k - 1))) >>> Int64.ofNat k = y at *
    have IH := ih (i + 1) (r.push (enc y)) (d + abs64 (a[i]! - y <<< Int64.ofNat k)) (by rw [Array.size_push, hr])
      (fun j hj => by rw [show i + 1 + j = i + (j + 1) by omega]; exact hb (j + 1) (by omega))
    simp only at IH
    rw [evA_push, hr, z_abs, st, nc_add] at IH
    rw [S_head]
    rw [S_congr (g := fun j => ((z a[i + (j + 1)]! : Int) : α) * mon u v (i + (j + 1))) (fun j _ => by rw [show i + 1 + j = i + (j + 1) by omega])] at IH
    have T := term_bd hu hv (cast_abs (α := α) (z a[i]! - z y * 2 ^ k)) i
    have T2 := IH.add T
    have e : ((z a[i]! - z y * 2 ^ k : Int) : α) = ((z a[i]! : Int) : α) - ((z y : Int) : α) * 2 ^ k := by
      rw [Ring.intCast_sub, Ring.intCast_mul, cast_two_pow]
    rw [e] at T2
    simp only [Nat.add_zero, z_abs, st]
    have e2 : ∀ A B X Y M K E Q D N : α, A - K * (Q - (E + Y * M)) + (X - Y * K) * M = X * M + A - K * (Q - E) ∧
      N - (D + B) + B = N - D := by intros; constructor <;> grind
    unfold nc at T2 ⊢
    rw [(e2 _ 0 _ _ _ _ _ _ 0 0).1, (e2 0 _ 0 0 0 0 0 0 _ _).2] at T2
    exact T2
theorem evA_nil : evA u v (#[] : Array Nat) = (0:α) := rfl
theorem evA_enc (a : Array Int64) : evA u v (a.map enc) = (evZ u v a : α) := by
  unfold evA evZ; rw [Array.size_map]; apply S_congr; intro i hi
  unfold cf; rw [get_map _ _ hi, dec_enc]
theorem evZ_dec (a : Array Nat) : evZ u v (a.map dec) = (evA u v a : α) := by
  unfold evA evZ; rw [Array.size_map]; apply S_congr; intro i hi
  unfold cf; rw [get_map _ _ hi]
/-- |f - 2^-s Σ| ≤ e 2^-s for an array of machine integers -/
def EnZ (u v : α) (a : Array Int64) (e : Nat) (s : Int) (f : α) : Prop := Bd (f - P s * evZ u v a) (P s * nc e)
theorem rshift_sound (hu : Bd u 1) (hv : Bd v 1) (deg : Nat) {a : Array Int64} {e : Nat} {s : Int} {f : α} (k : Nat)
    (h : EnZ u v a e s f) : En u v (rshift deg a e s k) f := by
  unfold rshift; split
  · unfold En; simp only; rw [evA_enc]; exact h
  split
  · rename_i h0 hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have R := rnd_sound (α := α) a (k := k) (by omega) hc.1 hu hv a.size 0 (Array.mkEmpty a.size) 0 (by rfl)
      (fun j hj => by rw [Nat.zero_add]; exact Nat.lt_of_le_of_lt (max64_le a hj) hc.2)
    simp only at R ⊢
    generalize rnd a (Int64.ofNat k) (Int64.ofNat (2 ^ (k - 1))) a.size 0 (Array.mkEmpty a.size) 0 = q at *
    have e0 : evA u v (Array.mkEmpty a.size : Array Nat) = (0:α) := rfl
    rw [e0, nc_zero] at R; simp only [Nat.zero_add] at R
    have R2 := h.add (R.scale (Pn s))
    unfold En; simp only
    have e1 : f - P s * evZ u v a + P s * (S a.size (fun j => ((z a[j]! : Int) : α) * mon u v j) - 2 ^ k * (evA u v q.1 - 0))
        = f - P (s - k) * evA u v q.1 := by rw [P_sub_nat]; show f - P s * S _ _ + _ = _; grind
    have e2 : P s * nc e + P s * (nc q.2 - 0) = P s * (nc (e + q.2) : α) := by rw [nc_add]; grind
    rw [e1, e2] at R2; exact shift_bd R2
  · apply pure_sound; apply shift_bd
    have R2 := h.add ((evZ_bd hu hv a).scale (Pn s))
    rw [nc_add]
    have e1 : ∀ x y : α, x - y + y = x := by intros; grind
    rw [e1] at R2; exact R2.mono (by grind)
theorem pack_sound (hu : Bd u 1) (hv : Bd v 1) (deg : Nat) {a : Array Int64} {e : Nat} {s : Int} {f : α}
    (h : EnZ u v a e s f) : En u v (pack deg a e s) f := rshift_sound hu hv deg _ h
/-- a coefficientwise exact factor -/
theorem evZ_fac (a : Array Nat) (g : Nat → Int64) (c : α) (h : ∀ i, i < a.size → ((z (g a[i]!) : Int) : α) = c * cf a i) :
    evZ u v (a.map g) = c * evA u v a := by
  unfold evZ evA; rw [Array.size_map, ← S_mul]; apply S_congr; intro i hi
  rw [get_map _ _ hi, h i hi]; grind
theorem natAbs_mul_lt {a b : Int} {A : Nat} {N : Nat} (h : a.natAbs ≤ A) (h2 : A * b.natAbs < N) : (a * b).natAbs < N := by
  rw [Int.natAbs_mul]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h) h2
theorem lsh_sound (hu : Bd u 1) (hv : Bd v 1) {t : F} {f : α} (h : En u v t f) (k : Nat) : En u v (t.lsh k) f := by
  unfold F.lsh; split
  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hm : z (Int64.ofNat (2 ^ k)) = ((2 ^ k : Nat) : Int) := z_ofNat (Nat.pow_lt_pow_right (by omega) (by omega))
    have E := evZ_fac (α := α) (u := u) (v := v) t.c (fun x => dec x * Int64.ofNat (2 ^ k)) (2 ^ k) (by
      intro i hi
      have := natAbs_mul_lt (b := ((2 ^ k : Nat) : Int)) (amax_le t.c hi) (by rw [Int.natAbs_natCast]; exact hc.1)
      rw [z_mul, hm, Ring.intCast_mul]
      · have : (((2 ^ k : Nat) : Int) : α) = 2 ^ k := nc_pow k
        rw [this]; unfold cf; grind
      · rw [hm]; omega
      · rw [hm]; omega)
    unfold En; simp only
    have E2 : evA u v (t.c.map (fun x => enc (dec x * Int64.ofNat (2 ^ k)))) = 2 ^ k * (evA u v t.c : α) := by
      rw [← E, ← evA_enc, Array.map_map]; rfl
    rw [E2]
    have p := P_add_nat (α := α) t.s k
    have e1 : ((( t.e * 2 ^ k : Nat) : Int) : α) = nc t.e * 2 ^ k := by rw [← nc_pow, ← nc_mul]; rfl
    rw [e1]
    have e2 : ∀ x : α, P (t.s + k) * (2 ^ k * x) = P t.s * x ∧ P (t.s + k) * (x * 2 ^ k) = P t.s * x := by intro x; rw [← p]; constructor <;> grind
    rw [(e2 _).1, (e2 _).2]; exact h
  · apply pure_sound; refine (sup_sound' hu hv h).mono ?_
    rw [nc_mul, nc_pow, ← P_add_nat (α := α) t.s k]; grind
theorem al_sound (hu : Bd u 1) (hv : Bd v 1) {t : F} {f : α} (h : En u v t f) (s : Int) : En u v (t.al s) f ∧ (t.al s).s = s := by
  have hs : ∀ d a e s k, (rshift d a e s k).s = s - k := by
    intro d a e s k; unfold rshift; split
    · simp only; omega
    split <;> rfl
  unfold F.al; split
  · exact ⟨h, by assumption⟩
  split
  · refine ⟨lsh_sound hu hv h _, ?_⟩
    have : ∀ k, (t.lsh k).s = t.s + k := by intro k; unfold F.lsh; split <;> rfl
    rw [this]; omega
  · refine ⟨rshift_sound hu hv _ _ ?_, by rw [hs]; omega⟩
    unfold EnZ; rw [evZ_dec]; exact h
theorem nrm_sound (hu : Bd u 1) (hv : Bd v 1) {t : F} {f : α} (h : En u v t f) : En u v t.nrm f := by
  unfold F.nrm; simp only; split
  · exact lsh_sound hu hv h _
  · exact h

/-! ## sums, constants, factors -/
def pcf (a : Array Nat) (i : Nat) : α := ((z (dec (a.getD i (2 ^ 40))) : Int) : α)
theorem pcf_lt (a : Array Nat) {i : Nat} (h : i < a.size) : (pcf a i : α) = cf a i := by
  unfold pcf cf; rw [getElem!_pos a i h]; simp [Array.getD, h]
theorem pcf_ge (a : Array Nat) {i : Nat} (h : a.size ≤ i) : (pcf a i : α) = 0 := by
  unfold pcf; have : a.getD i (2 ^ 40) = 2 ^ 40 := by simp [Array.getD]; omega
  rw [this]; have : z (dec (2 ^ 40)) = 0 := by decide
  rw [this]; exact Ring.intCast_zero
theorem pcf_nat (a : Array Nat) (i : Nat) {A : Nat} (h : amax a ≤ A) : (z (dec (a.getD i (2 ^ 40)))).natAbs ≤ A := by
  by_cases c : i < a.size
  · have h1 := amax_le a c; unfold ab at h1; rw [getElem!_pos a i c] at h1
    have : a.getD i (2 ^ 40) = a[i] := by simp [Array.getD, c]
    rw [this]; omega
  · have : a.getD i (2 ^ 40) = 2 ^ 40 := by simp [Array.getD]; omega
    rw [this]; have : z (dec (2 ^ 40)) = 0 := by decide
    rw [this]; simp
theorem evA_pad (a : Array Nat) {n : Nat} (h : a.size ≤ n) : S n (fun i => pcf a i * mon u v i) = (evA u v a : α) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [S_app, S_zero k (fun i _ => by rw [pcf_ge _ (by omega)]; grind)]
  unfold evA; rw [S_congr (fun i hi => by rw [pcf_lt a hi])]; grind
/-- sg = 1 or -1 -/
theorem zipA_sound (f : Int64 → Int64 → Int64) (sg : α) (a b : Array Nat)
    (hf : ∀ i, ((z (f (dec (a.getD i (2 ^ 40))) (dec (b.getD i (2 ^ 40)))) : Int) : α) = pcf a i + sg * pcf b i) :
    ∀ n i r, r.size = i → evA u v (zipA f a b n i r) =
      evA u v r + S n (fun j => pcf a (i + j) * mon u v (i + j)) + sg * S n (fun j => pcf b (i + j) * mon u v (i + j)) := by
  intro n; induction n with
  | zero => intro i r _; simp only [zipA, S]; grind
  | succ n ih =>
    intro i r hr; simp only [zipA]
    rw [ih _ _ (by rw [Array.size_push, hr]), evA_push, hr, hf, S_head, S_head]
    rw [S_congr (g := fun j => pcf a (i + (j + 1)) * mon u v (i + (j + 1))) (fun j _ => by rw [show i + 1 + j = i + (j + 1) by omega])]
    rw [S_congr (f := fun j => pcf b (i + 1 + j) * mon u v (i + 1 + j)) (g := fun j => pcf b (i + (j + 1)) * mon u v (i + (j + 1))) (fun j _ => by rw [show i + 1 + j = i + (j + 1) by omega])]
    simp only [Nat.add_zero]; grind
theorem zip_sound (hu : Bd u 1) (hv : Bd v 1) (f : Int64 → Int64 → Int64) (sg : Int) (hsg : sg = 1 ∨ sg = -1)
    (hf : ∀ x y, (z x).natAbs < 2 ^ 61 → (z y).natAbs < 2 ^ 61 → z (f x y) = z x + sg * z y)
    {a b : F} {p q : α} (ha : En u v a p) (hb : En u v b q) (hs : b.s = a.s) : En u v (F.zip f a b) (p + (sg : α) * q) := by
  have hq : ∀ x e : α, Bd x e → Bd ((sg : α) * x) e := by
    intro x e h
    cases hsg with
    | inl h1 => rw [h1, Ring.intCast_one]; have : 1 * x = x := by grind
                rw [this]; exact h
    | inr h1 => rw [h1, Ring.intCast_neg, Ring.intCast_one]; have : -1 * x = -x := by grind
                rw [this]; exact h.neg
  unfold F.zip; split
  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    unfold En; simp only
    rw [zipA_sound f (sg : α) a.c b.c (by
      intro i; rw [hf _ _ (by have := pcf_nat a.c i (Nat.le_refl _); omega) (by have := pcf_nat b.c i (Nat.le_refl _); omega), Ring.intCast_add, Ring.intCast_mul]; rfl)
      _ _ _ (by rfl)]
    simp only [Nat.zero_add]
    rw [evA_pad a.c (Nat.le_max_left _ _), evA_pad b.c (Nat.le_max_right _ _)]
    have e0 : evA u v (Array.mkEmpty (max a.c.size b.c.size) : Array Nat) = (0:α) := rfl
    have := ha.add (hq _ _ hb)
    rw [hs] at this; rw [e0]
    have e1 : ∀ p A q B s P E G: α, p - P * A + s * (q - P * B) = p + s * q - P * (0 + A + s * B) ∧ P * E + P * G = P * (E + G) := by intros; constructor <;> grind
    rw [(e1 _ _ _ _ _ _ 0 0).1, (e1 0 0 0 0 0 _ _ _).2] at this
    have e2 := nc_add (α := α) a.e b.e
    unfold nc at e2; rw [e2]; exact this
  · apply pure_sound
    have := (sup_sound' hu hv ha).add (hq _ _ (sup_sound' hu hv hb))
    rw [hs] at this; refine this.mono ?_; rw [nc_add]; grind
theorem zadd {x y : Int64} (h : (z x).natAbs < 2 ^ 61) (k : (z y).natAbs < 2 ^ 61) : z (x + y) = z x + 1 * z y := by
  rw [z_add] <;> omega
theorem zsub {x y : Int64} (h : (z x).natAbs < 2 ^ 61) (k : (z y).natAbs < 2 ^ 61) : z (x - y) = z x + -1 * z y := by
  rw [z_sub] <;> omega
theorem one_c (x : α) : ((1:Int):α) * x = x := by rw [Ring.intCast_one]; grind
theorem neg_c (x : α) : ((-1:Int):α) * x = -x := by rw [Ring.intCast_neg, Ring.intCast_one]; grind
theorem neg_sound' (hu : Bd u 1) (hv : Bd v 1) {a : F} {p : α} (ha : En u v a p) : En u v a.neg (-p) := by
  have h0 : En u v (F.pure 0 a.s) (0:α) := pure_sound (by rw [nc_zero]; have : P a.s * (0:α) = 0 := by grind
                                                          rw [this]; exact Bd.zero)
  have := zip_sound hu hv (· - ·) (-1) (.inr rfl) (fun x y => zsub) h0 ha rfl
  rw [neg_c] at this; have e : 0 + -p = -p := by grind
  rw [e] at this; exact this
theorem add_sound' (hu : Bd u 1) (hv : Bd v 1) {a b : F} {p q : α} (ha : En u v a p) (hb : En u v b q) : En u v (a.add b) (p + q) := by
  unfold F.add; split
  · rename_i hz; rw [isZ_sound hb hz]; have : p + 0 = p := by grind
    rw [this]; exact ha
  split
  · rename_i hz; rw [isZ_sound ha hz]; have : 0 + q = q := by grind
    rw [this]; exact hb
  · have h1 := al_sound hu hv ha (F.scale a b); have h2 := al_sound hu hv hb (F.scale a b)
    have := zip_sound hu hv (· + ·) 1 (.inl rfl) (fun x y => zadd) h1.1 h2.1 (h2.2.trans h1.2.symm)
    rw [one_c] at this; exact this
theorem sub_sound' (hu : Bd u 1) (hv : Bd v 1) {a b : F} {p q : α} (ha : En u v a p) (hb : En u v b q) : En u v (a.sub b) (p - q) := by
  unfold F.sub; split
  · rename_i hz; rw [isZ_sound hb hz]; have : p - 0 = p := by grind
    rw [this]; exact ha
  split
  · rename_i hz; rw [isZ_sound ha hz]; have : 0 - q = -q := by grind
    rw [this]; exact neg_sound' hu hv hb
  · have h1 := al_sound hu hv ha (F.scale a b); have h2 := al_sound hu hv hb (F.scale a b)
    have := zip_sound hu hv (· - ·) (-1) (.inr rfl) (fun x y => zsub) h1.1 h2.1 (h2.2.trans h1.2.symm)
    rw [neg_c] at this; have e : p + -q = p - q := by grind
    rw [e] at this; exact this
theorem sc_sound (hu : Bd u 1) (hv : Bd v 1) {t : F} {f : α} (h : En u v t f) (k j : Int) : En u v (t.sc k j) (f * (k : α) * P j) := by
  unfold F.sc; split
  · rename_i h0; rw [h0, Ring.intCast_zero]; have : f * 0 * P j = 0 := by grind
    rw [this]; exact zero_sound
  split
  · rename_i h1; rw [h1, Ring.intCast_one]; unfold En; simp only
    have := Bd.scale h (Pn j)
    have e1 : ∀ A : α, P j * (P t.s * A) = P (t.s + j) * A := by intro A; rw [P_add]; grind
    rw [e1] at this; rw [← e1 (evA u v t.c)]
    have e2 : ∀ f p x : α, p * (f - x) = f * 1 * p - p * x := by intros; grind
    rw [e2] at this; exact this
  split
  · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have E := evZ_fac (α := α) (u := u) (v := v) t.c (fun x => dec x * Int64.ofInt k) (k : α) (by
      intro i hi
      have := natAbs_mul_lt (b := k) (amax_le t.c hi) hc.1
      rw [z_mul, z_ofInt hc.2, Ring.intCast_mul]
      · unfold cf; grind
      · rw [z_ofInt hc.2]; omega
      · rw [z_ofInt hc.2]; omega)
    apply pack_sound hu hv; unfold EnZ; rw [E, nc_mul]
    have := (Bd.scale h (Pn j)).mul (cast_abs (α := α) k)
    have e1 : ∀ A c p q: α, p * (f - q * A) * c = f * c * p - q * p * (c * A) := by intros; grind
    have e2 : ∀ A c p q: α, p * (q * A) * c = q * p * (A * c) := by intros; grind
    rw [e1, e2] at this; rw [P_add]; exact this
  · apply err_sound; have := (Bd.scale (sup_sound' hu hv h) (Pn j)).mul (cast_abs (α := α) k)
    rw [P_add, nc_mul]
    have e1 : ∀ c p : α, p * f * c = f * c * p := by intros; grind
    rw [e1] at this; refine this.mono ?_; unfold nc; grind
theorem mon_0 : mon u v 0 = 1 := by simp only [mon, idx]; rw [Semiring.pow_zero, Semiring.pow_zero]; grind
theorem mon_1 : mon u v 1 = u := by
  show u ^ 1 * v ^ 0 = u; rw [Semiring.pow_zero, Semiring.pow_one]; grind
theorem mon_2 : mon u v 2 = v := by
  show u ^ 0 * v ^ 1 = v; rw [Semiring.pow_zero, Semiring.pow_one]; grind
theorem nat_int (n : Int) (s : Int) : Bd ((n : α) * P s) (P s * nc n.natAbs) := by
  have := (cast_abs (α := α) n).scale (Pn s); rw [show (n : α) * P s = P s * (n:α) by grind]; exact this
theorem g1 (a : Nat) : (#[a] : Array Nat)[0]! = a := rfl
theorem g30 (a b c : Nat) : (#[a, b, c] : Array Nat)[0]! = a := rfl
theorem g31 (a b c : Nat) : (#[a, b, c] : Array Nat)[1]! = b := rfl
theorem g32 (a b c : Nat) : (#[a, b, c] : Array Nat)[2]! = c := rfl
theorem cst_sound' (n s : Int) : En u v (F.cst n s) ((n : α) * P s) := by
  unfold F.cst; split
  · rename_i hn; unfold En evA; simp only
    show Bd (_ - _ * S 1 _) _
    simp only [S]; unfold cf
    rw [g1, dec_enc, z_ofInt hn, mon_0]
    have e : (n : α) * P s - P s * (0 + (n:α) * 1) = 0 ∧ P s * (((0:Nat):Int):α) = 0 := by
      constructor
      · grind
      · rw [show (((0:Nat):Int):α) = 0 from Ring.intCast_zero]; grind
    rw [e.1, e.2]; exact Bd.zero
  · exact err_sound (nat_int n s)
theorem affu_sound (hu : Bd u 1) (n s : Int) : En u v (F.affu n s) (((n : α) + u) * P s) := by
  unfold F.affu; split
  · rename_i hn; unfold En evA; simp only
    show Bd (_ - _ * S 3 _) _
    simp only [S]; unfold cf
    rw [g30, g31, g32, dec_enc, dec_enc, dec_enc, z_ofInt hn, mon_0, mon_1, mon_2]
    rw [show ((z 1 : Int):α) = 1 from Ring.intCast_one, show ((z 0 : Int):α) = 0 from Ring.intCast_zero]
    have e : ((n : α) + u) * P s - P s * (0 + (n:α) * 1 + 1 * u + 0 * v) = 0 ∧ P s * (((0:Nat):Int):α) = 0 := by
      constructor
      · grind
      · rw [show (((0:Nat):Int):α) = 0 from Ring.intCast_zero]; grind
    rw [e.1, e.2]; exact Bd.zero
  · apply err_sound; have := (nat_int (α := α) n s).add (hu.scale (Pn s))
    rw [nc_add, nc_one]
    have e : (n:α) * P s + P s * u = ((n : α) + u) * P s := by grind
    rw [e] at this; exact this.mono (by grind)
theorem affv_sound (hv : Bd v 1) (n s : Int) : En u v (F.affv n s) (((n : α) + v) * P s) := by
  unfold F.affv; split
  · rename_i hn; unfold En evA; simp only
    show Bd (_ - _ * S 3 _) _
    simp only [S]; unfold cf
    rw [g30, g31, g32, dec_enc, dec_enc, dec_enc, z_ofInt hn, mon_0, mon_1, mon_2]
    rw [show ((z 1 : Int):α) = 1 from Ring.intCast_one, show ((z 0 : Int):α) = 0 from Ring.intCast_zero]
    have e : ((n : α) + v) * P s - P s * (0 + (n:α) * 1 + 0 * u + 1 * v) = 0 ∧ P s * (((0:Nat):Int):α) = 0 := by
      constructor
      · grind
      · rw [show (((0:Nat):Int):α) = 0 from Ring.intCast_zero]; grind
    rw [e.1, e.2]; exact Bd.zero
  · apply err_sound; have := (nat_int (α := α) n s).add (hv.scale (Pn s))
    rw [nc_add, nc_one]
    have e : (n:α) * P s + P s * v = ((n : α) + v) * P s := by grind
    rw [e] at this; exact this.mono (by grind)
theorem strip_eq (t : F) : En u v t.strip (P t.s * (evA u v t.c : α)) := by
  unfold En F.strip; simp only
  have e : P t.s * evA u v t.c - P t.s * evA u v t.c = (0:α) ∧ P t.s * (((0:Nat):Int):α) = 0 := by
    constructor
    · grind
    · rw [show (((0:Nat):Int):α) = 0 from Ring.intCast_zero]; grind
  rw [e.1, e.2]; exact Bd.zero
end
end Cert
