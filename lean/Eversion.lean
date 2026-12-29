/-
  Algebra steps of the surface-eversion write-up, checked in Lean 4 core (no Mathlib).
  Loops on a surface with g holes, mod 2, are modelled as V g = g handles, each a pair (a,b) of bits.
  NOTHING here is about actual surfaces. Geometry enters only as named hypotheses or in comments.
-/
namespace Eversion

/-! ## 1. Mod 2 loops, crossing form, twist patterns -/

abbrev H := Bool × Bool
@[reducible] def V : Nat → Type
  | 0 => Unit
  | g+1 => H × V g

def hadd (x y : H) : H := (x.1 ^^ y.1, x.2 ^^ y.2)
def hdot (x y : H) : Bool := (x.1 && y.2) ^^ (x.2 && y.1)
def add : (g : Nat) → V g → V g → V g
  | 0, _, _ => ()
  | g+1, x, y => (hadd x.1 y.1, add g x.2 y.2)
/-- mod 2 crossing number of two loops -/
def dot : (g : Nat) → V g → V g → Bool
  | 0, _, _ => false
  | g+1, x, y => hdot x.1 y.1 ^^ dot g x.2 y.2

/-- A twist pattern: Pinkall's rule q(x+y) = q(x) + q(y) + x·y (two-sided case, values mod 2). -/
def IsTwist (g : Nat) (q : V g → Bool) : Prop :=
  ∀ x y, q (add g x y) = ((q x ^^ q y) ^^ dot g x y)

/-- A relabelling as seen on mod 2 loops: additive, keeps crossing numbers, invertible. -/
structure IsRelabel (g : Nat) (φ : V g → V g) : Prop where
  add : ∀ x y, φ (add g x y) = Eversion.add g (φ x) (φ y)
  dot : ∀ x y, dot g (φ x) (φ y) = Eversion.dot g x y
  inv : ∃ ψ : V g → V g, (∀ x, ψ (φ x) = x) ∧ (∀ x, φ (ψ x) = x)

/-! ## 2. Turning the twist values over (q ↦ -q, values mod 4) -/

/-- With values in Z/4 (Pinkall's form for all surfaces): the pattern equals its negative
    exactly when every loop has self-crossing 0 mod 2, i.e. in the two-sided case. -/
theorem neg_same_iff {X : Type} (plus : X → X → X) (zero : X) (d : X → X → Bool)
    (Q : X → Fin 4) (dbl : ∀ x, plus x x = zero) (z : Q zero = 0)
    (rule : ∀ x y, Q (plus x y) = Q x + Q y + (if d x y then 2 else 0)) :
    (∀ x, -(Q x) = Q x) ↔ (∀ x, d x x = false) := by
  have key : ∀ (a : Fin 4) (b : Bool), 0 = a + a + (if b then 2 else 0) →
      ((-a = a) ↔ b = false) := by decide
  have each : ∀ x, (-(Q x) = Q x) ↔ d x x = false := fun x =>
    key (Q x) (d x x) (by have := rule x x; rw [dbl, z] at this; exact this)
  exact ⟨fun h x => (each x).1 (h x), fun h x => (each x).2 (h x)⟩

theorem dot_self : ∀ g x, dot g x x = false
  | 0, _ => rfl
  | g+1, ((a, b), x) => by
      simp only [dot, hdot, dot_self g x]; cases a <;> cases b <;> rfl

/-! ## 3. There are exactly 4^g twist patterns -/

def hq (v x : H) : Bool := ((v.1 && x.1) ^^ (v.2 && x.2)) ^^ (x.1 && x.2)
/-- the pattern with prescribed values on the 2g basic loops -/
def tw : (g : Nat) → V g → V g → Bool
  | 0, _, _ => false
  | g+1, v, x => hq v.1 x.1 ^^ tw g v.2 x.2
def zero : (g : Nat) → V g
  | 0 => ()
  | g+1 => ((false, false), zero g)

theorem hq_rule (v x y : H) : hq v (hadd x y) = ((hq v x ^^ hq v y) ^^ hdot x y) := by
  rcases v with ⟨a, b⟩; rcases x with ⟨c, d⟩; rcases y with ⟨e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
theorem xor4 (a b c d e f : Bool) :
    (((a ^^ b) ^^ c) ^^ ((d ^^ e) ^^ f)) = (((a ^^ d) ^^ (b ^^ e)) ^^ (c ^^ f)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
theorem tw_isTwist : ∀ g v, IsTwist g (tw g v)
  | 0, _ => fun _ _ => rfl
  | g+1, v => fun x y => by
      simp only [tw, add, dot, hq_rule, tw_isTwist g v.2 x.2 y.2]; exact xor4 ..

theorem add_zero : ∀ g x, add g x (zero g) = x
  | 0, _ => rfl
  | g+1, ((a, b), x) => by simp [add, zero, hadd, add_zero g x]
theorem zero_add : ∀ g x, add g (zero g) x = x
  | 0, _ => rfl
  | g+1, ((a, b), x) => by simp [add, zero, hadd, zero_add g x]
theorem dot_zero : ∀ g x, dot g x (zero g) = false
  | 0, _ => rfl
  | g+1, ((a, b), x) => by simp [dot, zero, hdot, dot_zero g x]
theorem zero_dot : ∀ g x, dot g (zero g) x = false
  | 0, _ => rfl
  | g+1, ((a, b), x) => by simp [dot, zero, hdot, zero_dot g x]
theorem twist_zero {g q} (h : IsTwist g q) : q (zero g) = false := by
  have := h (zero g) (zero g); rw [add_zero, dot_zero] at this
  cases hq : q (zero g) <;> simp [hq] at this ⊢

/-- values on the basic loops -/
def vals : (g : Nat) → (V g → Bool) → V g
  | 0, _ => ()
  | g+1, q => ((q ((true, false), zero g), q ((false, true), zero g)),
               vals g (fun x => q ((false, false), x)))

theorem twist_split {g q} (h : IsTwist (g+1) q) (a : H) (x : V g) :
    q (a, x) = (q (a, zero g) ^^ q ((false, false), x)) := by
  have := h (a, zero g) ((false, false), x)
  simp only [add, dot, zero_add, zero_dot] at this
  have e : hadd a (false, false) = a := by simp [hadd]
  have d : hdot a (false, false) = false := by simp [hdot]
  rw [e, d] at this; simpa using this
theorem twist_tail {g q} (h : IsTwist (g+1) q) : IsTwist g (fun x => q ((false, false), x)) := by
  intro x y
  have := h ((false, false), x) ((false, false), y)
  simpa [add, dot, hadd, hdot] using this
theorem twist_head {g q} (h : IsTwist (g+1) q) (a : H) :
    q (a, zero g) = hq (q ((true, false), zero g), q ((false, true), zero g)) a := by
  have z := twist_zero h
  have t := h ((true, false), zero g) ((false, true), zero g)
  simp only [add, dot, add_zero, dot_zero, hadd, hdot] at t
  rcases a with ⟨a, b⟩
  cases a <;> cases b <;> simp_all [hq, zero]

/-- a pattern is determined by its values on the basic loops -/
theorem twist_eq_tw : ∀ g q, IsTwist g q → q = tw g (vals g q)
  | 0, q, h => by funext x; exact twist_zero h
  | g+1, q, h => by
      funext ⟨a, x⟩
      have ih := congrFun (twist_eq_tw g _ (twist_tail h)) x
      rw [twist_split h, twist_head h]
      simp only [tw, vals]; rw [← ih]
theorem vals_tw : ∀ g v, vals g (tw g v) = v
  | 0, _ => rfl
  | g+1, ((a, b), v) => by
      have z : tw g v (zero g) = false := twist_zero (tw_isTwist g v)
      have e : (fun x => tw (g+1) ((a, b), v) ((false, false), x)) = tw g v := by
        funext x; simp [tw, hq]
      simp only [vals]; rw [e, vals_tw g v]; simp [tw, hq, z]

def all : (g : Nat) → List (V g)
  | 0 => [()]
  | g+1 => (all g).map (Prod.mk (false, false)) ++ ((all g).map (Prod.mk (false, true)) ++
           ((all g).map (Prod.mk (true, false)) ++ (all g).map (Prod.mk (true, true))))
theorem mem_all : ∀ g x, x ∈ all g
  | 0, _ => by simp [all]
  | g+1, ((a, b), x) => by
      have := mem_all g x
      cases a <;> cases b <;> simp [all, this]
theorem length_all : ∀ g, (all g).length = 4 ^ g
  | 0 => rfl
  | g+1 => by simp only [all, List.length_append, List.length_map, length_all g, Nat.pow_succ]; omega
theorem nodup_map {α β} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => by simp
  | a :: l, h => by
      rw [List.nodup_cons] at h
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun m => ?_, nodup_map hf h.2⟩
      obtain ⟨b, hb, e⟩ := List.mem_map.1 m
      exact h.1 (hf _ _ e ▸ hb)
theorem nodup_all : ∀ g, (all g).Nodup
  | 0 => by simp [all]
  | g+1 => by
      have m : ∀ a : H, ((all g).map (Prod.mk a)).Nodup := fun a =>
        nodup_map (fun _ _ e => (Prod.mk.inj e).2) (nodup_all g)
      simp only [all, List.nodup_append, m, true_and, List.mem_append, List.mem_map]
      grind

/-- MAIN COUNT: the twist patterns on g handles form a list without repeats of length 4^g = 2^(2g). -/
theorem count_twists (g : Nat) : ∃ L : List (V g → Bool),
    L.Nodup ∧ L.length = 4 ^ g ∧ ∀ q, q ∈ L ↔ IsTwist g q := by
  refine ⟨(all g).map (tw g), ?_, ?_, fun q => ?_⟩
  · exact nodup_map (fun a b e => by rw [← vals_tw g a, e, vals_tw]) (nodup_all g)
  · simp [length_all]
  · constructor
    · intro m; obtain ⟨v, _, e⟩ := List.mem_map.1 m; exact e ▸ tw_isTwist g v
    · intro h; exact List.mem_map.2 ⟨_, mem_all g _, (twist_eq_tw g q h).symm⟩

/-! ## 4. Arf type: relabelling keeps it, and it is the only thing kept -/

def arfV : (g : Nat) → V g → Bool
  | 0, _ => false
  | g+1, v => (v.1.1 && v.1.2) ^^ arfV g v.2
def arf (g : Nat) (q : V g → Bool) : Bool := arfV g (vals g q)

/-- number of loops with twist value `true`, for a pattern -/
def ones (g : Nat) (q : V g → Bool) : Nat := (all g).countP q
def zeros (g : Nat) (q : V g → Bool) : Nat := (all g).countP (fun x => !q x)
theorem ones_add_zeros (g q) : ones g q + zeros g q = 4 ^ g := by
  rw [← length_all g]; unfold ones zeros
  induction all g with
  | nil => rfl
  | cons a l ih => cases h : q a <;> simp [h] <;> omega

theorem gap (g : Nat) : ∀ v, if arfV g v then ones g (tw g v) = zeros g (tw g v) + 2 ^ g
    else zeros g (tw g v) = ones g (tw g v) + 2 ^ g := by
  induction g with
  | zero => intro v; simp [arfV, ones, zeros, all, tw]
  | succ g ih =>
    rintro ⟨⟨a, b⟩, v⟩
    have := ih v
    have c1 : ∀ c : H, (all g).countP ((tw (g+1) ((a, b), v)) ∘ Prod.mk c) =
        if hq (a, b) c then zeros g (tw g v) else ones g (tw g v) := by
      intro c; cases h : hq (a, b) c <;> simp [Function.comp_def, tw, h, ones, zeros]
    have c2 : ∀ c : H, (all g).countP ((fun x => !(tw (g+1) ((a, b), v) x)) ∘ Prod.mk c) =
        if hq (a, b) c then ones g (tw g v) else zeros g (tw g v) := by
      intro c; cases h : hq (a, b) c <;> simp [Function.comp_def, tw, h, ones, zeros]
    have o : ones (g+1) (tw (g+1) ((a, b), v)) =
        (if hq (a, b) (false, false) then zeros g (tw g v) else ones g (tw g v)) + ((if hq (a, b) (false, true) then zeros g (tw g v) else ones g (tw g v)) + ((if hq (a, b) (true, false) then zeros g (tw g v) else ones g (tw g v)) + (if hq (a, b) (true, true) then zeros g (tw g v) else ones g (tw g v)))) := by
      rw [ones]; simp only [all, List.countP_append, List.countP_map, c1]
    have z : zeros (g+1) (tw (g+1) ((a, b), v)) =
        (if hq (a, b) (false, false) then ones g (tw g v) else zeros g (tw g v)) + ((if hq (a, b) (false, true) then ones g (tw g v) else zeros g (tw g v)) + ((if hq (a, b) (true, false) then ones g (tw g v) else zeros g (tw g v)) + (if hq (a, b) (true, true) then ones g (tw g v) else zeros g (tw g v)))) := by
      rw [zeros]; simp only [all, List.countP_append, List.countP_map, c2]
    rw [o, z]
    have p : 2 ^ (g+1) = 2 * 2 ^ g := by rw [Nat.pow_succ]; omega
    rw [p]
    cases a <;> cases b <;> cases h : arfV g v <;> simp [h, arfV, hq] at this ⊢ <;> omega

theorem relabel_perm {g φ} (h : IsRelabel g φ) : List.Perm ((all g).map φ) (all g) := by
  obtain ⟨ψ, l, r⟩ := h.inv
  refine (List.perm_ext_iff_of_nodup (nodup_map (fun a b e => by rw [← l a, e, l]) (nodup_all g))
    (nodup_all g)).2 fun x => ⟨fun _ => mem_all g x, fun _ => ?_⟩
  exact List.mem_map.2 ⟨ψ x, mem_all g _, r x⟩
theorem ones_relabel {g φ} (h : IsRelabel g φ) (q) : ones g (fun x => q (φ x)) = ones g q := by
  unfold ones; rw [← (relabel_perm h).countP_eq q, List.countP_map]; rfl

theorem twist_relabel {g φ q} (h : IsRelabel g φ) (hq : IsTwist g q) :
    IsTwist g (fun x => q (φ x)) := by
  intro x y; simp only [h.add, hq (φ x) (φ y), h.dot]

/-- RELABELLING KEEPS THE ARF TYPE. -/
theorem arf_relabel {g φ q} (h : IsRelabel g φ) (hq : IsTwist g q) :
    arf g (fun x => q (φ x)) = arf g q := by
  have e := ones_relabel h q
  have a := gap g (vals g q); rw [← twist_eq_tw g q hq] at a
  have b := gap g (vals g fun x => q (φ x)); rw [← twist_eq_tw g _ (twist_relabel h hq)] at b
  have s := ones_add_zeros g q
  have t := ones_add_zeros g fun x => q (φ x)
  have pos : 0 < 2 ^ g := Nat.two_pow_pos g
  unfold arf
  cases ha : arfV g (vals g q) <;> cases hb : arfV g (vals g fun x => q (φ x)) <;>
    simp only [ha, hb, ite_true, ite_false, Bool.false_eq_true] at a b ⊢ <;> omega

/-- `Same v w`: some relabelling carries pattern `tw v` to `tw w`. -/
def Same (g : Nat) (v w : V g) : Prop :=
  ∃ φ, IsRelabel g φ ∧ ∀ x, tw g v (φ x) = tw g w x
theorem Same.refl {g} (v) : Same g v v :=
  ⟨id, ⟨fun _ _ => rfl, fun _ _ => rfl, id, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
theorem relabel_comp {g φ χ} (h : IsRelabel g φ) (k : IsRelabel g χ) :
    IsRelabel g (fun x => φ (χ x)) := by
  obtain ⟨ψ, l, r⟩ := h.inv; obtain ⟨ω, l', r'⟩ := k.inv
  exact ⟨fun x y => by simp only [k.add, h.add], fun x y => by simp only [h.dot, k.dot],
    fun x => ω (ψ x), fun x => by simp only [l, l'], fun x => by simp only [r', r]⟩
theorem relabel_inv {g φ} (h : IsRelabel g φ) :
    ∃ ψ, IsRelabel g ψ ∧ (∀ x, ψ (φ x) = x) ∧ ∀ x, φ (ψ x) = x := by
  obtain ⟨ψ, l, r⟩ := h.inv
  refine ⟨ψ, ⟨fun x y => ?_, fun x y => ?_, φ, r, l⟩, l, r⟩
  · rw [← l (add g (ψ x) (ψ y)), h.add, r, r]
  · rw [← h.dot, r, r]
theorem Same.trans {g u v w} : Same g u v → Same g v w → Same g u w := by
  rintro ⟨φ, h, e⟩ ⟨χ, k, f⟩
  exact ⟨_, relabel_comp h k, fun x => by rw [e, f]⟩
theorem Same.symm {g v w} : Same g v w → Same g w v := by
  rintro ⟨φ, h, e⟩; obtain ⟨ψ, k, _, r⟩ := relabel_inv h
  exact ⟨ψ, k, fun x => by rw [← e, r]⟩

theorem Same.tail {g} (a : H) {v w} : Same g v w → Same (g+1) (a, v) (a, w) := by
  rintro ⟨φ, h, e⟩; obtain ⟨ψ, l, r⟩ := h.inv
  exact ⟨fun x => (x.1, φ x.2),
    ⟨fun x y => by simp only [add, h.add], fun x y => by simp only [dot, h.dot],
     fun x => (x.1, ψ x.2), fun x => by simp only [l], fun x => by simp only [r]⟩,
    fun x => by simp only [tw, e]⟩

/-- one-handle moves -/
theorem Same.head {g} (f k : H → H) (a b : H) (v : V g)
    (h1 : ∀ x y, f (hadd x y) = hadd (f x) (f y)) (h2 : ∀ x y, hdot (f x) (f y) = hdot x y)
    (h3 : ∀ x, k (f x) = x) (h4 : ∀ x, f (k x) = x) (h5 : ∀ x, hq a (f x) = hq b x) :
    Same (g+1) (a, v) (b, v) :=
  ⟨fun x => (f x.1, x.2),
    ⟨fun x y => by simp only [add, h1], fun x y => by simp only [dot, h2],
     fun x => (k x.1, x.2), fun x => by simp only [h3], fun x => by simp only [h4]⟩,
    fun x => by simp only [tw, h5]⟩

local macro "bits" : tactic => `(tactic| (
  intro x; rcases x with ⟨a, b⟩
  first
  | (intro y; rcases y with ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl)
  | (cases a <;> cases b <;> rfl)))

theorem head_nf {g} (a : H) (v : V g) :
    Same (g+1) (a, v) (((a.1 && a.2), (a.1 && a.2)), v) := by
  rcases a with ⟨a, b⟩
  cases a <;> cases b
  · exact Same.refl _
  · -- values (0,1): use a ↦ a, b ↦ a+b
    exact Same.head (fun x => (x.1 ^^ x.2, x.2)) (fun x => (x.1 ^^ x.2, x.2)) _ _ v
      (by bits) (by bits) (by bits) (by bits) (by bits)
  · exact Same.head (fun x => (x.1, x.1 ^^ x.2)) (fun x => (x.1, x.1 ^^ x.2)) _ _ v
      (by bits) (by bits) (by bits) (by bits) (by bits)
  · exact Same.refl _

/-- two-handle moves -/
theorem Same.two {g} (f k : H × H → H × H) (a b : H × H) (v : V g)
    (h1 : ∀ x y : H × H, f (hadd x.1 y.1, hadd x.2 y.2) =
      (hadd (f x).1 (f y).1, hadd (f x).2 (f y).2))
    (h2 : ∀ x y : H × H, (hdot (f x).1 (f y).1 ^^ hdot (f x).2 (f y).2) =
      (hdot x.1 y.1 ^^ hdot x.2 y.2))
    (h3 : ∀ x, k (f x) = x) (h4 : ∀ x, f (k x) = x)
    (h5 : ∀ x : H × H, (hq a.1 (f x).1 ^^ hq a.2 (f x).2) = (hq b.1 x.1 ^^ hq b.2 x.2)) :
    Same (g+2) (a.1, a.2, v) (b.1, b.2, v) :=
  ⟨fun x => ((f (x.1, x.2.1)).1, (f (x.1, x.2.1)).2, x.2.2),
    ⟨fun x y => by
        have := h1 (x.1, x.2.1) (y.1, y.2.1)
        simp only [add] at this ⊢; rw [this],
     fun x y => by
        have := h2 (x.1, x.2.1) (y.1, y.2.1)
        simp only [dot, ← Bool.xor_assoc] at this ⊢; rw [this],
     fun x => ((k (x.1, x.2.1)).1, (k (x.1, x.2.1)).2, x.2.2),
     fun x => by simp only [h3], fun x => by simp only [h4]⟩,
    fun x => by
      have := h5 (x.1, x.2.1)
      simp only [tw, ← Bool.xor_assoc] at this ⊢; rw [this]⟩

def swap2 (x : H × H) : H × H := (x.2, x.1)
def mix (x : H × H) : H × H :=
  (((x.1.1 ^^ x.2.1) ^^ x.2.2, (x.1.2 ^^ x.2.1) ^^ x.2.2),
   ((x.1.1 ^^ x.1.2) ^^ x.2.2, x.2.1 ^^ x.2.2))
def unmix (y : H × H) : H × H :=
  ((y.1.1 ^^ y.2.2, y.1.2 ^^ y.2.2),
   (((y.2.2 ^^ y.1.1) ^^ y.1.2) ^^ y.2.1, (y.1.1 ^^ y.1.2) ^^ y.2.1))

local macro "bits4" : tactic => `(tactic| (
  intro x; rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  first
  | (intro y; rcases y with ⟨⟨e, f⟩, ⟨i, j⟩⟩
     cases a <;> cases b <;> cases c <;> cases d <;>
       cases e <;> cases f <;> cases i <;> cases j <;> rfl)
  | (cases a <;> cases b <;> cases c <;> cases d <;> rfl)))

theorem merge {g} (a b : Bool) (v : V g) :
    Same (g+2) ((a, a), (b, b), v) ((a ^^ b, a ^^ b), (false, false), v) := by
  cases b
  · cases a <;> exact Same.refl _
  · cases a
    · exact Same.two swap2 swap2 ((false, false), (true, true)) ((true, true), (false, false)) v
        (by bits4) (by bits4) (by bits4) (by bits4) (by bits4)
    · exact Same.two mix unmix ((true, true), (true, true)) ((false, false), (false, false)) v
        (by bits4) (by bits4) (by bits4) (by bits4) (by bits4)

def nf : (g : Nat) → Bool → V g
  | 0, _ => ()
  | g+1, a => ((a, a), zero g)

theorem same_nf : ∀ g v, Same g v (nf g (arfV g v))
  | 0, _ => Same.refl _
  | 1, (a, ()) => by
      have := head_nf (g := 0) a ()
      simpa [arfV, nf, zero] using this
  | g+2, (a, v) => by
      refine ((same_nf (g+1) v).tail a).trans ((head_nf a _).trans ?_)
      exact merge _ _ _

/-- PATTERNS WITH THE SAME ARF TYPE DIFFER BY A RELABELLING. -/
theorem same_of_arf {g q q'} (h : IsTwist g q) (h' : IsTwist g q') (e : arf g q = arf g q') :
    ∃ φ, IsRelabel g φ ∧ ∀ x, q (φ x) = q' x := by
  have s : Same g (vals g q) (vals g q') := by
    have a := same_nf g (vals g q); have b := same_nf g (vals g q')
    unfold arf at e; rw [e] at a; exact a.trans b.symm
  unfold Same at s; rwa [← twist_eq_tw g q h, ← twist_eq_tw g q' h'] at s

/-- UP TO RELABELLING: exactly 2 classes when there is at least one hole. -/
theorem two_classes (g : Nat) : ∃ q₀ q₁, IsTwist (g+1) q₀ ∧ IsTwist (g+1) q₁ ∧
    (¬ ∃ φ, IsRelabel (g+1) φ ∧ ∀ x, q₀ (φ x) = q₁ x) ∧
    ∀ q, IsTwist (g+1) q → (∃ φ, IsRelabel (g+1) φ ∧ ∀ x, q (φ x) = q₀ x) ∨
                           (∃ φ, IsRelabel (g+1) φ ∧ ∀ x, q (φ x) = q₁ x) := by
  have z : ∀ g, arfV g (zero g) = false := by
    intro g; induction g with
    | zero => rfl
    | succ g ih => simp [arfV, zero, ih]
  have ar : ∀ b, arf (g+1) (tw (g+1) (nf (g+1) b)) = b := by
    intro b; unfold arf; rw [vals_tw]; simp [nf, arfV, z]
  refine ⟨_, _, tw_isTwist _ (nf (g+1) false), tw_isTwist _ (nf (g+1) true), ?_, ?_⟩
  · rintro ⟨φ, h, e⟩
    have := arf_relabel h (tw_isTwist _ (nf (g+1) false))
    rw [funext e, ar, ar] at this; cases this
  · intro q h
    cases hb : arf (g+1) q
    · exact .inl (same_of_arf h (tw_isTwist _ _) (by rw [hb, ar]))
    · exact .inr (same_of_arf h (tw_isTwist _ _) (by rw [hb, ar]))
/-- and exactly 1 for the sphere. -/
theorem one_class_sphere (q q' : V 0 → Bool) (h : IsTwist 0 q) (h' : IsTwist 0 q') : q = q' := (twist_eq_tw 0 q h).trans (twist_eq_tw 0 q' h').symm

/-- the first basic loop on every handle has twist value 0 -/
def halfZero : (g : Nat) → V g → Prop
  | 0, _ => True
  | g+1, v => v.1.1 = false ∧ halfZero g v.2
/-- If one basic loop on every handle is untwisted, the Arf type is 0
    (the geometric input for surfaces that do not cross themselves is NOT proved here). -/
theorem arf_zero_of_half : ∀ g v, halfZero g v → arfV g v = false
  | 0, _, _ => rfl
  | g+1, v, hv => by simp [arfV, hv.1, arf_zero_of_half g v.2 hv.2]

/-! ## 5. The unscrambling step -/

/-- Any scrambling σ can be undone by a relabelling τ. (τ is just σ⁻¹, so Arf is not even needed.) -/
theorem unscramble {g σ} (h : IsRelabel g σ) (q : V g → Bool) :
    ∃ τ, IsRelabel g τ ∧ ∀ x, q (σ (τ x)) = q x := by
  obtain ⟨τ, k, _, r⟩ := relabel_inv h; exact ⟨τ, k, fun x => by rw [r]⟩

/-- Integer picture of one handle: (a,b) ↦ (a,-b) and (a,b) ↦ (b,a) both reverse crossing
    signs (so they swap sides); mod 2 the first is the identity. -/
def idot (x y : Int × Int) : Int := x.1 * y.2 - x.2 * y.1
theorem mirror_reverses (x y : Int × Int) : idot (x.1, -x.2) (y.1, -y.2) = -idot x y := by
  unfold idot; grind
theorem swap_reverses (x y : Int × Int) : idot (x.2, x.1) (y.2, y.1) = -idot x y := by
  unfold idot; grind
theorem mirror_mod2 (b : Int) : (-b) % 2 = b % 2 := by omega

/-! ## 6. Parity table (Nowik's rule is an ASSUMPTION; only its arithmetic is checked) -/

instance decV : (g : Nat) → DecidableEq (V g)
  | 0 => fun _ _ => isTrue rfl
  | g+1 => have := decV g; inferInstanceAs (DecidableEq (H × V g))
/-- number of loops fixed by φ, i.e. the size of the kernel of φ - Id -/
def fixed (g : Nat) (φ : V g → V g) : Nat := (all g).countP (fun x => φ x = x)
/-- rank(φ - Id) = r over F₂, stated through the kernel size: 2^(2g) = |kernel| · 2^r -/
def RankSubId (g : Nat) (φ : V g → V g) (r : Nat) : Prop := fixed g φ * 2 ^ r = 4 ^ g
theorem rank_unique {g φ r s} (h : RankSubId g φ r) (k : RankSubId g φ s) : r = s := by
  unfold RankSubId at h k
  have p : 0 < fixed g φ := Nat.pos_of_ne_zero fun z => by
    rw [z] at h; have := Nat.pow_pos (n := g) (show 0 < 4 by decide); omega
  exact (Nat.pow_right_inj (by decide)).1 (Nat.eq_of_mul_eq_mul_left p (h.trans k.symm))

/-- Nowik's parity for a side-swapping relabelling: 1 = odd (forced), 0 = even (not forced). -/
def nowik (g r : Nat) : Nat := (r + (g + 1)) % 2

theorem rank_id (g) : RankSubId g id 0 := by
  have : fixed g id = (all g).length := by
    unfold fixed; rw [List.countP_eq_length]; intro a _; simp
  unfold RankSubId; rw [this, length_all]; omega

/-- swap the two loops of the first handle, leave the others alone -/
def swap1 (g : Nat) (x : V (g+1)) : V (g+1) := ((x.1.2, x.1.1), x.2)
theorem swap1_relabel (g) : IsRelabel (g+1) (swap1 g) := by
  refine ⟨fun _ _ => rfl, fun x y => ?_, swap1 g, fun _ => rfl, fun _ => rfl⟩
  rcases x with ⟨⟨a, b⟩, x⟩; rcases y with ⟨⟨c, d⟩, y⟩
  simp only [dot, swap1, hdot]
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
/-- the swap keeps every pattern whose first handle has equal values, e.g. the standard one -/
theorem swap1_keeps (g a v x) : tw (g+1) ((a, a), v) (swap1 g x) = tw (g+1) ((a, a), v) x := by
  rcases x with ⟨⟨c, d⟩, x⟩
  cases a <;> cases c <;> cases d <;> rfl
theorem rank_swap (g) : RankSubId (g+1) (swap1 g) 1 := by
  have c : ∀ b : H, (all g).countP ((fun x => decide (swap1 g x = x)) ∘ Prod.mk b) =
      if b.1 = b.2 then 4 ^ g else 0 := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> simp [Function.comp_def, swap1, length_all]
  unfold RankSubId fixed
  simp only [all, List.countP_append, List.countP_map, c, Nat.pow_succ]; simp; omega

theorem table_sphere : nowik 0 0 = 1 := rfl
/-- mirror-style flips: forced exactly for an even number of holes -/
theorem table_mirror (g) : nowik g 0 = 1 ↔ g % 2 = 0 := by unfold nowik; omega
/-- one-handle swap flips: forced exactly for an odd number of holes -/
theorem table_swap (g) : nowik (g+1) 1 = 1 ↔ (g+1) % 2 = 1 := by unfold nowik; omega
/-- so with at least one hole both parities occur, among relabellings that keep the pattern -/
theorem both_parities (g) : ∀ p, p < 2 → ∃ φ r, IsRelabel (g+1) φ ∧
    (∀ x, tw (g+1) (zero (g+1)) (φ x) = tw (g+1) (zero (g+1)) x) ∧
    RankSubId (g+1) φ r ∧ nowik (g+1) r = p := by
  intro p hp
  have hid : IsRelabel (g+1) id := ⟨fun _ _ => rfl, fun _ _ => rfl, id, fun _ => rfl, fun _ => rfl⟩
  by_cases h : nowik (g+1) 0 = p
  · exact ⟨id, 0, hid, fun _ => rfl, rank_id _, h⟩
  · exact ⟨swap1 g, 1, swap1_relabel g, swap1_keeps g false (zero g), rank_swap g,
      by unfold nowik at *; omega⟩

/-- For the donut the table is complete: the only relabellings keeping the standard pattern
    are "leave alone" and "swap". -/
theorem torus_only_two (φ : V 1 → V 1) (h : IsRelabel 1 φ)
    (k : ∀ x, tw 1 (zero 1) (φ x) = tw 1 (zero 1) x) : φ = id ∨ φ = swap1 0 := by
  have z : φ ((false, false), ()) = ((false, false), ()) := by
    have := h.add ((false, false), ()) ((false, false), ())
    rcases hz : φ ((false, false), ()) with ⟨⟨a, b⟩, ⟨⟩⟩
    simp only [add, hadd] at this; simp only [Bool.xor_self] at this
    rw [hz] at this; simpa using this
  have s : φ ((true, true), ()) = _ := h.add ((true, false), ()) ((false, true), ())
  have d := h.dot ((true, false), ()) ((false, true), ())
  have ka := k ((true, false), ()); have kb := k ((false, true), ())
  rcases ha : φ ((true, false), ()) with ⟨⟨a, b⟩, ⟨⟩⟩
  rcases hb : φ ((false, true), ()) with ⟨⟨c, e⟩, ⟨⟩⟩
  rw [ha, hb] at s d; rw [ha] at ka; rw [hb] at kb
  cases a <;> cases b <;> cases c <;> cases e <;>
    simp [tw, hq, zero, dot, hdot] at ka kb d <;>
    first
    | (left; funext ⟨⟨x, y⟩, ⟨⟩⟩; cases x <;> cases y <;> simp [ha, hb, z, s, add, hadd]; done)
    | (right; funext ⟨⟨x, y⟩, ⟨⟩⟩; cases x <;> cases y <;>
        simp [ha, hb, z, s, add, hadd, swap1]; done)

/-! ## 7. The cost floor, as pure bookkeeping on top of quoted theorems -/

/-- `cost k` stands for k·4π, `W t` for bending energy at time t, `sheets t k` for "k sheets meet
    at a point at time t". Li–Yau and Nowik (with Max–Banchoff inside it) are HYPOTHESES. -/
theorem floor_of_odd {Time E : Type} (le : E → E → Prop) (cost : Nat → E) (W : Time → E)
    (sheets : Time → Nat → Prop) (quads g r : Nat)
    (liYau : ∀ t k, sheets t k → le (cost k) (W t))
    (nowikRule : quads % 2 = nowik g r)
    (quadsAreReal : 0 < quads → ∃ t, sheets t 4)
    (odd : nowik g r = 1) : ∃ t, le (cost 4) (W t) := by
  obtain ⟨t, h⟩ := quadsAreReal (by omega); exact ⟨t, liYau t 4 h⟩

/-! ## 8. The quaternion slide (second proof), over any commutative ring, e.g. the reals -/
section Quat
variable {R : Type} [Lean.Grind.CommRing R]
structure Q (R : Type) where (w x y z : R)
def Q.mul (a b : Q R) : Q R :=
  ⟨a.w*b.w - a.x*b.x - a.y*b.y - a.z*b.z, a.w*b.x + a.x*b.w + a.y*b.z - a.z*b.y,
   a.w*b.y - a.x*b.z + a.y*b.w + a.z*b.x, a.w*b.z + a.x*b.y - a.y*b.x + a.z*b.w⟩
def Q.conj (a : Q R) : Q R := ⟨a.w, -a.x, -a.y, -a.z⟩
def Q.normSq (a : Q R) : R := a.w*a.w + a.x*a.x + a.y*a.y + a.z*a.z
/-- c·a + s·b -/
def Q.comb (c : R) (a : Q R) (s : R) (b : Q R) : Q R :=
  ⟨c*a.w + s*b.w, c*a.x + s*b.x, c*a.y + s*b.y, c*a.z + s*b.z⟩
def vec (x y z : R) : Q R := ⟨0, x, y, z⟩

/-- Mirror with unit normal e, on a vector v: v - 2(v·e)e = e v e. -/
theorem mirror_quat (e₁ e₂ e₃ v₁ v₂ v₃ : R) (he : e₁*e₁ + e₂*e₂ + e₃*e₃ = 1) :
    ((vec e₁ e₂ e₃).mul (vec v₁ v₂ v₃)).mul (vec e₁ e₂ e₃) =
    vec (v₁ - 2*(v₁*e₁+v₂*e₂+v₃*e₃)*e₁) (v₂ - 2*(v₁*e₁+v₂*e₂+v₃*e₃)*e₂)
        (v₃ - 2*(v₁*e₁+v₂*e₂+v₃*e₃)*e₃) := by
  simp only [Q.mul, vec, Q.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- On vectors tangent to the surface (v·n = 0) the mirror equals the rotation by e·n. -/
theorem mirror_eq_rotation (e₁ e₂ e₃ n₁ n₂ n₃ v₁ v₂ v₃ : R)
    (hn : n₁*n₁ + n₂*n₂ + n₃*n₃ = 1) (tangent : v₁*n₁ + v₂*n₂ + v₃*n₃ = 0) :
    let e := vec e₁ e₂ e₃; let n := vec n₁ n₂ n₃; let v := vec v₁ v₂ v₃
    ((e.mul n).mul v).mul (e.mul n).conj = (e.mul v).mul e := by
  have flip : ((vec n₁ n₂ n₃).mul (vec v₁ v₂ v₃)).mul (vec n₁ n₂ n₃).conj
      = vec (-v₁) (-v₂) (-v₃) := by
    simp only [Q.mul, Q.conj, vec, Q.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  have assoc : (((vec e₁ e₂ e₃).mul (vec n₁ n₂ n₃)).mul (vec v₁ v₂ v₃)).mul
      ((vec e₁ e₂ e₃).mul (vec n₁ n₂ n₃)).conj =
      ((vec e₁ e₂ e₃).mul (((vec n₁ n₂ n₃).mul (vec v₁ v₂ v₃)).mul (vec n₁ n₂ n₃).conj)).mul
        (vec e₁ e₂ e₃).conj := by
    simp only [Q.mul, Q.conj, vec, Q.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  intro e n v
  show _ = _
  rw [assoc, flip]
  simp only [e, v, Q.mul, Q.conj, vec, Q.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- First slide q_s = cos s (e·n) + sin s e stays on the unit 3-sphere. -/
theorem slide1_unit (e₁ e₂ e₃ n₁ n₂ n₃ c s : R) (he : e₁*e₁ + e₂*e₂ + e₃*e₃ = 1)
    (hn : n₁*n₁ + n₂*n₂ + n₃*n₃ = 1) (hcs : c*c + s*s = 1) :
    (Q.comb c ((vec e₁ e₂ e₃).mul (vec n₁ n₂ n₃)) s (vec e₁ e₂ e₃)).normSq = 1 := by
  have expand : (Q.comb c ((vec e₁ e₂ e₃).mul (vec n₁ n₂ n₃)) s (vec e₁ e₂ e₃)).normSq =
      c*c*((e₁*e₁ + e₂*e₂ + e₃*e₃)*(n₁*n₁ + n₂*n₂ + n₃*n₃)) + s*s*(e₁*e₁ + e₂*e₂ + e₃*e₃) := by
    simp only [Q.normSq, Q.comb, Q.mul, vec]; grind
  rw [expand, he, hn]; grind
/-- Second slide p_u = cos u e + sin u stays on the unit 3-sphere. -/
theorem slide2_unit (e₁ e₂ e₃ c s : R) (he : e₁*e₁ + e₂*e₂ + e₃*e₃ = 1) (hcs : c*c + s*s = 1) :
    (Q.comb c (vec e₁ e₂ e₃) s ⟨1, 0, 0, 0⟩).normSq = 1 := by
  have expand : (Q.comb c (vec e₁ e₂ e₃) s ⟨1, 0, 0, 0⟩).normSq =
      c*c*(e₁*e₁ + e₂*e₂ + e₃*e₃) + s*s := by
    simp only [Q.normSq, Q.comb, vec]; grind
  rw [expand, he]; grind
/-- Ends match: (cos,sin) = (1,0) gives the start, (0,1) the end, so e·n → e → 1. -/
theorem slide_ends (a b : Q R) : Q.comb 1 a 0 b = a ∧ Q.comb 0 a 1 b = b := by
  cases a; cases b; simp only [Q.comb, Q.mk.injEq]; grind
end Quat

end Eversion

/-! ## Axioms used by each headline result -/
#print axioms Eversion.neg_same_iff
#print axioms Eversion.dot_self
#print axioms Eversion.count_twists
#print axioms Eversion.arf_relabel
#print axioms Eversion.same_of_arf
#print axioms Eversion.two_classes
#print axioms Eversion.one_class_sphere
#print axioms Eversion.arf_zero_of_half
#print axioms Eversion.unscramble
#print axioms Eversion.mirror_reverses
#print axioms Eversion.swap_reverses
#print axioms Eversion.mirror_mod2
#print axioms Eversion.rank_unique
#print axioms Eversion.rank_id
#print axioms Eversion.swap1_relabel
#print axioms Eversion.swap1_keeps
#print axioms Eversion.rank_swap
#print axioms Eversion.table_sphere
#print axioms Eversion.table_mirror
#print axioms Eversion.table_swap
#print axioms Eversion.both_parities
#print axioms Eversion.torus_only_two
#print axioms Eversion.floor_of_odd
#print axioms Eversion.mirror_quat
#print axioms Eversion.mirror_eq_rotation
#print axioms Eversion.slide1_unit
#print axioms Eversion.slide2_unit
#print axioms Eversion.slide_ends
