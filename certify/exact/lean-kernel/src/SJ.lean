/- The jets of Fast.lean, evaluated exactly, are the values and derivatives of the surface of Spec.lean. -/
import HD
import GL
open Lean Lean.Grind Std Spec
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α]
attribute [local instance] arA

theorem sc_eq (x : α) (k j : Int) : (Ar.sc x k j : α) = @HMul.hMul α α α instHMul (@HMul.hMul α α α instHMul x (k : α)) (P j) := rfl
section noar
attribute [-instance] arA
theorem P1 : (P 1 : α) = 1 / 2 := by
  have := P_mul_pow (α := α) 1; rw [show ((1:Nat):Int) = 1 from rfl] at this; grind
theorem P2 : (P 2 : α) = 1 / 4 := by
  have := P_mul_pow (α := α) 2; rw [show ((2:Nat):Int) = 2 from rfl] at this; grind
theorem P3 : (P 3 : α) = 1 / 8 := by
  have := P_mul_pow (α := α) 3; rw [show ((3:Nat):Int) = 3 from rfl] at this; grind
theorem P16 : (P 16 : α) = 1 / 65536 := by
  have := P_mul_pow (α := α) 16; rw [show ((16:Nat):Int) = 16 from rfl] at this; grind
theorem c2 : ((2:Int):α) = 2 := Ring.intCast_ofNat 2
theorem c1' : ((1:Int):α) = 1 := Ring.intCast_one
end noar

/-- j is a jet: its entries are the derivatives of its first entry -/
structure JD (j : α → α → J α) (x y : α) : Prop where
  dx : HasD (fun t => (j t y).v) (j x y).x x
  dy : HasD (fun t => (j x t).v) (j x y).y y
  dxx : HasD (fun t => (j t y).x) (j x y).xx x
  dxy : HasD (fun t => (j x t).x) (j x y).xy y
  dyy : HasD (fun t => (j x t).y) (j x y).yy y
section
variable {j k : α → α → J α} {x y : α}
theorem JD.add (h : JD j x y) (h' : JD k x y) : JD (fun x y => j x y + k x y) x y :=
  ⟨h.dx.add h'.dx, h.dy.add h'.dy, h.dxx.add h'.dxx, h.dxy.add h'.dxy, h.dyy.add h'.dyy⟩
theorem JD.neg (h : JD j x y) : JD (fun x y => -j x y) x y := ⟨h.dx.neg, h.dy.neg, h.dxx.neg, h.dxy.neg, h.dyy.neg⟩
theorem JD.sub (h : JD j x y) (h' : JD k x y) : JD (fun x y => j x y - k x y) x y :=
  ⟨h.dx.sub h'.dx, h.dy.sub h'.dy, h.dxx.sub h'.dxx, h.dxy.sub h'.dxy, h.dyy.sub h'.dyy⟩
theorem JD.cst (c : α) : JD (fun _ _ => J.cst c) x y := by
  have e : (zr : α) = 0 := by show ((0:Int):α) * P 0 = 0; rw [Ring.intCast_zero]; grind
  have h : ∀ (c x : α), HasD (fun _ => c) zr x := fun c x => by rw [e]; exact HasD.cst c x
  exact ⟨h _ _, h _ _, h _ _, h _ _, h _ _⟩
end
section noar2
attribute [-instance] arA
theorem mulr {f : α → α} {a x : α} (c : α) (h : HasD f a x) : HasD (fun t => f t * c) (a * c) x :=
  (h.smul c).congr (fun _ => by grind) (by grind)
theorem m_xx {av ax bv bx : α → α} {axx bxx t : α} (h1 : HasD av (ax t) t) (h2 : HasD ax axx t) (k1 : HasD bv (bx t) t) (k2 : HasD bx bxx t) :
    HasD (fun s => ax s * bv s + av s * bx s) (axx * bv t + (ax t * ((2:Int):α) * P 0) * bx t + av t * bxx) t :=
  ((h2.mul k1).add (h1.mul k2)).congr (fun _ => rfl) (by rw [P_zero, c2]; grind)
theorem m_xy {av ax bv bx : α → α} {ay by' axy bxy t : α} (h1 : HasD av ay t) (h2 : HasD ax axy t) (k1 : HasD bv by' t) (k2 : HasD bx bxy t) :
    HasD (fun s => ax s * bv s + av s * bx s) (axy * bv t + ax t * by' + ay * bx t + av t * bxy) t :=
  ((h2.mul k1).add (h1.mul k2)).congr (fun _ => rfl) (by grind)
theorem d_x {av cv : α → α} {a' c' t : α} (h : HasD av a' t) (k : HasD cv c' t) (hc : cv t ≠ 0) :
    HasD (fun s => av s * (cv s)⁻¹) ((a' - av t * (cv t)⁻¹ * c') * (cv t)⁻¹) t :=
  (h.mul (k.inv hc)).congr (fun _ => rfl) (by grind)
theorem d_xx {av ax cv cx : α → α} {ay cy axy cxy t : α} (h1 : HasD av ay t) (h2 : HasD ax axy t) (k1 : HasD cv cy t) (k2 : HasD cx cxy t)
    (hc : cv t ≠ 0) :
    HasD (fun s => (ax s - av s * (cv s)⁻¹ * cx s) * (cv s)⁻¹)
      ((axy - (ax t - av t * (cv t)⁻¹ * cx t) * (cv t)⁻¹ * cy - (ay - av t * (cv t)⁻¹ * cy) * (cv t)⁻¹ * cx t - av t * (cv t)⁻¹ * cxy) * (cv t)⁻¹) t :=
  ((h2.sub ((d_x h1 k1 hc).mul k2)).mul (k1.inv hc)).congr (fun _ => rfl) (by grind)
theorem dbl (p i axx cxx r q : α) : (axx - (p * ((2:Int):α) * P 0) * r - q * cxx) * i = (axx - p * r - p * r - q * cxx) * i := by
  rw [P_zero, c2]; grind
end noar2
section
variable {j k : α → α → J α} {x y : α}
theorem JD.sc (h : JD j x y) (a b : Int) : JD (fun x y => (j x y).sc a b) x y :=
  ⟨mulr _ (mulr _ h.dx), mulr _ (mulr _ h.dy), mulr _ (mulr _ h.dxx), mulr _ (mulr _ h.dxy), mulr _ (mulr _ h.dyy)⟩
theorem JD.mul (h : JD j x y) (h' : JD k x y) : JD (fun x y => j x y * k x y) x y :=
  ⟨h.dx.mul h'.dx, h.dy.mul h'.dy, m_xx h.dx h.dxx h'.dx h'.dxx, m_xy h.dy h.dxy h'.dy h'.dxy, m_xx h.dy h.dyy h'.dy h'.dyy⟩
/-- the reciprocal used in divisions -/
def rI (c : J α) : α := Inv.inv c.v
theorem JD.div (h : JD j x y) (h' : JD k x y) (hc : (k x y).v ≠ 0) : JD (fun x y => (j x y).div (k x y) (rI (k x y))) x y := by
  refine ⟨d_x h.dx h'.dx hc, d_x h.dy h'.dy hc, ?_, ?_, ?_⟩
  · exact (d_xx h.dx h.dxx h'.dx h'.dxx hc).congr (fun _ => rfl) (dbl _ _ _ _ _ _)
  · exact d_xx h.dy h.dxy h'.dy h'.dxy hc
  · exact (d_xx h.dy h.dyy h'.dy h'.dyy hc).congr (fun _ => rfl) (dbl _ _ _ _ _ _)
end
structure CD (j : α → α → C2 α) (x y : α) : Prop where
  re : JD (fun x y => (j x y).re) x y
  im : JD (fun x y => (j x y).im) x y
section
variable {j k : α → α → C2 α} {x y : α}
theorem CD.add (h : CD j x y) (h' : CD k x y) : CD (fun x y => j x y + k x y) x y := ⟨h.re.add h'.re, h.im.add h'.im⟩
theorem CD.sub (h : CD j x y) (h' : CD k x y) : CD (fun x y => j x y - k x y) x y := ⟨h.re.sub h'.re, h.im.sub h'.im⟩
theorem CD.mul (h : CD j x y) (h' : CD k x y) : CD (fun x y => j x y * k x y) x y :=
  ⟨(h.re.mul h'.re).sub (h.im.mul h'.im), (h.re.mul h'.im).add (h.im.mul h'.re)⟩
theorem CD.mi (h : CD j x y) : CD (fun x y => (j x y).mi) x y := ⟨h.im.neg, h.re⟩
theorem CD.half (h : CD j x y) : CD (fun x y => (j x y).half) x y := ⟨h.re.sc 1 1, h.im.sc 1 1⟩
theorem CD.dot (h : CD j x y) (h' : CD k x y) : JD (fun x y => dotC (j x y) (k x y)) x y := (h.re.mul h'.re).add (h.im.mul h'.im)
end
/-- the coordinate jets -/
def bx (x : α) : J α := ⟨x, Ar.cst 1 0, zr, zr, zr, zr⟩
def by' (y : α) : J α := ⟨y, zr, Ar.cst 1 0, zr, zr, zr⟩
theorem zr0 : (zr : α) = 0 := by show ((0:Int):α) * P 0 = 0; rw [Ring.intCast_zero]; grind
theorem cst1 : (Ar.cst 1 0 : α) = 1 := by show ((1:Int):α) * P 0 = 1; rw [Ring.intCast_one, P_zero]; grind
theorem HDz (c x : α) : HasD (fun _ => c) zr x := by rw [zr0]; exact HasD.cst c x
theorem bxD (x y : α) : JD (fun x _ => bx x) x y :=
  ⟨by show HasD (fun t => t) (Ar.cst 1 0) x; rw [cst1]; exact HasD.id x, HDz _ _, HDz _ _, HDz _ _, HDz _ _⟩
theorem byD (x y : α) : JD (fun _ y => by' y) x y :=
  ⟨HDz _ _, by show HasD (fun t => t) (Ar.cst 1 0) y; rw [cst1]; exact HasD.id y, HDz _ _, HDz _ _, HDz _ _⟩
def ch (k : Nat) (x y : α) : C2 α × C2 α := chart k (bx x) (by' y)
theorem chD (k : Nat) (x y : α) : CD (fun x y => (ch k x y).1) x y ∧ CD (fun x y => (ch k x y).2) x y := by
  have o := JD.cst (x := x) (y := y) (Ar.cst 1 0 : α)
  have z' := JD.cst (x := x) (y := y) (zr : α)
  have X := bxD x y; have Y := byD x y
  have q := (X.sc 2 0).add (((o.sub X).mul (o.add (Y.mul Y))).sc 1 1)
  unfold ch chart; simp only
  split
  · exact ⟨⟨X, Y⟩, ⟨o, z'⟩⟩
  split
  · exact ⟨⟨o, z'⟩, ⟨X, Y⟩⟩
  split
  · exact ⟨⟨q, z'⟩, ⟨o, Y.neg⟩⟩
  · exact ⟨⟨z', q⟩, ⟨o, Y.neg⟩⟩
theorem psiD (r : α) {ab : α → α → C2 α × C2 α} {x y : α} (h1 : CD (fun x y => (ab x y).1) x y) (h2 : CD (fun x y => (ab x y).2) x y) :
    (JD (fun x y => (psiND r (ab x y)).1.1) x y ∧ JD (fun x y => (psiND r (ab x y)).1.2.1) x y ∧ JD (fun x y => (psiND r (ab x y)).1.2.2) x y) ∧
      JD (fun x y => (psiND r (ab x y)).2) x y := by
  have a2 := h1.mul h1; have b2 := h2.mul h2; have p := h1.mul h2
  have a4 := a2.mul a2; have b4 := b2.mul b2; have q := p.mul p
  have r2 := JD.cst (x := x) (y := y) (Ar.sc r 2 0)
  have m : CD (fun x y => (⟨((ab x y).1 * (ab x y).2 * ((ab x y).1 * (ab x y).2)).re * J.cst (Ar.sc r 2 0),
    ((ab x y).1 * (ab x y).2 * ((ab x y).1 * (ab x y).2)).im * J.cst (Ar.sc r 2 0)⟩ : C2 α)) x y := ⟨q.re.mul r2, q.im.mul r2⟩
  have df := a4.sub b4
  have d := df.add m; have ds := df.sub m
  have n1 := (p.mul (a2.sub b2)).mi
  have n2 := p.mul (a2.add b2)
  have n3 := ((a4.add b4).mi).half
  have dd := d.dot d; have nd := n3.dot d
  refine ⟨⟨n1.dot d, n2.dot d, nd.add (dd.sc 1 1)⟩, ?_⟩
  exact ((((((n1.dot n1).add (n2.dot n2)).add (n3.dot n3)).sc 1 1).sub ((ds.dot d).sc 1 3)).add nd).add (dd.sc 1 2)
theorem sphD {ab : α → α → C2 α × C2 α} {x y : α} (h1 : CD (fun x y => (ab x y).1) x y) (h2 : CD (fun x y => (ab x y).2) x y) :
    (JD (fun x y => (sphND (ab x y)).1.1) x y ∧ JD (fun x y => (sphND (ab x y)).1.2.1) x y ∧ JD (fun x y => (sphND (ab x y)).1.2.2) x y) ∧
      JD (fun x y => (sphND (ab x y)).2) x y := by
  have aa := h1.dot h1; have bb := h2.dot h2
  exact ⟨⟨(h1.dot h2).sc 2 0, ((h1.im.mul h2.re).sub (h1.re.mul h2.im)).sc 2 0, bb.sub aa⟩, aa.add bb⟩
end Cert
