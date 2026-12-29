/- Parametricity for the lists: corrections and polynomials in sigma. -/
import GR
open Lean Lean.Grind Std
set_option linter.unusedSectionVars false
namespace Cert
universe w
attribute [local instance] Semiring.natCast Ring.intCast
variable {α : Type w} [Field α] [LE α] [LT α] [LawfulOrderLT α] [IsLinearOrder α] [OrderedRing α] {u v : α}
attribute [local instance] arA
attribute [local irreducible] F.add F.sub F.mul F.mulB F.neg F.sc F.cst F.crush En
universe a1 a2
inductive L2 {A : Type a1} {B : Type a2} (R : A → B → Prop) : List A → List B → Prop
  | nil : L2 R [] []
  | cons {a b as bs} : R a b → L2 R as bs → L2 R (a :: as) (b :: bs)
structure DR (u v : α) (a : D5 F) (b : D5 α) : Prop where
  ex : En u v a.x b.x
  ey : En u v a.y b.y
  exx : En u v a.xx b.xx
  exy : En u v a.xy b.xy
  eyy : En u v a.yy b.yy
theorem JR.d5 {a : J F} {b : J α} (h : JR u v a b) : DR u v a.d5 b.d5 := ⟨h.ex, h.ey, h.exx, h.exy, h.eyy⟩
structure QR (u v : α) (a : Cub F) (b : Cub α) : Prop where
  h0 : DR u v a.q0 b.q0
  h1 : DR u v a.q1 b.q1
  h2 : DR u v a.q2 b.q2
  h3 : DR u v a.q3 b.q3
/-- a selector of one of the five derivatives -/
def Sel (fF : D5 F → F) (fα : D5 α → α) : Prop := ∀ (u v : α) a b, DR u v a b → En u v (fF a) (fα b)
theorem sx : Sel (α := α) D5.x D5.x := fun _ _ _ _ h => h.ex
theorem sy : Sel (α := α) D5.y D5.y := fun _ _ _ _ h => h.ey
theorem sxx : Sel (α := α) D5.xx D5.xx := fun _ _ _ _ h => h.exx
theorem sxy : Sel (α := α) D5.xy D5.xy := fun _ _ _ _ h => h.exy
theorem syy : Sel (α := α) D5.yy D5.yy := fun _ _ _ _ h => h.eyy
abbrev LR (u v : α) := L2 (En u v)
section
variable (hu : Bd u 1) (hv : Bd v 1)
include hu hv
theorem linR {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) : ∀ (cs : List Int) {ms : List (D5 F)} {ns : List (D5 α)},
    L2 (DR u v) ms ns → En u v (lin fF cs ms) (lin fα cs ns)
  | [], _, _, _ => by unfold lin; exact Ezr
  | c :: cs, _, _, .nil => by unfold lin; exact Ezr
  | c :: cs, _, _, .cons h hs => by
    unfold lin; split
    · exact linR hf cs hs
    · exact Eadd hu hv (Esc hu hv (hf _ _ _ _ h) _ _) (linR hf cs hs)
theorem linDR (cs : List Int) {ms : List (D5 F)} {ns : List (D5 α)} (h : L2 (DR u v) ms ns) : DR u v (linD cs ms) (linD cs ns) :=
  ⟨linR hu hv sx cs h, linR hu hv sy cs h, linR hu hv sxx cs h, linR hu hv sxy cs h, linR hu hv syy cs h⟩
theorem monosR {X Y Z : J F} {x y z : J α} (hx : JR u v X x) (hy : JR u v Y y) (hz : JR u v Z z) :
    L2 (JR u v) (monos X Y Z) (monos x y z) := by
  have o : JR u v (J.cst (Ar.cst 1 0 : F)) (J.cst (Ar.cst 1 0 : α)) := JR.cst (Ecst 1 0)
  have yz := hy.mul hu hv hz; have yy := hy.mul hu hv hy; have xz := hx.mul hu hv hz; have xy := hx.mul hu hv hy; have xx := hx.mul hu hv hx
  exact .cons o (.cons hz (.cons hy (.cons yz (.cons yy (.cons (yy.mul hu hv hz) (.cons (yy.mul hu hv hy) (.cons hx (.cons xz (.cons xy
    (.cons (xy.mul hu hv hz) (.cons (xy.mul hu hv hy) (.cons xx (.cons (xx.mul hu hv hz) (.cons (xx.mul hu hv hy) (.cons (xx.mul hu hv hx) .nil)))))))))))))))
theorem mapD5 : ∀ {a : List (J F)} {b : List (J α)}, L2 (JR u v) a b → L2 (DR u v) (a.map J.d5) (b.map J.d5)
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons h.d5 (mapD5 hs)
structure QQ (u v : α) (a : Cub F × Cub F × Cub F) (b : Cub α × Cub α × Cub α) : Prop where
  h1 : QR u v a.1 b.1
  h2 : QR u v a.2.1 b.2.1
  h3 : QR u v a.2.2 b.2.2
theorem cubsR {p q : J F × J F × J F} {p' q' : J α × J α × J α} (h : R3 u v p p') (k : R3 u v q q') : QQ u v (cubs p q) (cubs p' q') := by
  have m := mapD5 hu hv (monosR hu hv k.h1 k.h2 k.h3)
  exact ⟨⟨h.h1.d5, linDR hu hv _ m, linDR hu hv _ m, linDR hu hv _ m⟩, ⟨h.h2.d5, linDR hu hv _ m, linDR hu hv _ m, linDR hu hv _ m⟩,
    ⟨h.h3.d5, linDR hu hv _ m, linDR hu hv _ m, linDR hu hv _ m⟩⟩

/-! ## sigma -/
theorem addLR : ∀ {a b : List F} {x y : List α}, LR u v a x → LR u v b y → LR u v (addL a b) (addL x y)
  | _, _, _, _, .nil, k => by unfold addL; exact k
  | _, _, _, _, .cons h hs, .nil => by unfold addL; exact .cons h hs
  | _, _, _, _, .cons h hs, .cons k ks => by unfold addL; exact .cons (Eadd hu hv h k) (addLR hs ks)
theorem negLR : ∀ {b : List F} {y : List α}, LR u v b y → LR u v (b.map (- ·)) (y.map (- ·))
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (Eneg hu hv h) (negLR hs)
theorem subLR : ∀ {a b : List F} {x y : List α}, LR u v a x → LR u v b y → LR u v (subL a b) (subL x y)
  | _, _, _, _, .nil, k => by unfold subL; exact negLR hu hv k
  | _, _, _, _, .cons h hs, .nil => by unfold subL; exact .cons h hs
  | _, _, _, _, .cons h hs, .cons k ks => by unfold subL; exact .cons (Esub hu hv h k) (subLR hs ks)
theorem scLR (k j : Int) : ∀ {b : List F} {y : List α}, LR u v b y → LR u v (scL b k j) (scL y k j)
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (Esc hu hv h k j) (scLR k j hs)
theorem mulDR (k : Nat) {a b : F} {x y : α} (h : En u v a x) (h' : En u v b y) : En u v (mulD k a b) (mulD k x y) := by
  unfold mulD; split
  · exact Emul hu hv h h'
  · exact EmulB hu hv h h'
theorem mulxR {a : F} {x : α} (h : En u v a x) : ∀ (k : Nat) {b : List F} {y : List α}, LR u v b y → LR u v (mulx a k b) (mulx x k y)
  | _, _, _, .nil => by unfold mulx; exact .nil
  | k, _, _, .cons h' hs => by unfold mulx; exact .cons (mulDR hu hv k h h') (mulxR h (k + 1) hs)
theorem mulLR : ∀ (k : Nat) {a b : List F} {x y : List α}, LR u v a x → LR u v b y → LR u v (mulL k a b) (mulL k x y)
  | _, _, _, _, _, .nil, _ => by unfold mulL; exact .nil
  | k, _, _, _, _, .cons h hs, hb => by
    unfold mulL
    have m := mulxR hu hv h k hb
    revert m
    generalize (mulx _ k _ : List F) = l1; generalize (mulx _ k _ : List α) = l2
    intro m; cases m with
    | nil => exact .nil
    | cons m1 m2 => exact .cons m1 (addLR hu hv m2 (mulLR (k + 1) hs hb))
theorem sqLR : ∀ (k : Nat) {a : List F} {x : List α}, LR u v a x → LR u v (sqL k a) (sqL k x)
  | _, _, _, .nil => by unfold sqL; exact .nil
  | k, _, _, .cons h hs => by
    unfold sqL
    refine .cons (mulDR hu hv k h h) (addLR hu hv (mulxR hu hv (Esc hu hv h 2 0) (k + 1) hs) ?_)
    have r := sqLR (k + 2) hs
    cases hs with
    | nil => exact .nil
    | cons h1 h2 => exact .cons Ezr r
theorem hornR {sg : F} {σ : α} (hs : En u v sg σ) : ∀ {a : List F} {x : List α}, LR u v a x → En u v (hornB sg a) (hornB σ x)
  | _, _, .nil => by unfold hornB; exact Ezr
  | _, _, .cons h hl => by unfold hornB; exact Eadd hu hv (Ecr hu hv h) (EmulB hu hv hs (hornR hs hl))
theorem foldR {sg : F} {σ : α} (hs : En u v sg σ) : ∀ (n : Nat) {a : List F} {x : List α}, LR u v a x → LR u v (fold sg n a) (fold σ n x)
  | 0, _, _, .nil => by unfold fold; exact .nil
  | n + 1, _, _, .nil => by unfold fold; exact .nil
  | 0, _, _, .cons h hl => by unfold fold; exact .cons (hornR hu hv hs (.cons h hl)) .nil
  | n + 1, _, _, .cons h hl => by unfold fold; exact .cons h (foldR hs n hl)
theorem dfromR : ∀ (k : Nat) {a : List F} {x : List α}, LR u v a x → LR u v (dfrom k a) (dfrom k x)
  | _, _, _, .nil => by unfold dfrom; exact .nil
  | k, _, _, .cons h hl => by unfold dfrom; exact .cons (Esc hu hv h k 0) (dfromR (k + 1) hl)
theorem dLR {a : List F} {x : List α} (h : LR u v a x) : LR u v (dL a) (dL x) := by
  unfold dL; cases h with
  | nil => exact dfromR hu hv 1 .nil
  | cons _ h => exact dfromR hu hv 1 h
theorem recenR (m h : Int) {fF : D5 F → F} {fα : D5 α → α} (hf : Sel fF fα) {q : Cub F} {c : Cub α} (hq : QR u v q c) :
    LR u v (recen m h fF q) (recen m h fα c) := by
  have h0 := hf _ _ _ _ hq.h0; have h1 := hf _ _ _ _ hq.h1; have h2 := hf _ _ _ _ hq.h2; have h3 := hf _ _ _ _ hq.h3
  unfold recen; simp only
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))
  · exact Eadd hu hv h0 (Esc hu hv (Eadd hu hv h1 (Esc hu hv (Eadd hu hv h2 (Esc hu hv h3 _ _)) _ _)) _ _)
  · exact Esc hu hv (Eadd hu hv h1 (Esc hu hv (Eadd hu hv (Esc hu hv h2 _ _) (Esc hu hv h3 _ _)) _ _)) _ _
  · exact Esc hu hv (Esc hu hv (Eadd hu hv h2 (Esc hu hv h3 _ _)) _ _) _ _
  · exact Esc hu hv (Esc hu hv (Esc hu hv h3 _ _) _ _) _ _
structure VR (u v : α) (a : V3 F) (b : V3 α) : Prop where
  h1 : LR u v a.x b.x
  h2 : LR u v a.y b.y
  h3 : LR u v a.z b.z
theorem dotVR {a b : V3 F} {x y : V3 α} (h : VR u v a x) (k : VR u v b y) : LR u v (a.dot b) (x.dot y) :=
  addLR hu hv (addLR hu hv (mulLR hu hv 0 h.h1 k.h1) (mulLR hu hv 0 h.h2 k.h2)) (mulLR hu hv 0 h.h3 k.h3)
theorem sqVR {a : V3 F} {x : V3 α} (h : VR u v a x) : LR u v a.sq x.sq :=
  addLR hu hv (addLR hu hv (sqLR hu hv 0 h.h1) (sqLR hu hv 0 h.h2)) (sqLR hu hv 0 h.h3)
theorem crossVR {a b : V3 F} {x y : V3 α} (h : VR u v a x) (k : VR u v b y) : VR u v (a.cross b) (x.cross y) :=
  ⟨subLR hu hv (mulLR hu hv 0 h.h2 k.h3) (mulLR hu hv 0 h.h3 k.h2), subLR hu hv (mulLR hu hv 0 h.h3 k.h1) (mulLR hu hv 0 h.h1 k.h3),
   subLR hu hv (mulLR hu hv 0 h.h1 k.h2) (mulLR hu hv 0 h.h2 k.h1)⟩
theorem gMR (m h : Int) {c : Cub F × Cub F × Cub F} {d : Cub α × Cub α × Cub α} (hc : QQ u v c d) :
    LR u v (gM m h c).1 (gM m h d).1 ∧ LR u v (gM m h c).2 (gM m h d).2 := by
  have V : ∀ {fF : D5 F → F} {fα : D5 α → α}, Sel fF fα → VR u v ⟨recen m h fF c.1, recen m h fF c.2.1, recen m h fF c.2.2⟩
      ⟨recen m h fα d.1, recen m h fα d.2.1, recen m h fα d.2.2⟩ := fun hf =>
    ⟨recenR hu hv m h hf hc.h1, recenR hu hv m h hf hc.h2, recenR hu hv m h hf hc.h3⟩
  have px := V sx; have py := V sy; have pxx := V sxx; have pxy := V sxy; have pyy := V syy
  have n := crossVR hu hv px py
  exact ⟨sqVR hu hv n, addLR hu hv (subLR hu hv (mulLR hu hv 0 (sqVR hu hv px) (dotVR hu hv pyy n))
    (scLR hu hv 2 0 (mulLR hu hv 0 (dotVR hu hv px py) (dotVR hu hv pxy n)))) (mulLR hu hv 0 (sqVR hu hv py) (dotVR hu hv pxx n))⟩
theorem defectR {g p : List F} {g' p' : List α} (h : LR u v g g') (k : LR u v p p') : LR u v (defect g p) (defect g' p') :=
  subLR hu hv (.cons (Ecst 1 0) .nil) (mulLR hu hv 0 h k)
theorem piecesR {sg : F} {σ : α} (hs : En u v sg σ) (i : Nat) {g M p p2 : List F} {g' M' p' p2' : List α}
    (hg : LR u v g g') (hM : LR u v M M') (hp : LR u v p p') (hp2 : LR u v p2 p2') :
    L2 (LR u v) (pieces sg i g M p p2) (pieces σ i g' M' p' p2') := by
  have Fo : ∀ {a : List F} {x : List α}, LR u v a x → LR u v (fo sg a) (fo σ x) := fun h => foldR hu hv hs SDEG h
  have m : ∀ {a b : List F} {x y : List α}, LR u v a x → LR u v b y → LR u v (mulL 0 a b) (mulL 0 x y) := fun h k => mulLR hu hv 0 h k
  have s : ∀ {a : List F} {x : List α}, LR u v a x → LR u v (sqL 0 a) (sqL 0 x) := fun h => sqLR hu hv 0 h
  have n0 := Fo (m hM hp2); have n00 := Fo (s n0)
  unfold pieces; simp only
  split
  · exact .cons (Fo (m hp n00)) .nil
  have g1 := dLR hu hv hg; have m1 := dLR hu hv hM
  have n1 := Fo (m m1 hp2); have G1 := Fo (m g1 hp2)
  split
  · exact .cons (Fo (m hp (scLR hu hv _ _ (m n0 n1)))) (.cons (Fo (m hp (scLR hu hv _ _ (m n00 G1)))) .nil)
  have n2 := Fo (m (dLR hu hv m1) hp2); have G2 := Fo (m (dLR hu hv g1) hp2)
  exact .cons (Fo (m hp (scLR hu hv _ _ (Fo (addLR hu hv (s n1) (m n0 n2)))))) (.cons
    (Fo (m hp (subLR hu hv (scLR hu hv _ _ (m (Fo (m n0 n1)) G1)) (scLR hu hv _ _ (m n00 G2))))) (.cons
    (Fo (m hp (scLR hu hv _ _ (m n00 (Fo (s G1)))))) .nil))
end
end Cert
