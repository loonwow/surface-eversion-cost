/- Trees of patches, evaluated by the core checker. -/
import TL7
namespace Cert
/-- leaf, cut in x, cut in y -/
inductive Tr
  | l
  | x (a b : Tr)
  | y (a b : Tr)
def add? : Option Out → Option Out → Option Out
  | some a, some b => some (a.add b)
  | _, _ => none
def run (m h : Int) : Tr → Cell → Option Out
  | .l, c => cell1 m h c
  | .x a b, c => add? (run m h a (split c false).1) (run m h b (split c false).2)
  | .y a b, c => add? (run m h a (split c true).1) (run m h b (split c true).2)
def Out.beq (a b : Out) : Bool := decide (a.a0 = b.a0) && decide (a.a1 = b.a1) && decide (a.a2 = b.a2) && decide (a.a3 = b.a3) && decide (a.a4 = b.a4) && decide (a.er = b.er)
def chk (m h : Int) (t : Tr) (c : Cell) (o : Out) : Bool := match run m h t c with | some p => p.beq o | none => false
theorem run_ok (m h : Int) : ∀ (t : Tr) (c : Cell) (o : Out), run m h t c = some o → Acc m h c o
  | .l, c, o, e => .leaf e
  | .x a b, c, o, e => by
    unfold run at e
    cases h1 : run m h a (split c false).1 with
    | none => rw [h1] at e; cases e
    | some p => cases h2 : run m h b (split c false).2 with
      | none => rw [h1, h2] at e; cases e
      | some q => rw [h1, h2] at e; cases e; exact .cut false (run_ok m h a _ _ h1) (run_ok m h b _ _ h2)
  | .y a b, c, o, e => by
    unfold run at e
    cases h1 : run m h a (split c true).1 with
    | none => rw [h1] at e; cases e
    | some p => cases h2 : run m h b (split c true).2 with
      | none => rw [h1, h2] at e; cases e
      | some q => rw [h1, h2] at e; cases e; exact .cut true (run_ok m h a _ _ h1) (run_ok m h b _ _ h2)
theorem chk_ok {m h : Int} {t : Tr} {c : Cell} {o : Out} (e : chk m h t c o = true) : Acc m h c o := by
  unfold chk at e
  cases r : run m h t c with
  | none => rw [r] at e; cases e
  | some p =>
    rw [r] at e
    have e : p.beq o = true := e
    unfold Out.beq at e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := e
    have : p = o := by cases p; cases o; simp only at h0 h1 h2 h3 h4 h5; subst h0 h1 h2 h3 h4 h5; rfl
    subst this; exact run_ok m h t c _ r
end Cert
