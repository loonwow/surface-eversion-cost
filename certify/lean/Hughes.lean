/- The last step of Hughes 1985, Theorem 1: arithmetic of the two immersion numbers.
   `f a b` is the parity of quadruple points for an immersion S³ → R⁴ with numbers (a,b).
   Assumed: classes are pairs (a,b) of integers (Smale) and the parity depends only on the class,
   which is why f is a function of a and b; f is additive (connected sum), the reflected sphere (-2,1) has parity 0, and some
   eversion, whose numbers are (-1,n), has odd parity. Shown: every (-1,m) has odd parity. -/
theorem hughes_parity (f : Int → Int → Int)
    (hadd : ∀ a b c d, (f (a+c) (b+d) - f a b - f c d) % 2 = 0)
    (hrefl : f (-2) 1 % 2 = 0) (hev : ∃ n, f (-1) n % 2 = 1) : ∀ m, f (-1) m % 2 = 1 := by
  -- parity of f 0 1 is 0
  have h2 := hadd (-1) 0 (-1) 0
  have h01 := hadd (-2) 0 0 1
  have q : f 0 1 % 2 = 0 := by simp at h2 h01; omega
  have z := hadd 0 0 0 0
  have step : ∀ m, f (-1) (m+1) % 2 = f (-1) m % 2 := by
    intro m; have := hadd (-1) m 0 1; simp at this; omega
  obtain ⟨n, hn⟩ := hev
  have up : ∀ k : Nat, f (-1) (n + k) % 2 = 1 := by
    intro k; induction k with
    | zero => simpa using hn
    | succ k ih => have := step (n+k); rw [show n + ((k+1:Nat):Int) = n + k + 1 by omega]; omega
  have down : ∀ k : Nat, f (-1) (n - k) % 2 = 1 := by
    intro k; induction k with
    | zero => simpa using hn
    | succ k ih => have := step (n - ((k+1:Nat):Int)); rw [show n - ((k+1:Nat):Int) + 1 = n - k by omega] at this; omega
  intro m
  rcases Int.le_total n m with h | h
  · have := up (m-n).toNat; rwa [show n + ((m-n).toNat:Int) = m by omega] at this
  · have := down (n-m).toNat; rwa [show n - ((n-m).toNat:Int) = m by omega] at this
#print axioms hughes_parity
