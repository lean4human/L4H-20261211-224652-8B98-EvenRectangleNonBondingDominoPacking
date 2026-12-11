import Mathlib

def wishpool_target_prop : Prop :=
  let cellDistance (p q : ℕ × ℕ) : ℕ :=
    Nat.dist p.1 q.1 + Nat.dist p.2 q.2
  let isDomino (r c : ℕ) (s : Finset (ℕ × ℕ)) : Prop :=
    ∃ p q : ℕ × ℕ,
      s = {p, q} ∧ p.1 < r ∧ p.2 < c ∧ q.1 < r ∧ q.2 < c ∧
        cellDistance p q = 1
  let isPacking (r c : ℕ) (P : Finset (Finset (ℕ × ℕ))) : Prop :=
    (∀ s ∈ P, isDomino r c s) ∧
      (∀ s ∈ P, ∀ t ∈ P, s ≠ t →
        ∀ p ∈ s, ∀ q ∈ t, 2 ≤ cellDistance p q)
  ∀ r c : ℕ, Even r → Even c →
    IsGreatest {d : ℕ | ∃ P : Finset (Finset (ℕ × ℕ)), isPacking r c P ∧ P.card = d}
      (r * c / 4)
