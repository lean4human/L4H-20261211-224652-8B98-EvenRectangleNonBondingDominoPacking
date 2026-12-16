import Mathlib

open Finset

namespace EvenDomino

abbrev Cell := ℕ × ℕ
abbrev Tile := Finset Cell

def distance (p q : Cell) : ℕ := Nat.dist p.1 q.1 + Nat.dist p.2 q.2

def block (p : Cell) : Cell := (p.1 / 2, p.2 / 2)

def corner (p : Cell) : Fin 2 × Fin 2 :=
  (⟨p.1 % 2, Nat.mod_lt _ (by decide)⟩, ⟨p.2 % 2, Nat.mod_lt _ (by decide)⟩)

def localDist (u v : Fin 2 × Fin 2) : ℕ :=
  Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val

theorem reconstruct (p q : Cell) (hb : block p = block q) (hc : corner p = corner q) : p = q := by
  have b₁ := congrArg Prod.fst hb
  have b₂ := congrArg Prod.snd hb
  have c₁ := congrArg (fun x : Fin 2 × Fin 2 => x.1.val) hc
  have c₂ := congrArg (fun x : Fin 2 × Fin 2 => x.2.val) hc
  change p.1 / 2 = q.1 / 2 at b₁
  change p.2 / 2 = q.2 / 2 at b₂
  change p.1 % 2 = q.1 % 2 at c₁
  change p.2 % 2 = q.2 % 2 at c₂
  apply Prod.ext <;> omega

theorem same_block_distance (p q : Cell) (h : block p = block q) :
    distance p q = localDist (corner p) (corner q) := by
  have b₁ := congrArg Prod.fst h
  have b₂ := congrArg Prod.snd h
  change p.1 / 2 = q.1 / 2 at b₁
  change p.2 / 2 = q.2 / 2 at b₂
  unfold distance localDist corner Nat.dist
  dsimp only
  omega

private def cornerSet (a b c d : Bool) : Finset (Fin 2 × Fin 2) :=
  Finset.univ.filter fun p => (if p.1 = 0 then (if p.2 = 0 then a else b)
    else if p.2 = 0 then c else d) = true

private theorem corner_capacity_cases :
    ∀ a b c d : Bool,
      let S := cornerSet a b c d
      (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S,
        Nat.beq (localDist p q) 1 = true → Nat.beq (localDist p r) 1 = true → q = r) →
      S.card ≤ 2 := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> dsimp only <;> intro h
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exfalso
    have e := h (1,1) (by decide) (0,1) (by decide) (1,0) (by decide)
      (by decide) (by decide)
    have hne : ((0,1) : Fin 2 × Fin 2) ≠ (1,0) := by decide
    exact hne e
  · decide
  · decide
  · decide
  · exfalso
    have e := h (1,0) (by decide) (0,0) (by decide) (1,1) (by decide)
      (by decide) (by decide)
    have hne : ((0,0) : Fin 2 × Fin 2) ≠ (1,1) := by decide
    exact hne e
  · decide
  · exfalso
    have e := h (0,1) (by decide) (0,0) (by decide) (1,1) (by decide)
      (by decide) (by decide)
    have hne : ((0,0) : Fin 2 × Fin 2) ≠ (1,1) := by decide
    exact hne e
  · exfalso
    have e := h (0,0) (by decide) (0,1) (by decide) (1,0) (by decide)
      (by decide) (by decide)
    have hne : ((0,1) : Fin 2 × Fin 2) ≠ (1,0) := by decide
    exact hne e
  · exfalso
    have e := h (0,0) (by decide) (0,1) (by decide) (1,0) (by decide)
      (by decide) (by decide)
    have hne : ((0,1) : Fin 2 × Fin 2) ≠ (1,0) := by decide
    exact hne e

theorem corner_capacity (S : Finset (Fin 2 × Fin 2))
    (h : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S,
      localDist p q = 1 → localDist p r = 1 → q = r) : S.card ≤ 2 := by
  let small := cornerSet (decide ((0,0) ∈ S)) (decide ((0,1) ∈ S))
    (decide ((1,0) ∈ S)) (decide ((1,1) ∈ S))
  have heq : small = S := by
    ext p
    rcases p with ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [small, cornerSet]
  have hc := corner_capacity_cases (decide ((0,0) ∈ S)) (decide ((0,1) ∈ S))
    (decide ((1,0) ∈ S)) (decide ((1,1) ∈ S))
  change (∀ p ∈ small, ∀ q ∈ small, ∀ r ∈ small,
        Nat.beq (localDist p q) 1 = true → Nat.beq (localDist p r) 1 = true → q = r) →
      small.card ≤ 2 at hc
  rw [heq] at hc
  exact hc (fun p hp q hq r hr e₁ e₂ =>
    h p hp q hq r hr (Nat.eq_of_beq_eq_true e₁) (Nat.eq_of_beq_eq_true e₂))

def tileAt (a b : ℕ) : Tile :=
  {(2*a + b % 2, 2*b), (2*a + b % 2, 2*b+1)}

theorem card_tileAt (a b : ℕ) : (tileAt a b).card = 2 := by simp [tileAt]

theorem block_mem_tileAt {a b : ℕ} {p : Cell} (hp : p ∈ tileAt a b) :
    block p = (a,b) := by
  rcases Finset.mem_insert.mp hp with he | he
  · subst p
    apply Prod.ext
    · simp [block]
      omega
    · simp [block]
  · simp only [mem_singleton] at he
    subst p
    apply Prod.ext <;> simp [block] <;> omega

theorem tileAt_injective : Function.Injective (fun ab : Cell => tileAt ab.1 ab.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change tileAt a b = tileAt c d at h
  have hp : (2*a + b % 2, 2*b) ∈ tileAt c d := by
    rw [← h]
    simp [tileAt]
  calc
    (a,b) = block (2*a + b % 2, 2*b) := (block_mem_tileAt (a:=a) (b:=b) (by simp [tileAt])).symm
    _ = (c,d) := block_mem_tileAt hp

theorem tileAt_separated {a b c d : ℕ} (hne : (a,b) ≠ (c,d))
    {p q : Cell} (hp : p ∈ tileAt a b) (hq : q ∈ tileAt c d) : 2 ≤ distance p q := by
  have pRow : p.1 = 2*a + b%2 := by
    simpa [tileAt] using (show p = (2*a + b % 2, 2*b) ∨ p = (2*a + b % 2, 2*b+1)
      from by simpa [tileAt] using hp).elim (congrArg Prod.fst) (congrArg Prod.fst)
  have qRow : q.1 = 2*c + d%2 := by
    exact (show q = (2*c + d % 2, 2*d) ∨ q = (2*c + d % 2, 2*d+1)
      from by simpa [tileAt] using hq).elim (congrArg Prod.fst) (congrArg Prod.fst)
  have pCol : 2*b ≤ p.2 ∧ p.2 ≤ 2*b+1 := by
    have hh : p = (2*a + b % 2, 2*b) ∨ p = (2*a + b % 2, 2*b+1) := by
      simpa [tileAt] using hp
    rcases hh with rfl | rfl <;> simp
  have qCol : 2*d ≤ q.2 ∧ q.2 ≤ 2*d+1 := by
    have hh : q = (2*c + d % 2, 2*d) ∨ q = (2*c + d % 2, 2*d+1) := by
      simpa [tileAt] using hq
    rcases hh with rfl | rfl <;> simp
  simp only [ne_eq, Prod.mk.injEq, not_and_or] at hne
  unfold distance Nat.dist
  rw [pRow, qRow]
  omega

end EvenDomino
