import Target
import DominoGeometry

open Finset EvenDomino

private def Domino (rows cols : ℕ) (s : Tile) : Prop :=
  ∃ p q : Cell, s = {p,q} ∧ p.1 < rows ∧ p.2 < cols ∧ q.1 < rows ∧ q.2 < cols ∧ distance p q = 1

private def Packing (rows cols : ℕ) (P : Finset Tile) : Prop :=
  (∀ s ∈ P, Domino rows cols s) ∧
    (∀ s ∈ P, ∀ t ∈ P, s ≠ t → ∀ p ∈ s, ∀ q ∈ t, 2 ≤ distance p q)

private theorem distance_self (p : Cell) : distance p p = 0 := by simp [distance]

private theorem adjacent_unique {rows cols : ℕ} {P : Finset Tile} (hp : Packing rows cols P)
    {x y z : Cell} (hx : x ∈ P.biUnion id) (hy : y ∈ P.biUnion id)
    (hz : z ∈ P.biUnion id) (hxy : distance x y = 1) (hxz : distance x z = 1) : y = z := by
  obtain ⟨s,hs,hxs⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨t,ht,hyt⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨u,hu,hzu⟩ := Finset.mem_biUnion.mp hz
  have hst : s = t := by
    by_contra h
    have he := hp.2 s hs t ht h x hxs y hyt
    omega
  have hsu : s = u := by
    by_contra h
    have he := hp.2 s hs u hu h x hxs z hzu
    omega
  subst t
  subst u
  obtain ⟨p,q,hpq,_,_,_,_,_⟩ := hp.1 s hs
  have hyx : y ≠ x := by
    rintro rfl
    simp [distance_self] at hxy
  have hzx : z ≠ x := by
    rintro rfl
    simp [distance_self] at hxz
  simp only [id, hpq, mem_insert, mem_singleton] at hxs hyt hzu
  rcases hxs with rfl | rfl
  · exact (hyt.resolve_left hyx).trans (hzu.resolve_left hzx).symm
  · exact (hyt.resolve_right hyx).trans (hzu.resolve_right hzx).symm

private theorem capacity {rows cols : ℕ} {P : Finset Tile} (hp : Packing rows cols P)
    (b : Cell) : ((P.biUnion id).filter (fun p => block p = b)).card ≤ 2 := by
  let fiber := (P.biUnion id).filter (fun p => block p = b)
  have hmem {p : Cell} (h : p ∈ fiber) : p ∈ P.biUnion id ∧ block p = b :=
    Finset.mem_filter.mp h
  have inj : Set.InjOn corner (fiber : Set Cell) := by
    intro p hp q hq hc
    exact reconstruct p q ((hmem hp).2.trans (hmem hq).2.symm) hc
  change fiber.card ≤ 2
  rw [← Finset.card_image_of_injOn inj]
  apply corner_capacity
  intro p hₚ q hq r hr dpq dpr
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hₚ
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hr
  rw [← same_block_distance x y ((hmem hx).2.trans (hmem hy).2.symm)] at dpq
  rw [← same_block_distance x z ((hmem hx).2.trans (hmem hz).2.symm)] at dpr
  exact congrArg corner (adjacent_unique hp (hmem hx).1 (hmem hy).1 (hmem hz).1 dpq dpr)

private theorem upper (a b : ℕ) (P : Finset Tile) (hp : Packing (2*a) (2*b) P) :
    P.card ≤ a*b := by
  have disj : (P : Set Tile).PairwiseDisjoint id := by
    intro s hs t ht hne
    apply Finset.disjoint_left.mpr
    intro p hps hpt
    have he := hp.2 s hs t ht hne p hps p hpt
    simp [distance_self] at he
  have htile (s : Tile) (hs : s ∈ P) : s.card = 2 := by
    obtain ⟨p,q,rfl,_,_,_,_,e⟩ := hp.1 s hs
    have nne : p ≠ q := by rintro rfl; simp [distance_self] at e
    simp [nne]
  have hocc : (P.biUnion id).card = 2 * P.card := by
    rw [Finset.card_biUnion disj]
    calc
      _ = ∑ _ ∈ P, (2 : ℕ) := Finset.sum_congr rfl htile
      _ = _ := by simp [mul_comm]
  let blocks := (Finset.range a).product (Finset.range b)
  have onto : ∀ p ∈ P.biUnion id, block p ∈ blocks := by
    intro p hp'
    obtain ⟨s,hs,hps⟩ := Finset.mem_biUnion.mp hp'
    obtain ⟨x,y,hxy,hx₁,hx₂,hy₁,hy₂,_⟩ := hp.1 s hs
    simp only [id, hxy, mem_insert, mem_singleton] at hps
    rcases hps with rfl | rfl <;> simp [block, blocks] <;> omega
  have hbound := Finset.card_le_mul_card_image_of_maps_to onto 2 (fun x _ => capacity hp x)
  rw [hocc] at hbound
  simp [blocks] at hbound
  omega

private theorem tile_domino {a b i j : ℕ} (hi : i < a) (hj : j < b) :
    Domino (2*a) (2*b) (tileAt i j) := by
  refine ⟨(2*i+j%2,2*j),(2*i+j%2,2*j+1),rfl,?_,?_,?_,?_,?_⟩
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · dsimp; omega
  · unfold distance Nat.dist
    dsimp
    omega

private theorem lower (a b : ℕ) :
    ∃ P : Finset Tile, Packing (2*a) (2*b) P ∧ P.card = a*b := by
  let blocks := (Finset.range a).product (Finset.range b)
  let P := blocks.image (fun q => tileAt q.1 q.2)
  refine ⟨P, ⟨?_,?_⟩, ?_⟩
  · intro s hs
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp hs
    simp [blocks] at hij
    exact tile_domino hij.1 hij.2
  · intro s hs t ht hne p hp q hq
    obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨⟨k,l⟩, _, rfl⟩ := Finset.mem_image.mp ht
    apply tileAt_separated ?_ hp hq
    intro he
    cases he
    exact hne rfl
  · simp [P, Finset.card_image_of_injective _ tileAt_injective, blocks]

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro r c hr hc
  obtain ⟨a,rfl⟩ := even_iff_two_dvd.mp hr
  obtain ⟨b,rfl⟩ := even_iff_two_dvd.mp hc
  change IsGreatest {d : ℕ | ∃ P : Finset Tile, Packing (2*a) (2*b) P ∧ P.card = d}
    (2*a * (2*b) / 4)
  have he : 2*a * (2*b) / 4 = a*b := by
    rw [show 2*a * (2*b) = (a*b)*4 by ring]
    simp
  rw [he]
  refine ⟨lower a b, ?_⟩
  rintro _ ⟨P, hp, rfl⟩
  exact upper a b P hp
