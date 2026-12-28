import Target
import Match
open Tile Finset

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  let U := (keys k).image (piece k)
  have ib : Set.InjOn (piece k) (keys k) := by
    intro z hz w hw eq
    obtain ⟨x,hx⟩ := (piece_connected k hk z).1
    exact uniq hz hw hx (eq ▸ hx)
  have count : U.card = 3*k^2 := by
    unfold U
    rw [card_image_of_injOn ib,keys,card_product,size,card_univ,Fintype.card_fin,mul_comm]
  have one (s : Finset Point) (hs : s ∈ U) : s.card = 3*k^2 ∧ ferudunConnected s := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hs
    exact ⟨piece_size k z,piece_connected k hk z⟩
  have unique (s) (hs : s ∈ U) (t) (ht : t ∈ U) (x) (a : x ∈ s) (b : x ∈ t) : s = t := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    exact congrArg _ (uniq hz hw a b)
  have all : U.biUnion id = cells (3*k^2) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨s,hs,a⟩ := mem_biUnion.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
      exact in_piece hz a
    · rw [card_biUnion, size]
      · simp only [id_eq]
        rw [sum_congr rfl (fun s hs => (one s hs).1),sum_const,smul_eq_mul,count,pow_two (3*k^2)]
      · intro s hs t ht e
        exact disjoint_left.mpr (fun {x} a b => e (unique s hs t ht x a b))
  refine ⟨U,count,one,?_,?_,unique⟩
  · intro s hs t ht
    obtain ⟨z,_,rfl⟩ := mem_image.mp hs
    obtain ⟨w,_,rfl⟩ := mem_image.mp ht
    exact Tile.congr k z w
  · intro x
    rw [← Tile.mem,← all,mem_biUnion]
    rfl
