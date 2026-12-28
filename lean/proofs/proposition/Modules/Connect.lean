import Cells
namespace Tile
open Finset

lemma link {x : Point} {k : ℕ} (hx : ferudunCell k x) (_u : 1 ≤ k)
    (ne : x ≠ ![1,1,3*(k : ℤ)-2]) :
    ∃ y, ferudunCell k y ∧ x 2 < y 2 ∧ ferudunAdjacent x y := by
  obtain ⟨e,r,hr,h⟩ := hx
  have a := h 0
  have b := h 1
  have c := h 2
  rcases hr with rfl|rfl
  · by_cases d : 3 < x 0
    · refine ⟨![x 0-2,x 1+1,x 2+1],⟨?_,2,.inr rfl,?_⟩,?_,?_⟩
      · simp;omega
      · intro i; fin_cases i <;> simp <;> omega
      · simp
      · simp [ferudunAdjacent]
    · have f : 3 < x 1 := by
        by_contra! z
        apply ne
        funext i
        fin_cases i <;> simp <;> omega
      refine ⟨![x 0+1,x 1-2,x 2+1],⟨?_,2,.inr rfl,?_⟩,?_,?_⟩
      · simp;omega
      · intro i; fin_cases i <;> simp <;> omega
      · simp
      · simp [ferudunAdjacent]
  · refine ⟨![x 0-1,x 1-1,x 2+2],⟨?_,1,.inl rfl,?_⟩,?_,?_⟩
    · simp;omega
    · intro i; fin_cases i <;> simp <;> omega
    · simp
    · simp [ferudunAdjacent]

lemma symmetric {x y : Point} (a : ferudunAdjacent x y) : ferudunAdjacent y x := by
  unfold ferudunAdjacent at *
  linarith

lemma connected (k : ℕ) (hk : 1 ≤ k) : ferudunConnected (cells k) := by
  let c : Point := ![1,1,3*(k : ℤ)-2]
  have hc : c ∈ cells k := by
    apply mem.mpr
    refine ⟨?_,1,.inl rfl,?_⟩
    · simp [c]
    · intro i; fin_cases i <;> simp [c] ; omega
  have cut (t : Finset Point) (sub : t ⊆ cells k) (ne : t.Nonempty) (out : c ∉ t) :
      ∃ x ∈ t, ∃ y ∈ cells k, y ∉ t ∧ ferudunAdjacent x y := by
    obtain ⟨x,hx,max⟩ := exists_max_image t (fun x => x 2) ne
    obtain ⟨y,hy,l,a⟩ := link (mem.mp (sub hx)) hk (fun e => out (by change x = c at e; rw [← e]; exact hx))
    exact ⟨x,hx,y,mem.mpr hy,fun h => (not_le_of_gt l) (max y h),a⟩
  refine ⟨⟨c,hc⟩,?_⟩
  intro t sub ne proper
  by_cases e : c ∈ t
  · have u : (cells k \ t).Nonempty := sdiff_nonempty.mpr (fun h => proper (Subset.antisymm sub h))
    obtain ⟨x,hx,y,hy,f,a⟩ := cut _ sdiff_subset u (by simp [e])
    exact ⟨y,by by_contra h; exact f (mem_sdiff.mpr ⟨hy,h⟩),x,
      (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2,symmetric a⟩
  · exact cut t sub ne e
end Tile
