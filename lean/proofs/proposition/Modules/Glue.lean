import Separate
namespace Tile
open Finset

lemma glue {s t : Finset Point} (a : ferudunConnected s) (b : ferudunConnected t)
    {x y : Point} (hx : x ∈ s) (hy : y ∈ t) (e : ferudunAdjacent x y) :
    ferudunConnected (s ∪ t) := by
  refine ⟨⟨x,mem_union_left _ hx⟩,?_⟩
  intro v sub ne proper
  by_contra h
  have close (p) (hp : p ∈ v) (q) (hq : q ∈ s ∪ t) (adj : ferudunAdjacent p q) :
      q ∈ v := by
    by_contra out
    exact h ⟨p,hp,q,hq,out,adj⟩
  have fill (u) (c : ferudunConnected u) (su : u ⊆ s ∪ t)
      (p) (hp : p ∈ v) (pu : p ∈ u) : u ⊆ v := by
    have all : v ∩ u = u := by
      by_contra f
      obtain ⟨r,hr,q,hq,out,edge⟩ :=
        c.2 _ (inter_subset_right) ⟨p,mem_inter.mpr ⟨hp,pu⟩⟩ f
      exact out (mem_inter.mpr ⟨close r (mem_inter.mp hr).1 q (su hq) edge,hq⟩)
    intro q hq
    exact (mem_inter.mp (show q ∈ v ∩ u by rw [all];exact hq)).1
  apply proper
  apply Subset.antisymm sub
  obtain ⟨p,hp⟩ := ne
  rcases mem_union.mp (sub hp) with hs|ht
  · have f := fill s a subset_union_left p hp hs
    exact union_subset f (fill t b subset_union_right y
      (close x (f hx) y (mem_union_right _ hy) e) hy)
  · have f := fill t b subset_union_right p hp ht
    have r : ferudunAdjacent y x := by
      unfold ferudunAdjacent at *
      linarith
    exact union_subset (fill s a subset_union_left x
      (close y (f hy) x (mem_union_left _ hx) r) hx) f

def A : Point := ![7,1,1]
def B : Point := ![5,2,2]
def C : Point := ![4,4,1]
def base (k : ℕ) := block k A ∪ block k B ∪ block k C

lemma base_connected (k : ℕ) (hk : 1 ≤ k) : ferudunConnected (base k) := by
  let p : Point := ![1,1,3*(k:ℤ)-2]
  let q : Point := ![1,3*(k:ℤ)-2,1]
  let r : Point := ![3*(k:ℤ)-2,1,1]
  have hp : p ∈ cells k := by
    apply mem.mpr
    refine ⟨by simp [p],1,.inl rfl,?_⟩
    intro i; fin_cases i <;> simp [p]; omega
  have hq : q ∈ cells k := by
    apply mem.mpr
    refine ⟨by simp [q]; omega,1,.inl rfl,?_⟩
    intro i; fin_cases i <;> simp [q]; omega
  have hr : r ∈ cells k := by
    apply mem.mpr
    refine ⟨by simp [r]; omega,1,.inl rfl,?_⟩
    intro i; fin_cases i <;> simp [r]; omega
  have ab : ferudunAdjacent (move k A p) (move k B q) := by
    norm_num [ferudunAdjacent,move,sign,A,B,p,q]
    ring
  have bc : ferudunAdjacent (move k B r) (move k C p) := by
    norm_num [ferudunAdjacent,move,sign,B,C,p,r]
    ring
  have f := glue (lift_connected k hk A) (lift_connected k hk B)
    (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) ab
  exact glue f (lift_connected k hk C)
    (mem_union_right _ (mem_image_of_mem _ hr)) (mem_image_of_mem _ hp) bc
end Tile
