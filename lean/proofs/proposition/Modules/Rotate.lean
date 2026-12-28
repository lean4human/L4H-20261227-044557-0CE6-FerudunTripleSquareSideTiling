import Glue
namespace Tile
open Finset

def turn (j : Fin 3) (x : Point) : Point := fun i => x (i+j)

lemma undo (j : Fin 3) (x : Point) : turn (-j) (turn j x) = x := by
  funext i
  simp [turn]

lemma rotinj (j : Fin 3) : Function.Injective (turn j) :=
  Function.LeftInverse.injective (undo j)

lemma turns {n : ℕ} {x : Point} (hx : x ∈ cells n) (j : Fin 3) :
    turn j x ∈ cells n := by
  obtain ⟨e,r,h,t⟩ := mem.mp hx
  apply mem.mpr
  refine ⟨?_,r,h,fun i => t (i+j)⟩
  fin_cases j <;> norm_num [turn,Fin.reduceFinMk] <;> linarith

lemma edge {x y : Point} (h : ferudunAdjacent x y) (j : Fin 3) :
    ferudunAdjacent (turn j x) (turn j y) := by
  unfold ferudunAdjacent at *
  fin_cases j <;> norm_num [turn,Fin.reduceFinMk] <;> linarith

def marks : Finset Point := {A,B,C}
lemma mark_ok {a : Point} (h : a ∈ marks) : a ∈ cells 3 := by
  simp only [marks,mem_insert,mem_singleton] at h
  apply mem.mpr
  rcases h with rfl|rfl|rfl
  · refine ⟨by decide,1,.inl rfl,?_⟩
    intro i; fin_cases i <;> decide
  · refine ⟨by decide,2,.inr rfl,?_⟩
    intro i; fin_cases i <;> decide
  · refine ⟨by decide,1,.inl rfl,?_⟩
    intro i; fin_cases i <;> decide

lemma unpack {k : ℕ} {x : Point} (h : x ∈ base k) :
    ∃ a ∈ marks, ∃ p ∈ cells k, move k a p = x := by
  simp only [base,mem_union] at h
  rcases h with (f|f)|f
  · exact ⟨A,by simp [marks],mem_image.mp f⟩
  · exact ⟨B,by simp [marks],mem_image.mp f⟩
  · exact ⟨C,by simp [marks],mem_image.mp f⟩

lemma distinct {k : ℕ} {x y : Point} (hx : x ∈ base k) (hy : y ∈ base k)
    {j l : Fin 3} (e : turn j x = turn l y) : j = l := by
  obtain ⟨a,ha,p,hp,rfl⟩ := unpack hx
  obtain ⟨b,hb,q,hq,rfl⟩ := unpack hy
  have comm (u : Point) (hu : u ∈ marks) (v : Point) (t : Fin 3) :
      turn t (move k u v) = move k (turn t u) (turn t v) := by
    have s : sign (turn t u) = sign u := by
      obtain ⟨_,_,_,f⟩ := mem.mp (mark_ok hu)
      unfold sign turn
      rw [(f (0+t)).2,(f 0).2]
    funext i
    change sign u * v (i+t) + (k:ℤ)*(u (i+t)-sign u) = sign (turn t u) * v (i+t) + (k:ℤ)*(u (i+t)-sign (turn t u))
    rw [s]
  rw [comm a ha,comm b hb] at e
  have f := separate (turns (mark_ok ha) j) (turns (mark_ok hb) l)
    (turns hp j) (turns hq l) e
  have key : ∀ u ∈ marks, ∀ v ∈ marks, ∀ i t : Fin 3,
      turn i u = turn t v → i = t := by
    simp only [marks,forall_mem_insert,mem_singleton,forall_eq]
    decide
  exact key a ha b hb j l f
end Tile
