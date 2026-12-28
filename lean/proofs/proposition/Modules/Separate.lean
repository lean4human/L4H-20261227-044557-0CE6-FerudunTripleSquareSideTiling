import Grid
namespace Tile
open Finset

lemma interval {k : ℕ} {x : Point} (h : x ∈ cells k) (i : Fin 3) :
    0 < x i ∧ x i < 3*(k : ℤ) := by
  obtain ⟨e,r,_,a⟩ := mem.mp h
  have l := a 0
  have m := a 1
  have u := a 2
  fin_cases i <;> simp <;> omega

lemma locate {k : ℕ} {z x : Point} (hz : z ∈ cells m) (hx : x ∈ cells k)
    (i : Fin 3) : (k : ℤ) * (z i - z i % 3) < move k z x i ∧
      move k z x i < (k : ℤ) * (z i - z i % 3 + 3) := by
  have t := interval hx i
  have d := mult hz i
  rcases sgn z with e|e
  · have a : z i % 3 = 1 := by omega
    simp only [move,e,a]
    constructor <;> linarith
  · have a : z i % 3 = 2 := by omega
    simp only [move,e,a]
    constructor <;> linarith

lemma separate {k : ℕ} {z w x y : Point} (hz : z ∈ cells m) (hw : w ∈ cells m)
    (hx : x ∈ cells k) (hy : y ∈ cells k) (e : move k z x = move k w y) :
    z = w := by
  have a (i : Fin 3) : z i - z i % 3 = w i - w i % 3 := by
    have b := locate hz hx i
    have c := locate hw hy i
    rw [e] at b
    rcases lt_trichotomy (z i - z i % 3) (w i - w i % 3) with p|p|p
    · have v := mul_le_mul_of_nonneg_left
        (show z i - z i % 3 + 3 ≤ w i - w i % 3 by omega) (Int.natCast_nonneg k)
      linarith
    · exact p
    · have v := mul_le_mul_of_nonneg_left
        (show w i - w i % 3 + 3 ≤ z i - z i % 3 by omega) (Int.natCast_nonneg k)
      linarith
  obtain ⟨s,r,_,u⟩ := mem.mp hz
  obtain ⟨t,q,_,v⟩ := mem.mp hw
  have b (i : Fin 3) : z i - r = w i - q := by
    simpa only [(u i).2,(v i).2] using a i
  have c := b 0
  have d := b 1
  have f := b 2
  funext i
  have := b i
  omega

lemma inside {k : ℕ} {z x : Point} (hz : z ∈ cells m) (hx : x ∈ cells k) :
    move k z x ∈ cells (m*k) := by
  obtain ⟨s,_,_,_⟩ := mem.mp hz
  obtain ⟨t,r,a,u⟩ := mem.mp hx
  apply mem.mpr
  constructor
  · simp only [move,Nat.cast_mul]
    linear_combination (k : ℤ) * s + sign z * t
  have pos (i : Fin 3) : 0 < move k z x i := by
    have b := interval hz i
    exact lt_of_le_of_lt (mul_nonneg (by positivity) (by omega)) (locate hz hx i).1
  have res (i : Fin 3) : move k z x i % 3 = (sign z * x i) % 3 := by
    have d := dvd_mul_of_dvd_right (mult hz i) (k : ℤ)
    simp only [move,Int.add_emod,Int.emod_eq_zero_of_dvd d,add_zero,Int.emod_emod]
  rcases sgn z with g|g
  · refine ⟨r,a,fun i => ⟨pos i,?_⟩⟩
    rw [res,g,one_mul,(u i).2]
  · refine ⟨3-r,by omega,fun i => ⟨pos i,?_⟩⟩
    rw [res,g,neg_one_mul]
    have := u i
    omega
end Tile
