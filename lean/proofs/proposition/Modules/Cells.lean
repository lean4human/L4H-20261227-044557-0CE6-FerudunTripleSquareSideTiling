import Target
import Mathlib

namespace Tile
abbrev Point := Fin 3 → ℤ

def encode (p : ℕ × ℕ) (k : ℕ) : Point :=
  if p.1+p.2 < k then
    ![3*(p.1 : ℤ)+1,3*(p.2 : ℤ)+1,3*(k : ℤ)-3*p.1-3*p.2-2]
  else
    ![3*(k : ℤ)-3*p.1-1,3*(k : ℤ)-3*p.2-1,3*p.1+3*p.2+2-3*(k : ℤ)]

def cells (k : ℕ) : Finset Point :=
  ((Finset.range k) ×ˢ (Finset.range k)).image (fun p => encode p k)

theorem encoding (p : ℕ × ℕ) (k : ℕ) (a : p.1 < k) (b : p.2 < k) :
    ferudunCell k (encode p k) := by
  unfold encode
  split
  · refine ⟨?_,1,.inl rfl,?_⟩
    · simp; omega
    · intro i; fin_cases i <;> simp; omega
  · refine ⟨?_,2,.inr rfl,?_⟩
    · simp; omega
    · intro i; fin_cases i <;> simp <;> omega

theorem mem {k : ℕ} {x : Point} : x ∈ cells k ↔ ferudunCell k x := by
  simp only [cells,Finset.mem_image,Finset.mem_product,Finset.mem_range]
  constructor
  · rintro ⟨p,⟨a,b⟩,rfl⟩
    exact encoding p k a b
  · rintro ⟨h,r,hr,t⟩
    have u := t 0
    have v := t 1
    have w := t 2
    rcases hr with rfl|rfl
    · refine ⟨((x 0 / 3).toNat,(x 1 / 3).toNat),⟨by simp;omega,by simp;omega⟩,?_⟩
      funext i
      unfold encode
      rw [ite_eq_left (by simp;omega)]
      fin_cases i <;> simp <;> omega
    · refine ⟨(((k : ℤ)-1-x 0 / 3).toNat,((k : ℤ)-1-x 1 / 3).toNat),
        ⟨by simp;omega,by simp;omega⟩,?_⟩
      funext i
      unfold encode
      rw [ite_eq_right (by simp;omega)]
      fin_cases i <;> simp <;> omega

theorem size (k : ℕ) : (cells k).card = k^2 := by
  unfold cells
  rw [Finset.card_image_of_injOn,Finset.card_product,Finset.card_range,pow_two]
  intro p _ q _ e
  have a := congrFun e 0
  have b := congrFun e 1

  change encode p k 0 = encode q k 0 at a
  change encode p k 1 = encode q k 1 at b
  unfold encode at a b
  split_ifs at a b <;> simp at a b <;> apply Prod.ext <;> omega
end Tile
