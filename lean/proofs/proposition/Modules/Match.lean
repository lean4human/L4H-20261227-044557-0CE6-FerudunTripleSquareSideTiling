import Pieces
namespace Tile
open Finset

lemma congr (k : ℕ) (a b : Key) : ferudunCongruent (piece k a) (piece k b) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.addRight (b.2-a.2)
  let e := sign b.1 * sign a.1
  refine ⟨σ,e,fun i => (k:ℤ) * ((b.1 i-sign b.1) - e*(a.1 (σ i)-sign a.1)),?_,?_⟩
  · rcases sgn a.1 with h|h <;> rcases sgn b.1 with g|g <;> simp [e,h,g]
  rw [piece,piece,image_image]
  apply image_congr
  intro x _
  funext i
  have d : σ i + a.2 = i + b.2 := by
    change i+(b.2-a.2)+a.2 = _
    abel
  simp only [Function.comp_apply,place,move,turn,d,Nat.cast_mul,Nat.cast_ofNat]
  rcases sgn a.1 with h|h <;> rcases sgn b.1 with g|g <;> simp only [e,h,g] <;> ring
end Tile
