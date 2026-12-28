import Connect
namespace Tile
open Finset

def sign (z : Point) : ℤ := if z 0 % 3 = 1 then 1 else -1
def move (k : ℕ) (z x : Point) : Point :=
  fun i => sign z * x i + (k : ℤ) * (z i - sign z)
def block (k : ℕ) (z : Point) := (cells k).image (move k z)

lemma sgn (z : Point) : sign z = 1 ∨ sign z = -1 := by
  unfold sign
  split <;> simp

lemma mult {k : ℕ} {z : Point} (hz : z ∈ cells k) (i : Fin 3) :
    3 ∣ z i - sign z := by
  obtain ⟨_,r,e,h⟩ := mem.mp hz
  have a := h 0
  have b := h i
  unfold sign
  split <;> omega

lemma inject (k : ℕ) (z : Point) : Function.Injective (move k z) := by
  intro x y e
  funext i
  have a := congrFun e i
  rcases sgn z with h|h <;> simp [move,h] at a <;> exact a

lemma adj (k : ℕ) (z : Point) {x y : Point} (e : ferudunAdjacent x y) :
    ferudunAdjacent (move k z x) (move k z y) := by
  unfold ferudunAdjacent at *
  rcases sgn z with h|h <;> simp only [move,h] <;> linarith

lemma trans {k : ℕ} {z w : Point} (hz : z ∈ cells k) (hw : w ∈ cells k) :
    ferudunCongruent (block k z) (block k w) := by
  choose b hb using mult hz
  choose c hc using mult hw
  let e := sign w * sign z
  refine ⟨Equiv.refl _,e,fun i => (k : ℤ) * (c i - e*b i),?_,?_⟩
  · rcases sgn z with h|h <;> rcases sgn w with g|g <;> simp [e,h,g]
  rw [block,block,image_image]
  apply image_congr
  intro x _
  funext i
  simp only [Function.comp_apply,Equiv.refl_apply,move,hb i,hc i]
  rcases sgn z with h|h <;> rcases sgn w with g|g <;> simp only [e,h,g] <;> ring

lemma lift_connected (k : ℕ) (hk : 1 ≤ k) (z : Point) :
    ferudunConnected (block k z) := by
  obtain ⟨ne,cut⟩ := connected k hk
  refine ⟨ne.image _,?_⟩
  intro t sub u proper
  let a := (cells k).filter (fun x => move k z x ∈ t)
  have an : a.Nonempty := by
    obtain ⟨y,hy⟩ := u
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub hy)
    exact ⟨x,mem_filter.mpr ⟨hx,hy⟩⟩
  have ap : a ≠ cells k := by
    intro he
    apply proper
    apply Subset.antisymm sub
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have : x ∈ a := he.symm ▸ hx
    exact (mem_filter.mp this).2
  obtain ⟨x,hx,y,hy,out,h⟩ := cut a (filter_subset _ _) an ap
  exact ⟨_,(mem_filter.mp hx).2,_,mem_image_of_mem _ hy,
    fun e => out (mem_filter.mpr ⟨hy,e⟩),adj k z h⟩
end Tile
