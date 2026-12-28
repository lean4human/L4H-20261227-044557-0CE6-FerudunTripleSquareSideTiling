import Rotate
namespace Tile
open Finset

lemma base_size (k : ℕ) : (base k).card = 3*k^2 := by
  have dis (a b : Point) (ha : a ∈ marks) (hb : b ∈ marks) (ne : a ≠ b) :
      Disjoint (block k a) (block k b) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,e⟩ := mem_image.mp hy
    exact ne (separate (mark_ok ha) (mark_ok hb) hp hq e.symm)
  have a : A ∈ marks := by simp [marks]
  have b : B ∈ marks := by simp [marks]
  have c : C ∈ marks := by simp [marks]
  have f (x : Point) : (block k x).card = k^2 :=
    (card_image_of_injective _ (inject k x)).trans (size k)
  rw [base,card_union_of_disjoint (disjoint_union_left.mpr
    ⟨dis A C a c (by decide),dis B C b c (by decide)⟩),
    card_union_of_disjoint (dis A B a b (by decide)),f,f,f]
  omega

abbrev Key := Point × Fin 3
def keys (k : ℕ) := cells k ×ˢ (univ : Finset (Fin 3))
def place (k : ℕ) (a : Key) (p : Point) := move (3*k) a.1 (turn a.2 p)
def piece (k : ℕ) (a : Key) := (base k).image (place k a)

lemma local_cell {k : ℕ} {x : Point} (hx : x ∈ base k) (j : Fin 3) :
    turn j x ∈ cells (3*k) := by
  obtain ⟨a,ha,p,hp,rfl⟩ := unpack hx
  exact turns (inside (mark_ok ha) hp) j

lemma in_piece {k : ℕ} {a : Key} (ha : a ∈ keys k) {x : Point} (hx : x ∈ piece k a) :
    x ∈ cells (3*k^2) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  rw [show 3*k^2 = k*(3*k) by ring]
  exact inside (mem_product.mp ha).1 (local_cell hp a.2)

lemma uniq {k : ℕ} {a b : Key} (ha : a ∈ keys k) (hb : b ∈ keys k)
    {x : Point} (hx : x ∈ piece k a) (hy : x ∈ piece k b) : a = b := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,e⟩ := mem_image.mp hy
  unfold place at e
  have z := separate (mem_product.mp ha).1 (mem_product.mp hb).1
    (local_cell hp a.2) (local_cell hq b.2) e.symm
  rw [← z] at e
  exact Prod.ext z (distinct hp hq (inject _ _ e.symm))

lemma piece_size (k : ℕ) (a : Key) : (piece k a).card = 3*k^2 := by
  have h : Function.Injective (place k a) :=
    (inject (3*k) a.1).comp (rotinj a.2)
  exact (card_image_of_injective _ h).trans (base_size k)
lemma piece_connected (k : ℕ) (hk : 1 ≤ k) (z : Key) :
    ferudunConnected (piece k z) := by
  obtain ⟨ne,cut⟩ := base_connected k hk
  refine ⟨ne.image _,?_⟩
  intro t sub u proper
  let a := (base k).filter (fun x => place k z x ∈ t)
  have an : a.Nonempty := by
    obtain ⟨y,hy⟩ := u
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub hy)
    exact ⟨x,mem_filter.mpr ⟨hx,hy⟩⟩
  have ap : a ≠ base k := by
    intro he
    apply proper
    apply Subset.antisymm sub
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have : x ∈ a := he.symm ▸ hx
    exact (mem_filter.mp this).2
  obtain ⟨x,hx,y,hy,out,h⟩ := cut a (filter_subset _ _) an ap
  exact ⟨_,(mem_filter.mp hx).2,_,mem_image_of_mem _ hy,
    fun e => out (mem_filter.mpr ⟨hy,e⟩),adj (3*k) z.1 (edge h z.2)⟩
end Tile
