import SliceTileUnity

/-! # Uniform finite overlap of all active clock cells -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
variable {x y : ℝ} {i j : ℤ} {n : ℕ}

def cells (n : ℕ) (x : ℝ) : Finset ℤ :=
  Finset.Icc (⌊pos (n+1) x⌋-6) (⌊pos (n+1) x⌋+7)

def strip (n : ℕ) (x : ℝ) : Finset (ℤ × ℤ) := cells n x ×ˢ cells n x

theorem strip_card (n : ℕ) (x : ℝ) : (strip n x).card = 196 := by
  have h : (cells n x).card = 14 := by
    rw [cells,Int.card_Icc]
    omega
  rw [strip,Finset.card_product,h]


theorem in_strip (hd : detail i j ≠ 0)
    (ha : weight (n+1) i x ≠ 0 ∨ weight (n+1) j x ≠ 0) :
    (i,j) ∈ strip n x := by
  have h : i ∈ nodes (pos (n+1) x) ∨ j ∈ nodes (pos (n+1) x) :=
    ha.imp (fun h => nodes_mem h) (fun h => nodes_mem h)
  simp only [nodes,Finset.mem_insert,Finset.mem_singleton] at h
  have hh := abs_le.mp (detail_support hd).2
  simp only [strip,cells,Finset.mem_product,Finset.mem_Icc]
  omega

def live (n : ℕ) (p : ℤ × ℤ) (x : ℝ) :=
  detail p.1 p.2 ≠ 0 ∧ (weight (n+1) p.1 x ≠ 0 ∨ weight (n+1) p.2 x ≠ 0)

theorem live.mem {p : ℤ × ℤ} (h : live n p x) : p ∈ strip n x :=
  in_strip h.1 h.2

theorem live.time {p : ℤ × ℤ} (h : live n p x) :
    x ∈ Icc (anchor (n+1) p.1 p.2) (anchor (n+1) p.1 p.2 + 4*size n) := by
  rcases h with ⟨hd,he|he⟩
  · exact within_tile hd he
  · rw [anchor_swap]
    exact within_tile ((detail_swap _ _).trans_ne hd) he

theorem live.base {p : ℤ × ℤ} (h : live n p x) (hx : |x| ≤ 1) :
    |anchor (n+1) p.1 p.2| ≤ 5 := by
  obtain ⟨ha,hb⟩ := h.time
  obtain ⟨hc,hd⟩ := abs_le.mp hx
  rw [abs_le]
  constructor <;> linarith [size_le n]
#print axioms strip_card
#print axioms in_strip
#print axioms live.mem
#print axioms live.time
#print axioms live.base

end Mesh

end ADM.Slice
