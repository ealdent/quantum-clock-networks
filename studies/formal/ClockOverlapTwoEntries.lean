import Formal.ClockOverlapInterval

/-! A single undirected comparison in a cycle, with both of its
ordered weights read, determines the entire joint table once its
two marginals are supplied. No unordered counts are needed. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

variable {e : V ≃ V} {J K B : Table V}

/-- A cycle is a spatial description of the support. -/
def OnCycle (e : V ≃ V) (K : Table V) :=
  ∀ i j, j ≠ e i → j ≠ e.symm i → K i j = 0

/-- Two proposed tables can be inhomogeneous. They agree separately
on each of the two marginals. -/
structure Same (e : V ≃ V) (B K : Table V) : Prop where
  left : OnCycle e B
  right : OnCycle e K
  first : ∀ i, row K i = row B i
  last : ∀ j, ∑ i, K i j = ∑ i, B i j

def delta (e : V ≃ V) (B K : Table V) (x : V) := K x (e x) - B x (e x)

theorem split_row (d : ∀ i, e i ≠ e.symm i) (s : OnCycle e K) (i : V) :
    row K i = K i (e i) + K i (e.symm i) := by
  unfold row
  rw [← sum_subset (subset_univ ({e i,e.symm i} : Finset V))]
  · rw [sum_pair (d i)]
  · intro j _ t
    simp only [mem_insert,mem_singleton,not_or] at t
    exact s _ _ t.1 t.2

omit [Fintype V] in
theorem reverse (s : OnCycle e K) : OnCycle e (fun i j => K j i) := by
  intro i j a b
  exact s j i (fun t => b (e.symm_apply_eq.mpr t).symm)
    (fun t => a (e.apply_eq_iff_eq_symm_apply.mpr t).symm)

variable (d : ∀ i, e i ≠ e.symm i) (h : Same e B K)
include d h

theorem opposite (x : V) : K x (e.symm x) - B x (e.symm x) = -delta e B K x := by
  have t := h.first x
  rw [split_row d h.right,split_row d h.left] at t
  unfold delta
  linarith

theorem twice (x : V) : delta e B K (e (e x)) = delta e B K x := by
  have u : row (fun i j => K j i) (e x) = row (fun i j => B j i) (e x) := h.last _
  rw [split_row d (reverse h.right),split_row d (reverse h.left),e.symm_apply_apply] at u
  have v := opposite d h (e (e x))
  rw [e.symm_apply_apply] at v
  unfold delta at *
  linarith

theorem one_bond (s : Single e) (a x : V) :
    delta e B K x = K a (e a) - B a (e a) ∨
    delta e B K x = -(K (e a) a - B (e a) a) := by
  let p (u : V) := ({delta e B K u,delta e B K (e u)} : Finset ℝ)
  have z (u : V) : p (e u) = p u := by simp only [p,twice d h,Finset.pair_comm]
  have k : delta e B K x ∈ p a := by
    rw [← s.constant p z x a]
    exact mem_insert_self _ _
  simp only [p,mem_insert,mem_singleton] at k
  have r := opposite d h (e a)
  rw [e.symm_apply_apply] at r
  rw [r,neg_neg]
  exact k

theorem determine (s : Single e) (a : V) (u : K a (e a) = B a (e a))
    (v : K (e a) a = B (e a) a) : K = B := by
  have z (x : V) : delta e B K x = 0 := by
    simpa only [u,v,sub_self,neg_zero,or_self] using one_bond d h s a x
  funext i j
  by_cases b : j = e i
  · subst j
    exact sub_eq_zero.mp (z i)
  by_cases c : j = e.symm i
  · subst j
    exact sub_eq_zero.mp (by rw [opposite d h,z,neg_zero])
  rw [h.left i j b c,h.right i j b c]

end ClockNetwork.Overlap.Network
