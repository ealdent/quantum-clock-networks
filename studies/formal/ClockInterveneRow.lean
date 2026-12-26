import Formal.ClockInterveneStationary

/-! A dimension-independent stability estimate starts with two small
integer lookups. We keep all degeneracies of the nine-site Hamiltonian. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Finset

def rowCost (p : Core) : ℤ := ∑ q : Core, (|u p q| + |v p q|)

set_option maxHeartbeats 3000000 in
theorem paired_cost : ∀ p : Core, rowCost p + rowCost (!p.1, p.2) ≤ 177870 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem symmetric_cost : ∀ p q : Core, u p q = -u q p ∧ v p q = v q p := by
  decide +kernel

theorem invert_idle (d e : Bool) (x y : Bits) : idle d e x y = idle d e y x := by
  simp only [idle, Bool.beq_comm]
  cases x B <;> cases y B <;> cases e <;> rfl

theorem skew_witness (d e : Bool) (x y : Bits) : witness d e x y = - witness d e y x := by
  obtain ⟨a,b⟩ := symmetric_cost (core d x) (core d y)
  rw [witness,witness,invert_idle]
  split
  · cases h : x (source d) <;> cases k : y (source d) <;>
      simp [cell,a,b]
  · simp

def key (d : Bool) (y : Bits) := (y (source d), core d y)

theorem key_injective (d e : Bool) (x : Bits) :
    Set.InjOn (key d) ↑(univ.filter fun y => idle d e x y = true) := by
  intro y hy z hz t
  simp [idle] at hy hz
  cases d <;> simp [key,core,source] at hy hz t <;>
    funext i <;> cases i <;> grind

theorem cost_route (d e : Bool) (x : Bits) :
    ∑ y, |witness d e x y| ≤ rowCost (core d x) := by
  let f : Bool × Core → ℤ := fun p => |cell (x (source d)) p.1 (core d x) p.2|
  let s := univ.filter fun y => idle d e x y = true
  calc
    _ = ∑ y ∈ s, f (key d y) := by
      simp only [s,sum_filter,f,key,witness]
      exact sum_congr rfl fun y _ => by split <;> simp
    _ = ∑ p ∈ s.image (key d), f p := (sum_image (key_injective d e x)).symm
    _ ≤ ∑ p, f p := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      cases h : x (source d) <;> simp [f,cell,h,add_comm]

def cost (e : Bool) (x y : Bits) : ℝ :=
  (↑(|witness false e x y| + |witness true e x y|) : ℝ)

theorem cost_symm (e : Bool) (x y : Bits) : cost e x y = cost e y x := by
  simp only [cost,skew_witness false e x y,skew_witness true e x y,abs_neg]

theorem cost_nonneg (e : Bool) (x y : Bits) : 0 ≤ cost e x y := by
  unfold cost
  positivity

theorem cost_bound (e : Bool) (x : Bits) : ∑ y, cost e x y ≤ 177870 := by
  simp only [cost,← Int.cast_sum,sum_add_distrib]
  have h := add_le_add (cost_route false e x) (cost_route true e x)
  have m : rowCost (core false x) + rowCost (core true x) ≤ 177870 := by
    simpa [core] using paired_cost (core false x)
  exact_mod_cast (h.trans m)

end ClockNetwork.Intervene.Relay
