import LapseShellLocal

/-! # Weights for summing the adjacent-mode inequalities -/
noncomputable section
namespace ADM.LapseShell.Budget
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

abbrev Mode := Index 3
abbrev Axis := Fin 3
variable {k : Mode} {i : Axis} {r u v p q x y A C b : ℝ}

/-- The nonsummable borderline weight and its square. -/
def cost (r : ℝ) := 1/r^3
def weight (r : ℝ) := 1/r^6

theorem cost_pos (hr : 0 < r) : 0 < cost r := by unfold cost; positivity

theorem weight_pos (hr : 0 < r) : 0 < weight r := by unfold weight; positivity

theorem weight_cost (hr : 1 ≤ r) : weight r ≤ cost r := by
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ hr (by decide : 3 ≤ 6)

theorem gain (hr : 1 ≤ r) :
    (8*r+41) * weight (r+1) ≤ (8*r-1) * weight r := by
  unfold weight
  have hh : 0 < r := by linarith
  field_simp
  linarith only [hr,pow_nonneg hh.le 2,pow_nonneg hh.le 3,pow_nonneg hh.le 4,
    pow_nonneg hh.le 5,pow_nonneg hh.le 6]

def share (k : Mode) (i : Axis) : ℝ := (k i:ℝ)/(rank k:ℝ)
def route (k : Mode) (i : Axis) : ℝ := ((k i:ℝ)+1)/height k

theorem share_nonneg (k : Mode) (i : Axis) : 0 ≤ share k i := by unfold share; positivity

theorem share_next (k : Mode) (i : Axis) : share (next k i) i = route k i := by
  rw [share,rank_next,route,next,Pi.add_apply,Pi.single_eq_same,height]
  push_cast
  rfl

theorem route_interval (k : Mode) (i : Axis) : route k i ∈ Icc (0:ℝ) 1 := by
  have h := height_pos k
  have hk : k i ≤ rank k := Finset.single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [route,Set.mem_Icc,div_le_iff₀ h,one_mul]
  exact ⟨by positivity,add_le_add_right (Nat.cast_le.mpr hk) _⟩
#print axioms cost_pos
#print axioms weight_pos
#print axioms weight_cost
#print axioms gain
#print axioms share_nonneg
#print axioms share_next
#print axioms route_interval

end ADM.LapseShell.Budget
