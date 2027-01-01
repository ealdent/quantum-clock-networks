import ModularTime.AreaLawWidths
import ModularTime.AreaDateBarrier

/-! When every possible answer is confined to q indices, the interior operator gives
the exact finite Dirichlet lower bound including both endpoints. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Angles
open Real Finset MeasureTheory Read
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] {q : ℕ} {d : ℝ} {v : ℕ → E}

def halfStep (q : ℕ) := π/(2*((q:ℝ)+1))

theorem halfStep_pos (q : ℕ) : 0 < halfStep q := by
  unfold halfStep
  positivity

theorem inner_dirichlet (hq : 0 < q) (hd : 0 < d) (hu : d < halfStep q)
    (h0 : v 0=0) (hf : v (q+1)=0) :
    4*sin d^2*Date.mass q v ≤ Date.difference q v := by
  have hb : 0 < d*q := by positivity
  have ha : d*q+d < π/2 := by
    unfold halfStep at hu
    rw [lt_div_iff₀ (by positivity)] at hu
    linarith
  apply le_trans _ (Date.ratio_sum (Date.edge_positive hb hd ha 0) h0 hf)
  rw [Date.mass,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [Date.edge_law hb hd ha (N:=q) rfl,if_pos ⟨Nat.zero_le _,by simpa using hi⟩]

theorem dirichlet (hq : 0 < q) (h0 : v 0=0) (hf : v (q+1)=0) :
    4*sin (halfStep q)^2*Date.mass q v ≤ Date.difference q v := by
  have hc : Continuous fun d : ℝ => 4*sin d^2*Date.mass q v := by fun_prop
  apply le_of_tendsto (hc.continuousWithinAt (s:=Set.Iio (halfStep q))).tendsto
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (halfStep_pos q))] with d hd hu
  exact inner_dirichlet hq hu hd h0 hf

end ModularTime.Gowdy.HistoryReader.Angles
