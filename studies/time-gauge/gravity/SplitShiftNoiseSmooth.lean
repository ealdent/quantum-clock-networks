import SplitShiftNoiseSpatial

/-! # Continuum lower coefficient for each fixed smooth shift -/
noncomputable section
namespace ADM.Split.ShiftNoise
open SplitLimit SplitWick TorusSpace Finset SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

open Semi (displaced)
variable {n : ℕ}

open Filter
open ShiftFlow (strain)
open EvenNode (DB)

def continuumStrain (X : Vec R) : ℝ :=
  ∑ i, ∑ j, avg ((chart.d i (X j) + chart.d j (X i))^2)

private theorem component_limit (X : Vec R) (i j : I) :
    Tendsto (fun n => mean n ((strain n X i j)^2)) atTop
      (𝓝 (avg ((chart.d i (X j) + chart.d j (X i))^2))) := by
  let e : E := .add (.step (.diff i r1) (.coeff (X j))) (.step (.diff j r1) (.coeff (X i)))
  simp only [sq]
  exact (SplitLimit.Tree.leaf (.mul e e)).limit (0 : SplitADM.Data)

theorem strain_limit (X : Vec R) :
    Tendsto (fun n => mean n (fun x => ∑ i, ∑ j, (strain n X i j x)^2))
      atTop (𝓝 (continuumStrain X)) := by
  have he (n : ℕ) : (fun x : Cell n => ∑ i, ∑ j, (strain n X i j x)^2) =
      ∑ i, ∑ j, (strain n X i j)^2 := by
    funext x
    simp only [Finset.sum_apply, Pi.pow_apply]
  simp only [he, map_sum, continuumStrain]
  exact tendsto_finset_sum _ fun i _ =>
    tendsto_finset_sum _ fun j _ => component_limit X i j

theorem strain_pos (X : Vec R) (i j : I) (y : Point)
    (h : TorusSpace.eval y (chart.d i (X j) + chart.d j (X i)) ≠ 0) :
    0 < continuumStrain X := by
  have hn (a b : I) : 0 ≤ avg ((chart.d a (X b) + chart.d b (X a))^2) := by
    apply ge_of_tendsto (component_limit X a b)
    filter_upwards with n
    rw [mean_eq]
    exact mul_nonneg (inv_nonneg.mpr (count_pos n).le) (sum_nonneg fun x _ => sq_nonneg _)
  apply sum_pos' (fun a _ => sum_nonneg fun b _ => hn a b)
  refine ⟨i, mem_univ _, sum_pos' (fun b _ => hn i b) ⟨j, mem_univ _, ?_⟩⟩
  apply avg_pos_of_point _ (fun x => by rw [map_pow]; exact sq_nonneg _) y
  rw [map_pow]
  exact sq_pos_of_ne_zero h

theorem eventual_lower (X : Vec R) {b : ℝ} (hb : b < continuumStrain X / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ {z : Raw n}, AxialData.Flat z → ∀ (d r : ℝ) (c : ℂ),
      d^2 * b ≤ ‖Finite.embed (Semi.raw [DB r X] d z 1 - c • (1 : Repeat.State))‖^2 := by
  filter_upwards [((strain_limit X).div_const 2).eventually (lt_mem_nhds hb)] with n hn
  intro z hz d r c
  refine le_trans ?_ (lower_scalar hz d r X c)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_lt hn) (sq_nonneg d)

#print axioms continuumStrain
#print axioms strain_limit
#print axioms strain_pos
#print axioms eventual_lower

end ADM.Split.ShiftNoise
