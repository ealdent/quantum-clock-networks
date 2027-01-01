import TorusOsgoodPacket
import TorusOsgoodOrder
import TorusOsgoodLift

/-! # The sharper expected derivative cost in any positive state -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
open AntiWick.Infinite (analyze law plane density coeff mode)
open Bargmann (mono)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 650000
variable {κ : Type}

open AntiWick.Infinite (factorials)
variable [Fintype κ] [DecidableEq κ]

open AntiWick.Infinite (operator_inner analyze_basis mode_ae resolution_sq)

open TorusAtlas.Uncertainty (Expectation)

def totalCap (S : Finset κ) (F : Symbol2 κ) : ℝ := (∑ i, (F.grad i).cap^2) +
  (∑ i ∈ S, ∑ j ∈ S, (F.hess i j).cap^2)/2

theorem cost_bounds (S : Finset κ) (high : Bool) (F : Symbol2 κ) (z : κ → ℂ) :
    0 ≤ cost S high F z ∧ cost S high F z ≤ totalCap S F := by
  have ha : ∑ i ∈ Sᶜ, ‖(F.grad i).val z‖^2 ≤ ∑ i, (F.grad i).cap^2 :=
    (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((F.grad i).bounded z) 2)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
  have hb : secondCost S F z ≤ ∑ i ∈ S, ∑ j ∈ S, (F.hess i j).cap^2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((F.hess i j).bounded z) 2
  constructor
  · unfold cost firstCost secondCost
    split <;> positivity
  exact add_le_add (by split; exact ha; positivity)
    (div_le_div_of_nonneg_right hb (by norm_num))

/-- The unscaled raw derivative cost is divided by ℏ to give D_h. -/
def costProbe (S : Finset κ) (high : Bool) (F : Symbol2 κ) (h : ℝ) : Probe κ where
  value z := cost S high F z / h
  measurable := by
    have f : Measurable (firstCost Sᶜ F) :=
      Finset.measurable_sum _ fun i _ => (F.grad i).measurable.norm.pow_const _
    have g : Measurable (secondCost S F) := Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => (F.hess i j).measurable.norm.pow_const _
    cases high
    · exact (measurable_const.add (g.div_const _)).div_const _
    · exact (f.add (g.div_const _)).div_const _
  cap := totalCap S F / |h|
  bounded z := by
    rw [abs_div,abs_of_nonneg (cost_bounds S high F z).1]
    exact div_le_div_of_nonneg_right (cost_bounds S high F z).2 (abs_nonneg _)

theorem cost_probe_mean (S : Finset κ) (high : Bool) (F : Symbol2 κ) (x : Fock κ) (h : ℝ) :
    expect (costProbe S high F h).op x = meanSq x (cost S high F)/h := by
  rw [expect,Probe.op,AntiWick.Infinite.diagonal,Complex.ofReal_re]
  simp only [costProbe,div_mul_eq_mul_div,integral_div,meanSq]

theorem cost_probe_positive (S : Finset κ) (high : Bool) (F : Symbol2 κ) (x : Fock κ)
    {h : ℝ} (hh : 0 < h) : 0 ≤ expect (costProbe S high F h).op x := by
  rw [cost_probe_mean]
  exact div_nonneg (integral_nonneg fun z =>
    mul_nonneg (cost_bounds _ _ _ z).1 (sq_nonneg _)) hh.le

theorem order_commutator {F G : Symbol2 κ} {S : Finset κ} {h : ℝ} {high : Bool}
    (hh : 0 < h) (ha : high = false → Cyl S G) (x : Fock κ) :
    |expect (bracket h F.op G.op - (poisson h F G).op) x| ≤
      2 * (Real.sqrt (expect (costProbe S high F h).op x) *
        Real.sqrt (expect (costProbe S high G h).op x)) := by
  refine ((Complex.abs_re_le_norm _).trans
    (packet_commutator (F:=F) hh ha x)).trans (le_of_eq ?_)
  have hn := (Real.sqrt_pos.mpr hh).ne'
  rw [cost_probe_mean,cost_probe_mean,Real.sqrt_div' _ hh.le,Real.sqrt_div' _ hh.le,
    div_mul_div_comm,Real.mul_self_sqrt hh.le]
  ring

theorem mixed_commutator {F G : Symbol2 κ} {S : Finset κ} {h : ℝ} {high : Bool}
    (hh : 0 < h) (ha : high = false → Cyl S G) (σ : Expectation (Fock κ)) :
    |σ.read (bracket h F.op G.op - (poisson h F G).op)| ≤
      2 * (Real.sqrt (σ.read (costProbe S high F h).op) *
        Real.sqrt (σ.read (costProbe S high G h).op)) :=
  positive_bound σ _ _ _ (fun x => cost_probe_positive _ _ _ x hh)
    (fun x => cost_probe_positive _ _ _ x hh) (order_commutator hh ha)

#print axioms cost_probe_mean
#print axioms mixed_commutator
end ADM.Quantum.Osgood
