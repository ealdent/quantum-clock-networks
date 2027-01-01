import TorusOsgoodBudget
import TorusOsgoodPoisson

/-! # A uniform dimension-free bound for the actual anti-Wick commutator -/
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

variable {h b d : ℝ} {S : Finset κ} {F G : Symbol2 κ}

/-- The full operator estimate, with or without the high derivative cost.
When omitting high derivatives, it suffices that the second symbol be
constant in the high coordinates. -/
theorem antiWick_bound (hh : 0 < h) (hb : 0 ≤ b) (hd : 0 ≤ d)
    {high : Bool} (ha : high = false → Cyl S G)
    (hf : ∀ z, cost S high F z ≤ h*b^2)
    (hg : ∀ z, cost S high G z ≤ h*d^2) :
    ‖bracket h F.op G.op - (poisson h F G).op‖ ≤ 2*b*d := by
  have hc : Cancel (bands S) high F.env.level G.env.level := by
    intro r he hr x y
    rw [(ha he).level r hr y,inner_zero_right]
  have hr := real_levels S G F
  rw [rawProduct_comm G F] at hr
  exact commutator_bound hh hb hd (real_budget S high F hf) (real_budget S high G hg)
    hc (real_levels S F G) hr (poisson_asymmetry hh F G)

theorem hess_budget (hb : ∀ z, secondCost S F z ≤ h^2*b^2) :
    HessianBound (bands S) h b F.env.level := by
  intro x t
  have hq := second_sum S F x
  exact (hq.summable.sum_le_tsum t (fun r _ =>
    mul_nonneg ((bands S).pairs_nonneg r) (sq_nonneg _))).trans
      (hq.tsum_eq.le.trans (meanSq_bound (second_sq S F x).1 hb))

/-- O(ℏ), paying only for the second derivative sums on the chosen
inner section. The generator is allowed to depend on every coordinate. -/
theorem fixed_test (hh : 0 < h) (hb : 0 ≤ b) (hd : 0 ≤ d) (hG : Cyl S G)
    (hf : ∀ z, secondCost S F z ≤ h^2*b^2) (hg : ∀ z, secondCost S G z ≤ h^2*d^2) :
    ‖bracket h F.op G.op - (poisson h F G).op‖ ≤ b*d*h := by
  have hr := real_levels S G F
  rw [rawProduct_comm G F] at hr
  exact low_commutator hh hb hd (hess_budget hf) (hess_budget hg) hG.level
    (real_levels S F G) hr (poisson_asymmetry hh F G)

#print axioms antiWick_bound
#print axioms fixed_test
end ADM.Quantum.Osgood
