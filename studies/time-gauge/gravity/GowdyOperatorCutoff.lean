import GowdyOperatorForm

/-!
# Single-site operators and mode cutoffs on the physical core
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Renorm Filter Finset
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

open UV (freq)

def silent : Form := ⟨0,0,0⟩

theorem silent_pair : silent.pair = 0 := by apply Complex.ext <;> simp [silent,Form.pair]

theorem silent_action (w : Modes) (i : ℕ) : localAct silent 0 w i = 0 := by
  have h₁ (x : H) : ket₂ 0 x = 0 := map_zero (slot₁ x)
  have h₂ (x : H) : ket₂ x 0 = 0 := map_zero (slot₂ x)
  simp [localAct,siteEnergy,Packet.energy_action,silent,h₁,h₂]

def atSite (i : ℕ) (F : Form) (c : ℝ) : Prescription where
  F j := if j = i then F else silent
  c j := if j = i then c else 0
  scalar := by
    apply HasSum.summable (hasSum_sum_of_ne_finset_zero (s := {i}) ?_)
    intro j hj
    simp only [mem_singleton] at hj
    simp [hj,silent,Form.mean]
  pair := by
    apply HasSum.summable (hasSum_sum_of_ne_finset_zero (s := {i}) ?_)
    intro j hj
    simp only [mem_singleton] at hj
    simp [hj,silent_pair]

theorem atSite_act (i : ℕ) (F : Form) (c : ℝ) (w : Modes) :
    (atSite i F c).act w = localAct F c w i := by
  rw [Prescription.act,tsum_eq_single i]
  · simp [Prescription.term,atSite]
  · intro j hj
    simp [Prescription.term,atSite,hj,silent_action]

theorem atSite_packet (i : ℕ) (F : Form) (c : ℝ) (w : Modes) :
    (atSite i F c).evaluate (packet w) = avgMap (localAct F c w i) := by
  rw [Prescription.evaluate_packet,atSite_act]

def oscillator (s t : ℝ) (i : ℕ) :=
  atSite i (raw (freq i) s t) (counter (freq i) t)

def truncate (s t : ℝ) (N : ℕ) : test →ₗ[ℂ] fixed :=
  ∑ i ∈ range N, (oscillator s t i).evaluate

theorem truncate_apply (s t : ℝ) (N : ℕ) (x : test) :
    truncate s t N x = ∑ i ∈ range N, (oscillator s t i).evaluate x :=
  LinearMap.sum_apply _ _ _

theorem truncate_symmetric (s t : ℝ) (N : ℕ) (x y : test) :
    ⟪x.val,truncate s t N y⟫_ℂ = ⟪truncate s t N x,y.val⟫_ℂ := by
  rw [truncate_apply,truncate_apply,inner_sum,sum_inner]
  refine sum_congr rfl fun i _ => ?_
  exact (oscillator s t i).physical_symmetric
    (Submodule.inclusion (oscillator s t i).test_le x)
    (Submodule.inclusion (oscillator s t i).test_le y)

variable {s a t : ℝ}

theorem rate_series_test (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x y : test) :
    HasSum (fun i => ⟪x.val,(oscillator s t i).evaluate y⟫_ℂ) (rate s a t x y) := by
  refine test_induction (P := fun z =>
    HasSum (fun i => ⟪x.val,(oscillator s t i).evaluate z⟫_ℂ) (rate s a t x z)) y ?_ ?_ ?_ ?_
  · intro w
    simpa only [oscillator,atSite_packet,rateTerm] using rate_series hs ha ht x w
  · simp only [map_zero,inner_zero_right,rate,deriv_const',hasSum_zero]
  · intro u v hu hv
    have h := (rate_deriv hs ha ht x u).add (rate_deriv hs ha ht x v)
    simp only [map_add,inner_add_right,rate]
    rw [show deriv (fun b => ⟪x.val,motion s a b u⟫_ℂ + ⟪x.val,motion s a b v⟫_ℂ) t =
      rate s a t x u + rate s a t x v from h.deriv]
    exact hu.add hv
  · intro c u hu
    have h := (rate_deriv hs ha ht x u).const_mul c
    simp only [map_smul,inner_smul_right,rate]
    rw [h.deriv]
    exact hu.mul_left c

theorem truncate_matrix_limit (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (x y : test) :
    Tendsto (fun n => ⟪x.val,truncate s t n y⟫_ℂ) atTop (𝓝 (rate s a t x y)) := by
  simp only [truncate_apply,inner_sum]
  exact (rate_series_test hs ha ht x y).tendsto_sum_nat

theorem rate_independent {b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (x y : test) : rate s a t x y = rate s b t x y :=
  (rate_series_test hs ha ht x y).unique (rate_series_test hs hb ht x y)

#print axioms atSite_act
#print axioms atSite_packet
#print axioms truncate_apply
#print axioms truncate_symmetric
#print axioms rate_series_test
#print axioms truncate_matrix_limit
#print axioms rate_independent
end ADM.Gowdy.Operator
