import TorusShellFock

/-! # Joint bounds for arbitrary finite collections of distinct oscillators -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open Function
variable {ι J : Type}

def box (e : J ↪ ι) (c : J → (ι → ℂ) → ℂ) (r : J → ℝ) (s : Finset J) : Set (ι → ℂ) :=
  {y | ∀ j ∈ s, y (e j) ∈ Metric.closedBall (c j y) (r j)}

theorem box_meas (e : J ↪ ι) {c : J → (ι → ℂ) → ℂ} (hc : ∀ j, Measurable (c j))
    (r : J → ℝ) (s : Finset J) : MeasurableSet (box e c r s) := by
  rw [show box e c r s = ⋂ j ∈ s, tube (e j) (c j) (r j) by ext; simp [box,tube]]
  exact s.measurableSet_biInter (fun j _ => tube_meas (e j) (hc j) _)

theorem factor_nonneg (r : ℝ) : 0 ≤ 1 - Real.exp (-r^2) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

/-- Centers may depend jointly on all modes except the selected ones.
The state may have arbitrary occupation tails and entanglement. -/
theorem product [DecidableEq ι] (x : Fock ι) (e : J ↪ ι)
    {c : J → (ι → ℂ) → ℂ} (hc : ∀ j, Measurable (c j))
    (hc' : ∀ j i y z, c j (update y (e i) z) = c j y)
    {r : J → ℝ} (hr : ∀ j, 0 ≤ r j) (s : Finset J) :
    prob x (box e c r s) ≤ (∏ j ∈ s, (1 - Real.exp (-(r j)^2))) * ‖x‖^2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show box e c r ∅ = univ by ext; simp [box],prob,setIntegral_univ,resolution_sq,
      Finset.prod_empty,one_mul]
  | @insert i s hi ih =>
    have hbox : box e c r (insert i s) = box e c r s ∩ tube (e i) (c i) (r i) := by
      ext y
      simp [box,tube,and_comm]
    have hb (y : ι → ℂ) (z : ℂ) : update y (e i) z ∈ box e c r s ↔ y ∈ box e c r s := by
      have he (j) (hj : j ∈ s) : e j ≠ e i := by
        intro h
        exact hi ((e.injective h) ▸ hj)
      change (∀ j ∈ s, update y (e i) z (e j) ∈ Metric.closedBall
        (c j (update y (e i) z)) (r j)) ↔ _
      constructor
      · intro h j hj
        simpa [update_of_ne (he j hj),hc'] using h j hj
      · intro h j hj
        rw [update_of_ne (he j hj),hc']
        exact h j hj
    rw [hbox,Finset.prod_insert hi,mul_assoc]
    exact (conditional x _ (box_meas e hc r s) hb (hc i) (hc' i i) (hr i)).trans
      (mul_le_mul_of_nonneg_left ih (factor_nonneg _))

#print axioms product

end ADM.Quantum.AntiWick.Infinite.Shell
