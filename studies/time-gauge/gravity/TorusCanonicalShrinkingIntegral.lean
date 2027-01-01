import TorusCanonicalShrinkingBase

/-! # Uniform-prior cost of misclassifying a displayed bin -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
open Filter Set MeasureTheory
open scoped Classical Topology InnerProductSpace ENNReal Real
open ADM.Gowdy.History (Dynamics Kin tests)
open AntiWick.Infinite (End neutral)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Pair.Sample (IsPOVM ev)
open Pair.History (Experiment result valid_result record regular_flow uniform_prob
  uniform_window Concentrates BinLaw miss averaged observable_inner mismatch mismatch_meas uniform)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c a h ε C D N r l x : ℝ} {u : Atlas s c} (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (w : Window u a) {n : ℝ → ℕ}

variable {v : ℝ → ↥neutral} {E : (h : ℝ) → Fin (n h) → End}
  {d : (h : ℝ) → Fin (n h) → ℝ} {μ : Measure ℝ}
  {keep : (h : ℝ) → Fin (n h) → Prop} {g : ℝ → ℝ} {B : Set ℝ}


namespace Shrinking

/-- Integration of the true crossing error against normalized volume. This
works for every pair of endpoints, even when they are outside the window. -/
theorem crossing {Q : Experiment} (H : Q.Valid) (ha : 0 < a)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hN : 0 < N)
    (ht : ∀ t : ℝ, |t| ≤ a → ∀ ε : ℝ, 0 < ε → Q.tail ε t ≤ C/(N*ε^2) + D/N)
    (l r : ℝ) :
    (Q.joint (Pair.History.uniform a)).real (Pair.History.mismatch (Icc l r)) ≤
      boundaryCost a N C D / a := by
  letI := uniform_prob ha
  have hi (y : ℝ) : Integrable (wall N y) (volume.restrict (Icc (-a) a)) :=
    (wall_cont hN y).continuousOn.integrableOn_Icc
  have hsum : Integrable (fun t => wall N l t + wall N r t) (volume.restrict (Icc (-a) a)) :=
    (hi l).add (hi r)
  have hcost : (∫ t in Icc (-a) a, Q.likelihood (Pair.History.mismatch (Icc l r)) t) ≤
      (∫ t in Icc (-a) a, (C+1) * (wall N l t + wall N r t) + D/N) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => (H.likelihood_range _ t).1)
      ((hsum.const_mul _).add (integrable_const _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
    exact walls H hC hD hN l r t (ht t (abs_le.mpr ht'))
  rw [integral_add (hsum.const_mul _) (integrable_const _),integral_const_mul,
    integral_add (hi l) (hi r), setIntegral_const,smul_eq_mul,
    Real.volume_real_Icc_of_le (by linarith : -a ≤ a)] at hcost
  rw [H.joint_real (mismatch_meas measurableSet_Icc),Pair.History.uniform,integral_smul_measure,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,← div_eq_inv_mul]
  have hw := mul_le_mul_of_nonneg_left
    (add_le_add (wall_area ha hN l) (wall_area ha hN r)) (by positivity : 0 ≤ C+1)
  calc
    _ ≤ (2*boundaryCost a N C D) / (2*a) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine hcost.trans ((add_le_add_right hw _).trans_eq ?_)
      unfold boundaryCost
      ring
    _ = _ := by field_simp

#print axioms crossing
end Shrinking

theorem crossing_bound (he : IsPOVM (E h)) (hv : ‖v h‖ = 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hN : 0 < N) (ht : TailAt β ρ w v E d h N C D)
    (l r : ℝ) :
    (law β ρ w v E d h).real (Pair.History.mismatch (Icc l r)) ≤ boundaryCost a N C D / a := by
  refine Shrinking.crossing (trial_valid β ρ w v E d he hv) w.pos hC hD hN ?_ l r
  intro t hat ε hε
  rw [trial_tail]
  exact ht ⟨t,hat⟩ ε hε

/-- The displayed bin mass is close to the volume of the scale bin. -/
theorem mass_bound (he : IsPOVM (E h)) (hv : ‖v h‖ = 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hN : 0 < N) (ht : TailAt β ρ w v E d h N C D)
    (hl : -a ≤ l) (hr : r ≤ a) (hlr : l ≤ r) :
    |selected β ρ w v E (Pair.History.uniform a) h (outputs d (Icc l r) h) -
      (r-l)/(2*a)| ≤ boundaryCost a N C D / a := by
  letI := uniform_prob w.pos
  rw [selected_display β ρ w v E d he hv measurableSet_Icc,← Pair.History.uniform_real w.pos hl hr hlr]
  have hp := (trial_valid β ρ w v E d he hv).bin_error
    (μ:=Pair.History.uniform a) (B:=Icc l r) measurableSet_Icc MeasurableSet.univ
  rw [univ_inter] at hp
  exact hp.trans (crossing_bound β ρ w he hv hC hD hN ht l r)

#print axioms crossing_bound
#print axioms mass_bound

end ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
