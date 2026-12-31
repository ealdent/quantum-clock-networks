import TorusCanonicalShrinkingIntegral

/-! # Finite conditional accuracy, including one-sided display intervals -/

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


variable {y : ℝ}

/-- The first term is the price of replacing the true scale by the display.
The second term is the error in the flag over the bin, weighted by its prior mass. -/
theorem numerator_bound (he : IsPOVM (E h)) (hv : ‖v h‖ = 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hN : 0 < N) (ht : TailAt β ρ w v E d h N C D)
    (hl : -a ≤ l) (hr : r ≤ a) (hlr : l ≤ r)
    (hk : ∀ t : Reading a, t.val ∈ Icc l r →
      |ev (clockU (atPlanck β h) ρ w t.val (v h))
        (∑ i ∈ Finset.univ.filter (keep h), E h i) - y| ≤ ε) :
    |selected β ρ w v E (Pair.History.uniform a) h ((outputs d (Icc l r) h).filter (keep h)) -
      y * ((r-l)/(2*a))| ≤ boundaryCost a N C D / a + ε * ((r-l)/(2*a)) := by
  letI := uniform_prob w.pos
  let F (t : ℝ) := ev (clockU (atPlanck β h) ρ w t (v h))
    (∑ i ∈ Finset.univ.filter (keep h), E h i)
  have hi : Integrable F (Pair.History.uniform a) := by
    have H := trial_valid β ρ w v E d he hv
    simp only [F,map_sum]
    refine integrable_finset_sum _ fun i _ => ?_
    have hh := H.integrable (μ:=Pair.History.uniform a) i
    simp only [trial,result,read_history] at hh
    exact hh
  have hint : ‖∫ t in Icc l r, F t - y ∂Pair.History.uniform a‖ ≤
      ε * (Pair.History.uniform a).real (Icc l r) := by
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) ?_
    intro t hat
    rw [Real.norm_eq_abs]
    exact hk ⟨t,abs_le.mpr (Icc_subset_Icc hl hr hat)⟩ hat
  rw [integral_sub hi.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul,
    Pair.History.uniform_real w.pos hl hr hlr,Real.norm_eq_abs,mul_comm _ y] at hint
  refine (abs_sub_le _ (∫ t in Icc l r, F t ∂Pair.History.uniform a) _).trans (add_le_add ?_ hint)
  exact (selected_error β ρ w (μ:=Pair.History.uniform a) he hv d keep
    (B:=Icc l r) measurableSet_Icc).trans (crossing_bound β ρ w he hv hC hD hN ht l r)

private theorem ratio_error {z p m b : ℝ} (hm : 0 < m) (he : 0 ≤ ε)
    (hy : |y| ≤ 1) (hw : b ≤ m/2) (hd : |p-m| ≤ b) (hn : |z-y*m| ≤ b + ε*m) :
    0 < p ∧ |z/p-y| ≤ 2*ε + 4*b/m := by
  have hp : m/2 ≤ p := by linarith [(abs_le.mp hd).1]
  have hp' := (half_pos hm).trans_le hp
  have hb : 0 ≤ b := (abs_nonneg _).trans hd
  refine ⟨hp',?_⟩
  rw [div_sub' hp'.ne',abs_div,abs_of_pos hp',div_le_iff₀ hp']
  calc
    _ = |z-y*m + y*(m-p)| := by congr 1;ring
    _ ≤ |z-y*m| + |y*(m-p)| := abs_add_le _ _
    _ ≤ (b + ε*m) + b := by
      refine add_le_add hn ?_
      rw [abs_mul,abs_sub_comm m]
      exact (mul_le_of_le_one_left (abs_nonneg _) hy).trans hd
    _ = (2*ε + 4*b/m)*(m/2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

/-- As soon as the width is at least four times the error cost, the actual
displayed bin has positive probability. Conditioning permits an arbitrary
correlation between the flag and the displayed reading. -/
theorem flag_bound (he : IsPOVM (E h)) (hv : ‖v h‖ = 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hN : 0 < N) (ht : TailAt β ρ w v E d h N C D)
    (hl : -a ≤ l) (hr : r ≤ a) (hlr : l < r) (hw : boundaryCost a N C D ≤ (r-l)/4)
    (heps : 0 ≤ ε) (hy : |y| ≤ 1)
    (hk : ∀ t : Reading a, t.val ∈ Icc l r →
      |ev (clockU (atPlanck β h) ρ w t.val (v h))
        (∑ i ∈ Finset.univ.filter (keep h), E h i) - y| ≤ ε) :
    0 < selected β ρ w v E (Pair.History.uniform a) h (outputs d (Icc l r) h) ∧
    |flag_given β ρ w v E d keep (Pair.History.uniform a) (Icc l r) h - y| ≤
      2*ε + 8*boundaryCost a N C D/(r-l) := by
  have ha := w.pos
  have hm : 0 < (r-l)/(2*a) := div_pos (sub_pos.mpr hlr) (by positivity)
  have hw' : boundaryCost a N C D / a ≤ (r-l)/(2*a)/2 := by
    rw [show (r-l)/(2*a)/2 = ((r-l)/4)/a by field_simp; ring]
    exact div_le_div_of_nonneg_right hw ha.le
  have H := ratio_error hm heps hy hw' (mass_bound β ρ w he hv hC hD hN ht hl hr hlr.le)
    (numerator_bound β ρ w he hv hC hD hN ht hl hr hlr.le hk)
  rw [show 4*(boundaryCost a N C D / a) / ((r-l)/(2*a)) = 8*boundaryCost a N C D/(r-l)
    by have hp := sub_pos.mpr hlr; field_simp; ring] at H
  exact H

#print axioms numerator_bound
#print axioms flag_bound

end ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
