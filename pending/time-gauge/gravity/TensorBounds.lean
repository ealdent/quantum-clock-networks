import TensorDomination

/-! # Instantiating all majorant assumptions for the transported Gaussian -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open Quantum.HJ Quantum.HJ.Flow KG Set MeasureTheory Filter
open scoped Real Topology
set_option maxHeartbeats 1050000

variable {c k T : ℝ} {d : ℂ}

private theorem cap {A : ℝ → ℂ} {b : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 1 T)) (hb : ContinuousOn b (Icc 1 T)) :
    ∃ a : ℝ, ∀ t ∈ Icc 1 T, ‖A t‖^2 * √(b t/π) ≤ a := by
  obtain ⟨a,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hA.norm.pow 2).mul (hb.div_const π).sqrt)
  exact ⟨a,fun t ht => (le_abs_self _).trans (ha t ht)⟩

theorem quartic_integrable {A B C : ℝ → ℂ} {b : ℝ → ℝ} {f : Field}
    (hA : ContinuousOn A (Icc 1 T)) (hB : ContinuousOn B (Icc 1 T))
    (hC : ContinuousOn C (Icc 1 T)) (hb : ContinuousOn b (Icc 1 T))
    (hp : ∀ t ∈ Icc 1 T, 0 < b t)
    (hf : ∀ t ∈ Icc 1 T, ∀ x : ℝ, ‖f (t,x)‖^2 = √(b t/π)*Real.exp (-b t*x^2))
    (ht : 1 ≤ T) :
    ∃ J : ℝ → ℝ, Integrable J ∧ ∀ t ∈ Icc 1 T, ∀ x : ℝ,
      ‖(A t+B t*(x:ℂ)^2+C t*(x:ℂ)^4)*f (t,x)‖^2 ≤ J x := by
  obtain ⟨t,ht',hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht) hb
  obtain ⟨a,ha⟩ := cap hA hb
  obtain ⟨a',ha'⟩ := cap hB hb
  obtain ⟨a'',ha''⟩ := cap hC hb
  exact ⟨_,major_integrable a a' a'' (hp t ht'), fun s hs x =>
    major_bound (hm hs) (ha s hs) (ha' s hs) (ha'' s hs) (hf s hs x)⟩

theorem polynomial_majorant (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c*d.im) (ht : 1 ≤ T)
    {A B C : ℝ → ℂ} (hA : ContinuousOn A (Ioi 0)) (hB : ContinuousOn B (Ioi 0))
    (hC : ContinuousOn C (Ioi 0)) :
    ∃ J : ℝ → ℝ, Integrable J ∧ ∀ t ∈ Icc 1 T, ∀ x : ℝ,
      ‖(A t+B t*(x:ℂ)^2+C t*(x:ℂ)^4)*tensor c k d (t,x)‖^2 ≤ J x := by
  have h : Icc 1 T ⊆ Ioi 0 := fun _ hs => lt_of_lt_of_le zero_lt_one hs.1
  have hK := (curvature_c1 hc (right_ne_zero_of_mul hd.ne') k).continuousOn
  exact quartic_integrable (hA.mono h) (hB.mono h) (hC.mono h)
    (Complex.continuous_im.comp_continuousOn (hK.mono h))
    (fun t _ => width_pos c k d hc hk hd (time c t))
    (fun t _ x => Gaussian.norm_sq (size c) (width c k d) (time c t) x) ht

theorem tensor_bounds (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c*d.im) (ht : 1 ≤ T) :
    ∃ J K : ℝ → ℝ, Bounds T (tensor c k d) J K := by
  let A := linear c k d
  let B := quadratic c k d
  have ha : ContDiffOn ℝ 1 A (Ioi 0) := linear_c1 hc (right_ne_zero_of_mul hd.ne') k
  have hb : ContDiffOn ℝ 1 B (Ioi 0) := quadratic_c1 hc (right_ne_zero_of_mul hd.ne') k
  have had := (ha.deriv_of_isOpen isOpen_Ioi (by decide : (0:WithTop ℕ∞)+1 ≤ 1)).continuousOn
  have hbd := (hb.deriv_of_isOpen isOpen_Ioi (by decide : (0:WithTop ℕ∞)+1 ≤ 1)).continuousOn
  have h₀ : ContinuousOn (next₀ A) (Ioi 0) := had.add (ha.continuousOn.pow 2)
  have h₂ : ContinuousOn (next₂ A B) (Ioi 0) :=
    hbd.add ((continuousOn_const.mul ha.continuousOn).mul hb.continuousOn)
  have h₄ : ContinuousOn (next₄ B) (Ioi 0) := hb.continuousOn.pow 2
  obtain ⟨K,hK,hm⟩ := polynomial_majorant hc hk hd ht h₀ h₂ h₄
  obtain ⟨J,hJ,hj⟩ := polynomial_majorant hc hk hd ht ha.continuousOn hb.continuousOn
    (continuousOn_const (c := (0:ℂ)))
  refine ⟨J,K,hJ,hK,fun x => ?_,fun t h x => ?_⟩
  · rw [tensor_first hc hk hd zero_lt_one]
    simpa only [zero_mul,add_zero] using hj 1 ⟨le_rfl,ht⟩ x
  · rw [poly_second ha hb (tensor_c2 hc hk hd) (fun {_} => tensor_first hc hk hd)
      (lt_of_lt_of_le zero_lt_one h.1) x]
    exact hm t h x

#print axioms quartic_integrable
#print axioms polynomial_majorant
#print axioms tensor_bounds
end ADM.Cone.Volume.WKB
