import TorusGravitonInputFinite
import TorusGravitonEdgePrep

/-! # Two-sided Gronwall control from an arbitrary in-window launch

No time translation symmetry is required. The straight segment from x
to t lies in the window in either order of the two endpoints.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open AntiWick.Infinite (neutral AllMode)
open AntiWick.Infinite.Occupation (ModeBound)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Real (exp)
open Noise
open Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a x t : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N : ℕ} {y x₀ : ↥neutral}


theorem segment_bound (hx : |x| ≤ a) (ht : |t| ≤ a) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    |x + r * (t-x)| ≤ a := by
  rw [show x + r * (t-x) = (1-r)*x + r*t by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr.2),abs_of_nonneg hr.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left ht hr.1)).trans_eq (by ring)

theorem gronwall_segment {f : ℝ → ℝ} {K R : ℝ}
    (hd : ∀ r, |r| ≤ a → ∃ g, HasDerivAt f g r ∧ |g| ≤ K * f r)
    (hx : |x| ≤ a) (ht : |t| ≤ a) (hR : |t-x| ≤ R) :
    f t ≤ exp (K * R) * f x := by
  let F (r : ℝ) := exp (-(K*R)*r) * f (x+r*(t-x))
  have hi (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ∃ g, HasDerivAt F g r ∧ g ≤ 0 := by
    obtain ⟨g,hg,hb⟩ := hd _ (segment_bound hx ht hr)
    have h1 := hg.scomp r (((hasDerivAt_id' r).mul_const (t-x)).const_add x)
    rw [one_mul,smul_eq_mul] at h1
    have h2 := (((hasDerivAt_id' r).const_mul (-(K*R))).exp).mul h1
    rw [mul_one] at h2
    refine ⟨_,h2,?_⟩
    have h3 : (t-x)*g ≤ K*R*f (x+r*(t-x)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,mul_comm K R,mul_assoc]
      exact mul_le_mul hR hb (abs_nonneg _) ((abs_nonneg _).trans hR)
    change exp (-(K*R)*r) * (-(K*R)) * f (x+r*(t-x)) + exp (-(K*R)*r) * ((t-x)*g) ≤ 0
    linarith only [mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(K*R)*r)).le]
  have hM : AntitoneOn F (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun r hr => (hi r hr).choose_spec.1.continuousAt.continuousWithinAt)
      (fun r hr => (hi r (interior_subset hr)).choose_spec.1.differentiableAt.differentiableWithinAt) ?_
    intro r hr
    obtain ⟨g,hg,h⟩ := hi r (interior_subset hr)
    rwa [hg.deriv]
  have he := hM (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [F,mul_zero,mul_one,one_mul,zero_mul,Real.exp_zero,Real.exp_neg,
    add_zero,add_sub_cancel] at he
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp he

theorem gronwall_exact {f : ℝ → ℝ} {K : ℝ}
    (hd : ∀ r, |r| ≤ a → ∃ g, HasDerivAt f g r ∧ |g| ≤ K * f r)
    (hx : |x| ≤ a) (ht : |t| ≤ a) :
    f t ≤ exp (K * |t-x|) * f x := gronwall_segment hd hx ht le_rfl

theorem gronwall_from {f : ℝ → ℝ} {K : ℝ}
    (hd : ∀ r, |r| ≤ a → ∃ g, HasDerivAt f g r ∧ |g| ≤ K * f r)
    (hx : |x| ≤ a) (ht : |t| ≤ a) :
    f t ≤ exp (K * (2*a)) * f x :=
  gronwall_segment hd hx ht ((abs_sub _ _).trans
    ((add_le_add ht hx).trans_eq (two_mul a).symm))

theorem energy_growth_from (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ D > (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x₀ : ↥neutral, ‖x₀‖ ≤ 1 → ∀ x, |x| ≤ a → ∀ t, |t| ≤ a →
      loadEnergy β ρ w x₀ t ≤ D * loadEnergy β ρ w x₀ x := by
  obtain ⟨J,_,hj⟩ := clip_derivative_cap w.pos
  obtain ⟨D,_,hb⟩ := einstein_sum w
  exact ⟨exp ((4 + matchedBudget s a ρ J D) * (2*a)),Real.exp_pos _,
    fun _ hm _ hv _ hx _ ht => gronwall_from (matched_rate w ρ hm hj hb hv) hx ht⟩

#print axioms gronwall_exact
#print axioms gronwall_from
#print axioms energy_growth_from

end ADM.Quantum.Osgood.Pair.Edge
