import ExpandingSection
import ExpandingLimits

/-! # Both limiting constraints in the positive Gaussian profile representation -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open HalfFock (P embed Space)
open HalfFock.Oscillator (generator)
open HalfFock.Oscillator.Profile (Positive Solution)
open scoped InnerProductSpace Topology

variable {m c : ℝ} {v : Wave} {F : R → P}

theorem Cylinder.normal (h : Cylinder m v F) (hm : 0 < m) (c : ℝ) (r : R) :
    ProfileEquation m F (-Complex.I * rateH c) (fun _ => r)
      (fun σ => generator m (HalfFock.Oscillator.Profile.rate r σ)) (limitNormal c m r v) := by
  induction h with
  | simple a p =>
    refine ⟨fun σ => actionAt c m r σ a p,joint_equation hm c r a p,fun σ _ => ?_⟩
    simp only [actionAt,map_add,map_smul,add_sub_cancel_right]
    simpa only [map_smul] using derivative_simple a p r σ (-Complex.I * rateH c)
  | add _ _ i j =>
    rw [map_add]
    exact i.add j

theorem Cylinder.spatial (h : Cylinder m v F) (X : Vec R) :
    ProfileEquation m F (-Complex.I) (HalfFock.transport X)
      (fun _ => HalfFock.D X) (D X v) := by
  induction h with
  | simple a p =>
    refine ⟨fun σ => spatialAt X σ a p,joint_spatial _ _ _ _,fun σ _ => ?_⟩
    simp only [spatialAt,map_add,map_smul,add_sub_cancel_right]
    simpa only [map_smul] using derivative_simple a p (HalfFock.transport X σ) σ (-Complex.I)
  | add _ _ i j =>
    rw [map_add]
    exact i.add j

theorem Cylinder.continuous (h : Cylinder m v F) (σ r : R) :
    ContinuousAt (fun t : ℝ => embed (F (σ + t • r))) 0 := by
  induction h with
  | simple a p => simpa only [one_smul] using (derivative_simple a p r σ 1).continuousAt
  | add _ _ i j =>
    simp only [map_add]
    exact i.add j

theorem zero_profile {G : R → P} (hm : 0 < m) (h : Represents m 0 G) (σ : R) (e : Positive σ) :
    embed (G σ) = 0 := by
  have z : Represents m 0 (fun _ => 0) := fun _ => rfl
  exact ((h.equivalence hm z).mp rfl σ e).trans (map_zero _)

theorem Cylinder.solution (h : Cylinder m v F) (hm : 0 < m) (hc : rateH c ≠ 0)
    (k : ∀ r, limitNormal c m r v = 0) :
    Solution m (rateH c) (fun σ => embed (F σ)) where
  speed := hc
  bounded σ _ r := by
    have e := (h.continuous σ r).norm
    exact ⟨_,e.eventually (gt_mem_nhds (lt_add_one _)) |>.mono (fun _ a => le_of_lt a)⟩
  weak σ e r p := by
    obtain ⟨G,rep,d⟩ := h.normal hm c r
    rw [k] at rep
    have y := d σ e
    rw [zero_profile hm rep σ e,zero_sub] at y
    have ne : (rateH c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have g : (-Complex.I * (rateH c:ℂ))⁻¹ = Complex.I / rateH c := by
      apply inv_eq_of_mul_eq_one_right
      field_simp
      simp
    have j := (y.const_smul ((-Complex.I * (rateH c:ℂ))⁻¹))
    have he : (-Complex.I * (rateH c:ℂ))⁻¹ •
        (fun t : ℝ => (-Complex.I * rateH c) • embed (F (σ + t • r))) =
        (fun t : ℝ => embed (F (σ + t • r))) := by
      funext t
      exact inv_smul_smul₀ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ne) _
    rw [he,g,smul_neg,← neg_smul,← neg_div] at j
    have a := (hasDerivAt_const (0:ℝ) (embed p)).inner ℂ j
    simp only [inner_zero_left,add_zero,inner_smul_right,← HalfFock.Oscillator.generator_symmetric] at a
    exact a

#print axioms Cylinder.normal
#print axioms Cylinder.spatial
#print axioms Cylinder.continuous
#print axioms zero_profile
#print axioms Cylinder.solution

end ADM.Quantum.Response
