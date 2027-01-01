import ModularTime.AreaReadOrbit

/-! Rational angular profiles. Their normalized mean and second
moment have explicit elementary formulas. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Read
open Real MeasureTheory Set
set_option maxHeartbeats 1200000

def quad (a t : ℝ) := a^2 + t^2
def profile (a t : ℝ) := 1/quad a t
def mean (a : ℝ) := arctan (π/a)/(π*a)
def edge (a : ℝ) := 1/(a^2+π^2)
def mass (a : ℝ) := (mean a + edge a)/(2*a^2)
def width (a : ℝ) := √(mean a / mass a - a^2)
def peak (a : ℝ) := (mean a)^2 / mass a

variable {a : ℝ}

theorem quad_pos (ha : 0 < a) (t : ℝ) : 0 < quad a t := by unfold quad; positivity

theorem quad_cont (a : ℝ) : Continuous (quad a) := by unfold quad; fun_prop

theorem profile_cont (ha : 0 < a) : Continuous (profile a) :=
  continuous_const.div (quad_cont _) (fun t => (quad_pos ha t).ne')

theorem mean_pos (ha : 0 < a) : 0 < mean a :=
  div_pos (arctan_pos.mpr (by positivity)) (by positivity)

theorem edge_pos (a : ℝ) : 0 < edge a := by unfold edge; positivity

theorem mass_pos (ha : 0 < a) : 0 < mass a :=
  div_pos (add_pos (mean_pos ha) (edge_pos a)) (by positivity)

theorem profile_area (ha : 0 < a) : (∫ t, profile a t ∂circle) = mean a := by
  let g := fun t => arctan (t/a)/a
  have hd (t : ℝ) : HasDerivAt g (profile a t) t := by
    convert (((hasDerivAt_id' t).div_const a).arctan).div_const a using 1
    unfold profile quad
    field_simp
  rw [circle_mean (profile_cont ha) hd,smul_eq_mul]
  unfold g mean
  rw [neg_div,arctan_neg]
  field_simp
  ring

theorem profile_mass (ha : 0 < a) :
    (∫ t, profile a t ^ 2 ∂circle) = mass a := by
  let g := fun t => t/quad a t
  have hd (t : ℝ) : HasDerivAt g (2*a^2*profile a t^2 - profile a t) t := by
    have h : HasDerivAt (quad a) (2*t) t := by
      apply HasDerivAt.const_add (a^2)
      simpa using hasDerivAt_pow 2 t
    convert (hasDerivAt_id' t).div h (quad_pos ha t).ne' using 1
    unfold profile quad
    field_simp
    ring
  have hc := profile_cont ha
  have hi : Continuous (fun t => 2*a^2*profile a t^2-profile a t) :=
    (continuous_const.mul (hc.pow _)).sub hc
  have h := circle_mean hi hd
  rw [integral_sub ((circle_int (hc.pow _)).const_mul _) (circle_int hc),integral_const_mul,
    profile_area ha,smul_eq_mul] at h
  unfold g quad at h
  rw [neg_sq,neg_div,sub_neg_eq_add,show 1/(2*π)*(π/(a^2+π^2)+π/(a^2+π^2)) =
    edge a by unfold edge; field_simp; ring] at h
  rw [mass,eq_div_iff (by positivity)]
  linarith only [h]

theorem profile_moment (ha : 0 < a) :
    (∫ t, t^2 * profile a t ^ 2 ∂circle) = mean a - a^2 * mass a := by
  have hc := circle_int (profile_cont ha)
  have hi := circle_int ((profile_cont ha).pow 2)
  have h (t : ℝ) : t^2*profile a t^2 = profile a t - a^2*profile a t^2 := by
    unfold profile quad
    field_simp
    ring
  simp_rw [h]
  rw [integral_sub hc (hi.const_mul _),integral_const_mul,profile_area ha,profile_mass ha]

end ModularTime.Gowdy.HistoryReader.Read
