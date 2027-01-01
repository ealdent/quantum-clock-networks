import ModularTime.AreaEarlySech
import ModularTime.AreaLeakKernel

/-! The unweighted Jacobian and the squared excess under the change to
the angle in harmonic measure. The second logarithmic factor has the
integral representation of Catalan's constant. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Leakage
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

def quarter := Ioo (0:ℝ) (π/2)

def ratio (x : ℝ) := sin x/(1+cos x)

def catalan := -(∫ x in quarter, log (ratio x))/2

def exterior (b : ℕ) (t : ℝ) := |t|/√(1+t^2) * (√(1+t^2)-1)^(2*b)

variable {x : ℝ}

theorem posPair (h : x ∈ quarter) : 0 < sin x ∧ 0 < cos x :=
  ⟨sin_pos_of_pos_of_lt_pi h.1 (by linarith only [pi_pos,h.2]),
   cos_pos_of_mem_Ioo ⟨by linarith only [pi_pos,h.1],h.2⟩⟩

theorem ratio_half (h : x ∈ quarter) : ratio x = tan (x/2) := by
  have hc := cos_pos_of_mem_Ioo (show x/2 ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [pi_pos,h.1],by linarith only [pi_pos,h.2]⟩)
  unfold ratio
  conv_lhs => rw [show x=2*(x/2) by ring,sin_two_mul,cos_two_mul]
  rw [tan_eq_sin_div_cos,show 1+(2*cos (x/2)^2-1)=2*cos (x/2)^2 by ring]
  field_simp

theorem excess_tan (h : x ∈ quarter) :
    √(1+tan x ^ 2)-1 = sin x/cos x * ratio x := by
  have hc := (posPair h).2
  have he : 1+tan x^2=(1/cos x)^2 := by
    rw [tan_eq_sin_div_cos]
    field_simp
    linarith only [sin_sq_add_cos_sq x]
  rw [he,sqrt_sq (by positivity),ratio]
  have hn : 0 < 1+cos x := by positivity
  field_simp
  linarith only [sin_sq_add_cos_sq x]

theorem jacobian (h : x ∈ quarter) :
    |tan x|/√(1+tan x^2)=sin x := by
  have ⟨hs,hc⟩ := posPair h
  rw [tan_eq_sin_div_cos,abs_of_pos (by positivity),
      show 1+(sin x/cos x)^2=(1/cos x)^2 by
        field_simp; linarith only [sin_sq_add_cos_sq x],
      sqrt_sq (by positivity)]
  field_simp

theorem angle_log (b : ℕ) (h : x ∈ quarter) :
    log (exterior b (tan x)) =
      log (sin x)+2*b*(log (sin x)-log (cos x)+log (ratio x)) := by
  obtain ⟨hs,hc⟩ := posPair h
  have hr : 0 < ratio x := by unfold ratio; positivity
  rw [exterior,jacobian h,excess_tan h,log_mul hs.ne' (by positivity),
    log_pow,log_mul (by positivity) hr.ne',log_div hs.ne' hc.ne']
  push_cast
  rfl

end ModularTime.Gowdy.HistoryReader.Leakage
