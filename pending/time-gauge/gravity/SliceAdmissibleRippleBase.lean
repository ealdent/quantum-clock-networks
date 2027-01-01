import SliceEndpointTwoSiteSurface

/-! # A periodic perturbation joining two jets at fixed spatial labels -/
noncomputable section
namespace ADM.Slice.Endpoint.TwoSite.Ripple
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1000000

def freq (k : ℕ) : ℝ := ((k+1 : ℕ) : ℝ)
theorem freq_one (k : ℕ) : 1 ≤ freq k := by simp [freq]
theorem freq_pos (k : ℕ) : 0 < freq k := zero_lt_one.trans_le (freq_one k)

def next (x : X) (k : ℕ) : X := x + (Real.pi / freq k) • TorusSpace.axis 0

theorem next_tendsto (x : X) : Tendsto (next x) atTop (𝓝 x) := by
  have hs : Tendsto (fun k => Real.pi / freq k) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat Real.pi).comp (tendsto_add_atTop_nat 1)
  simpa only [zero_smul,add_zero] using
    (tendsto_const_nhds (x:=x)).add (hs.smul (tendsto_const_nhds (x:=TorusSpace.axis 0)))

theorem separated (x : X) (k : ℕ) : SlopeSeparated x (next x k) := by
  have hp := Real.pi_pos
  have hr := div_pos hp (freq_pos k)
  have hu := div_le_self hp.le (freq_one k)
  refine ⟨0,?_⟩
  have he : x 0 - next x k 0 = -(Real.pi / freq k) := by simp [next,TorusSpace.axis]
  rw [he,ne_eq,Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)]
  linarith

/-- The doubled frequency ensures *positive* unit derivative at both sites. -/
def wave (x : X) (k : ℕ) (p : X) : X :=
  fun j => (2 * freq k)⁻¹ * Real.sin (2 * freq k * (p j - x j))

def gate (x : X) (k : ℕ) (p : X) : ℝ :=
  1/2 * (1 + Real.cos (freq k * (p 0 - x 0)))

def ripple (x : X) (k : ℕ) (U W : J) (p : X) : V :=
  gate x k p • U (wave x k p) + (1 - gate x k p) • W (wave x k p)

theorem wave_smooth (x : X) (k : ℕ) : ContDiff ℝ ∞ (wave x k) := by
  unfold wave
  fun_prop

theorem gate_smooth (x : X) (k : ℕ) : ContDiff ℝ ∞ (gate x k) := by
  unfold gate
  fun_prop

theorem smooth (x : X) (k : ℕ) (U W : J) : ContDiff ℝ ∞ (ripple x k U W) :=
  ((gate_smooth x k).smul (U.contDiff.comp (wave_smooth x k))).add
    ((contDiff_const.sub (gate_smooth x k)).smul (W.contDiff.comp (wave_smooth x k)))

private theorem wave_periodic (x : X) (k : ℕ) : periodic (wave x k) := by
  intro j p
  funext i
  by_cases hj : j = i
  · subst j
    have hr : 2 * freq k * (p i + 2 * Real.pi - x i) =
        2 * freq k * (p i - x i) + ((2*(k+1) : ℕ) : ℝ) * (2 * Real.pi) := by
      simp only [freq,Nat.cast_mul,Nat.cast_ofNat]
      ring
    simp only [wave,TorusSpace.axis,Pi.add_apply,Pi.smul_apply,smul_eq_mul,if_true,mul_one,hr,
      Real.sin_add_nat_mul_two_pi]
  · simp [wave,TorusSpace.axis,hj]

private theorem gate_periodic (x : X) (k : ℕ) : periodic (gate x k) := by
  intro j p
  by_cases hj : j = 0
  · subst j
    have hr : freq k * (p 0 + 2 * Real.pi - x 0) =
        freq k * (p 0 - x 0) + ((k+1 : ℕ) : ℝ) * (2 * Real.pi) := by
      unfold freq
      ring
    simp only [gate,TorusSpace.axis,Pi.add_apply,Pi.smul_apply,smul_eq_mul,if_true,mul_one,hr,
      Real.cos_add_nat_mul_two_pi]
  · simp [gate,TorusSpace.axis,hj]

theorem periodic_ripple (x : X) (k : ℕ) (U W : J) : periodic (ripple x k U W) := by
  intro j p
  rw [ripple,gate_periodic x k j p,wave_periodic x k j p,ripple]

#print axioms next_tendsto
#print axioms separated
#print axioms smooth
#print axioms periodic_ripple
end ADM.Slice.Endpoint.TwoSite.Ripple
