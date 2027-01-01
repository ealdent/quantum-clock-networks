import GowdyVolumeGramCurrent

/-! # Integrated Gram kernel and uniform time bound -/
noncomputable section
namespace ADM.Gowdy.VolumeGram
open History Filter MeasureTheory Set VolumeProp VolumeGraph VolumeSharp
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ} [NeZero N] (A : Lattice N E) (v : fixed A)
variable {s h t u k l D : ℝ}


def integrated (a b k l : ℝ) : ℂ := ∫ t in a..b, J A v t k l

theorem increment (a b : ℝ) (hk : k ≠ 0) (hl : l ≠ 0) :
    K A v b k l - K A v a k l =
      Complex.I * ((l-k : ℝ) : ℂ) * integrated A v a b k l := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun t => K A v t k l)
    (f' := fun t => Complex.I * ((l-k : ℝ) : ℂ) * J A v t k l)
    (fun t _ => derivative_J A v t hk hl)
    ((continuous_const.mul (J_continuous A v k l)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hi
  exact hi.symm

theorem integrated_bound (hh : 0 ≤ h) (ht : t ≤ h) (hu : u ≤ h)
    (hD : 0 ≤ D) (hs : 0 < s) (hk : s ≤ k) (hl : s ≤ l) (hn : ‖v‖ = 1)
    (hi : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ D*s^2) :
    ‖integrated A v u t k l‖ ≤ ceiling D h * |t-u| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro b hb
  exact J_bound A v hh (hb.2.trans (sup_le hu ht)) hD hs hk hl hn hi

theorem time_bound (hh : 0 ≤ h) (ht : t ≤ h) (hu : u ≤ h)
    (hD : 0 ≤ D) (hs : 0 < s) (hk : s ≤ k) (hl : s ≤ l) (hn : ‖v‖ = 1)
    (hi : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ D*s^2) :
    ‖K A v t k l - K A v u k l‖ ≤ ceiling D h * |k-l| * |t-u| := by
  rw [increment A v u t (hs.trans_le hk).ne' (hs.trans_le hl).ne',norm_mul,norm_mul,
    Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm l k]
  exact (mul_le_mul_of_nonneg_left (integrated_bound A v hh ht hu hD hs hk hl hn hi)
    (abs_nonneg _)).trans_eq (by ring)

theorem wave_distance (hh : 0 ≤ h) (ht : t ≤ h) (hD : 0 ≤ D)
    (hs : 0 < s) (hk : s ≤ k) (hl : s ≤ l) (hn : ‖v‖ = 1)
    (hi : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ D*s^2) :
    ‖wave A v t k - wave A v t l‖ ≤ Real.sqrt (2 * ceiling D h * |k-l| * |t|) := by
  have he := time_bound A v hh ht hh hD hs hk hl hn hi
  rw [initial A v hn,sub_zero] at he
  have hm := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans he)
  rw [Complex.sub_re,Complex.one_re] at hm
  apply Real.le_sqrt_of_sq_le
  rw [norm_sub_sq (𝕜 := ℂ),wave_norm,wave_norm,hn]
  change 1 ^ 2 - 2 * (K A v t k l).re + 1 ^ 2 ≤ _
  linarith only [hm]


#print axioms integrated
#print axioms increment
#print axioms integrated_bound
#print axioms time_bound
#print axioms wave_distance
end ADM.Gowdy.VolumeGram
