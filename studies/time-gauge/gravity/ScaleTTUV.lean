import ScaleTTUVExtract
import ScaleTTPair

/-! # Growth of the cubic vacuum column at instantaneous widths -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeChart Bargmann
open LatticeTT (freq pol TT)
open EinsteinVertex (A₁ A₂ A₃ norm₁ norm₂ norm₃ tt₁ tt₂ tt₃)
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 970000


/-- Uniform in the cutoff, polarization basis and chart, at fixed scale and normalization. -/
def uvRate (r unit : ℝ) : ℝ :=
  (3309/400)^2 * unit^6 / (6 * 45^3 * Real.exp r^4)

theorem uvRate_pos (r unit : ℝ) (hu : 0 < unit) : 0 < uvRate r unit := by
  unfold uvRate
  positivity

private theorem uv_estimate {r unit n x : ℝ} (hn : 0 < n) (hu : 0 < unit)
    (h : (3 / 4 * Real.exp r * (-1103 / 100 * n^2))^2 ≤
      6 * (3 * Real.sqrt 2 * Real.sqrt (Real.exp (2*r) * (5*n) / 2) / unit)^6 * x) :
    uvRate r unit * n ≤ x := by
  have hs : (3 * Real.sqrt 2 * Real.sqrt (Real.exp (2*r) * (5*n) / 2) / unit)^2 =
      45 * Real.exp r ^ 2 * n / unit^2 := by
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity),
      two_mul r, Real.exp_add]
    ring
  rw [show 6 = 2 * 3 from rfl, pow_mul,hs] at h
  refine (mul_le_mul_iff_right₀ (show 0 < 6 * (45 * Real.exp r^2 * n / unit^2)^3 by positivity)).mp
    (le_trans ?_ h)
  apply le_of_eq
  have ha := Real.exp_pos r
  unfold uvRate
  field_simp
  ring

variable {n : ℕ} (hn : 0 < n) {S : Finset Site} (hS : waveSites n hn ⊆ S)
  {s c r : ℝ} (b : Frame) (u : LatticeChart.Chart S s c)

include hS in
/-- At least one normalized vacuum-to-triple entry is large on each matched shell.
Its three modes all lie on that shell, independently of additional sites. -/
theorem matrix_uv_supported (h : Inside s u.t ((r,0,0) : Input S))
    (hw : ∀ i ∈ waveSites n hn, b.width i ^ 2 = Real.exp (2*r) * freq i.1.val / 2) :
    ∃ μ : Occ S, μ.card = 3 ∧ (∀ i ∈ μ, i.1.val ∈ waveSites n hn) ∧
      uvRate r b.unit * (n:ℝ) ≤ ‖matrix b u r μ 0‖^2 := by
  have hW (i : Site) (hi : i ∈ waveSites n hn) :
      b.width i ≤ Real.sqrt (Real.exp (2*r) * (5*(n:ℝ)) / 2) := by
    apply (Real.le_sqrt (b.pos i).le (by positivity)).mpr
    rw [hw i hi]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (waveSites_freq hn hi).2
      (Real.exp_pos _).le) (by norm_num)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : -1103/100 * (n:ℝ)^2 ≠ 0 := mul_ne_zero (by norm_num) (by positivity)
  obtain ⟨μ,hm,hμ,hu⟩ := matrix_wave_bound hn hS b u h hW he
    (by simpa only [one_mul] using wave_value hn hS b r hw 1 1 1)
  exact ⟨μ,hm,hμ,uv_estimate hn' b.positive hu⟩

include hS in
theorem matrix_uv (h : Inside s u.t ((r,0,0) : Input S))
    (hw : ∀ i ∈ waveSites n hn, b.width i ^ 2 = Real.exp (2*r) * freq i.1.val / 2) :
    ∃ μ : Occ S, μ.card = 3 ∧ uvRate r b.unit * (n:ℝ) ≤ ‖matrix b u r μ 0‖^2 := by
  obtain ⟨μ,hm,_,hu⟩ := matrix_uv_supported hn hS b u h hw
  exact ⟨μ,hm,hu⟩

include hS in
theorem matrix_uv_instant (unit : ℝ) (hu : 0 < unit) (u : LatticeChart.Chart S s c)
    (h : Inside s u.t ((r,0,0) : Input S)) :
    ∃ μ : Occ S, μ.card = 3 ∧ (∀ i ∈ μ, i.1.val ∈ waveSites n hn) ∧
      uvRate r unit * (n:ℝ) ≤ ‖matrix (Frame.instant r unit hu) u r μ 0‖^2 := by
  apply matrix_uv_supported hn hS (Frame.instant r unit hu) u h
  intro i _
  rw [Frame.instant_width,two_mul r,Real.exp_add,sq]

include hS in
/-- Vanishing of the pair column forces the cubic lower bound. This formulation
needs no independent frame calibration hypothesis. -/
theorem matrix_uv_of_two_zero (h : Inside s u.t ((r,0,0) : Input S))
    (hz : ∀ μ : Occ S, μ.card = 2 → matrix b u r μ 0 = 0) :
    ∃ μ : Occ S, μ.card = 3 ∧ (∀ i ∈ μ, i.1.val ∈ waveSites n hn) ∧
      uvRate r b.unit * (n:ℝ) ≤ ‖matrix b u r μ 0‖^2 := by
  apply matrix_uv_supported hn hS b u h
  intro i hi
  rw [two_mul r,Real.exp_add,← sq]
  exact (matrix_two_zero_iff b u h).mp hz ⟨i,hS hi⟩

#print axioms matrix_uv_of_two_zero
#print axioms uvRate_pos
#print axioms matrix_uv_supported
#print axioms matrix_uv
#print axioms matrix_uv_instant
end ADM.Quantum.ScaleTT
