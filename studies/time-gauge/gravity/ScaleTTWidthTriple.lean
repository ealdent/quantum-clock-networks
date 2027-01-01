import ScaleTTWidthCubic
import ScaleTTUVExtract

/-! # Creation triples for approximately matched, nonuniform widths -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace LatticeChart
open LatticeCharge (Site)
open LatticeReduced (kineticCubic curvatureCubic dual)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 970000

/-- A linear rate for the squared norm, uniform over all approximately
matched widths in a shell. -/
def widthTripleRate (r unit : ℝ) : ℝ := 6 * unit^6 / (54^3 * Real.exp r^4)

theorem widthTripleRate_pos (r : ℝ) {unit : ℝ} (hu : 0 < unit) :
    0 < widthTripleRate r unit := by
  unfold widthTripleRate
  positivity

private theorem triple_estimate {r unit n E x : ℝ} (hn : 0 < n) (hu : 0 < unit)
    (he : E ≤ -8 * n^2)
    (h : (3 / 4 * Real.exp r * E)^2 ≤
      6 * (3 * Real.sqrt 2 * Real.sqrt (Real.exp (2*r) * (3*n)) / unit)^6 * x) :
    widthTripleRate r unit * n ≤ x := by
  have ha := Real.exp_pos r
  have he' : (6 * Real.exp r * n^2)^2 ≤ (3 / 4 * Real.exp r * E)^2 := by
    rw [← neg_sq (3 / 4 * Real.exp r * E)]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left he ha.le]
  have hs : (3 * Real.sqrt 2 * Real.sqrt (Real.exp (2*r) * (3*n)) / unit)^2 =
      54 * Real.exp r^2 * n / unit^2 := by
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity),
      two_mul r,Real.exp_add]
    ring
  rw [show (6:ℕ) = 2 * 3 from rfl,pow_mul,hs] at h
  refine (mul_le_mul_iff_right₀ (show 0 < 6 * (54 * Real.exp r^2 * n / unit^2)^3 by positivity)).mp
    (le_trans ?_ (he'.trans h))
  apply le_of_eq
  unfold widthTripleRate
  field_simp

variable {n : ℕ} (hn : 0 < n) {S : Finset Site} (hS : waveSites n hn ⊆ S)
  {s c r : ℝ} (b : Frame) (u : LatticeChart.Chart S s c)

include hS in
/-- The three selected modes are supported on the given shell, regardless of
the widths on all other sites of S. -/
theorem width_triple_near (h : Inside s u.t ((r,0,0) : Input S))
    (hb : ∀ i ∈ waveSites n hn, |b.widthDrift r i| ≤ (n:ℝ)/5000) :
    ∃ μ : Occ S, μ.card = 3 ∧ (∀ i ∈ μ, i.1.val ∈ waveSites n hn) ∧
      widthTripleRate r b.unit * (n:ℝ) ≤ ‖matrix b u r μ 0‖^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hW (i : Site) (hi : i ∈ waveSites n hn) :
      b.width i ≤ Real.sqrt (Real.exp (2*r) * (3*(n:ℝ))) := by
    apply (Real.le_sqrt (b.pos i).le (by positivity)).mpr
    have hd := (abs_le.mp (hb i hi)).2
    rw [Frame.widthDrift,Real.exp_neg,inv_mul_eq_div] at hd
    apply (div_le_iff₀' (Real.exp_pos _)).mp
    linarith only [hd,(waveSites_freq hn hi).2,hn']
  have hv := width_cubic_near hn hS b r hb
  have he : widthCubic hn hS b r ≠ 0 :=
    (hv.trans_lt (mul_neg_of_neg_of_pos (by norm_num) (by positivity))).ne
  obtain ⟨μ,hm,hμ,hu⟩ := matrix_wave_bound hn hS b u h hW he rfl
  exact ⟨μ,hm,hμ,triple_estimate hn' b.positive hv hu⟩

#print axioms widthTripleRate_pos
#print axioms width_triple_near

end ADM.Quantum.ScaleTT
