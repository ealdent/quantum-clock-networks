import TorusLapsePoint

/-! # Uniform L² coercivity against every smooth TT test

No Fourier decomposition of the candidate lapse, shift or output direction
is needed. Only the size of the coefficients enters this inequality. -/
noncomputable section
namespace ADM.Quantum.TorusLapse
open TorusSpace Filter
open LocalHessian (sine cosine)
open LatticeTT (Lattice freqSq tensor removed radial)
open LatticeLift (div_add tensor_trace tensor_div)
open LatticeChart
open LatticeGauge (strain strain_entry)
open LatticeAtlas (Free)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 930000
open LatticeGauge (parts strain_eq complete square normSq positive compare)
open Finset
variable {h Z : Tensor R}
open LatticeLift (pair_rate rate_pair)
variable {n : ℝ} {T : Tensor R}

def energy (f : R) (X : Vec R) : ℝ := avg (density f X)

def metricRate (h Z : Tensor R) (f : R) (X : Vec R) : Tensor R :=
  flatGauge f X + perturbation h Z f X

theorem energy_nonneg (f : R) (X : Vec R) : 0 ≤ energy f X := by
  rw [energy,density,map_add]
  exact add_nonneg (square _) (normSq _)

theorem flat_estimate (f : R) (X : Vec R) :
    energy f X ≤ avg (pair (flatGauge f X) (flatGauge f X)) := by
  have hh := LatticeGauge.complete X (-f)
  have h : (-f) • (delta : Tensor R) - strain X = (-1:ℝ) • flatGauge f X := by
    funext i j
    apply eval_ext
    intro x
    simp only [flatGauge,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,map_neg,
      map_smul,map_add,map_sub,map_mul]
    ring
  rw [h,rate_pair,pair_rate,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    neg_one_mul,neg_one_mul,neg_neg,show (-f)^2 = f^2 by ring] at hh
  rw [hh,energy,density,map_add]
  change _ + avg (pair (LatticeGauge.jac X) (LatticeGauge.jac X)) ≤ _
  linarith [square (-f - chart.div X),normSq (LatticeGauge.jac X)]

theorem pairing_bound (hh : Free h) (ha : ∀ x, Cap x h n) (hz : ∀ x, Cap x Z n)
    (f : R) (X : Vec R) :
    |avg (pair (flatGauge f X) (perturbation h Z f X))| ≤ 297*n * energy f X := by
  let a := pair (flatGauge f X) (lowOrder h Z f X) + 2 * pair h (quadratic X)
  have he : avg (pair (flatGauge f X) (perturbation h Z f X)) = avg a := by
    rw [cancellation hh]
    simp only [a,two_mul,map_add]
  have hu : ∀ x, |eval x a| ≤ eval x ((297*n:ℝ) • density f X) := by
    intro x
    rw [map_smul,smul_eq_mul]
    exact density_bound (ha x) (hz x) f X
  rw [he,energy,← smul_eq_mul,← map_smul]
  refine abs_le.mpr ⟨?_,LatticeGauge.compare fun x => (abs_le.mp (hu x)).2⟩
  rw [← map_neg]
  exact LatticeGauge.compare fun x => by rw [map_neg]; exact (abs_le.mp (hu x)).1

theorem lower (hh : Free h) (hn : 0 ≤ n) (ha : ∀ x, Cap x h n) (hz : ∀ x, Cap x Z n)
    (f : R) (X : Vec R) (ht : Free T) :
    (1 - 297*n) * avg (pair (flatGauge f X) (flatGauge f X)) ≤
      avg (pair (flatGauge f X) (metricRate h Z f X - T)) := by
  have hb := (abs_le.mp (pairing_bound hh ha hz f X)).1
  rw [metricRate,pair_sub,pair_add,map_sub,map_add,cut_flat ht]
  linarith [mul_le_mul_of_nonneg_left (flat_estimate f X) hn]

theorem residual_sq (A B : Tensor R) (k : ℝ) :
    0 ≤ avg (pair B B) + k^2 * avg (pair A A) - 2*k * avg (pair A B) := by
  have he := normSq (B - k • A)
  rw [LatticeGauge.expand B (k • A),pair_comm B (k • A),rate_pair,rate_pair,pair_rate,
    two_mul,map_sub,map_add,map_add,map_smul,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at he
  linarith

/-- Quantitative injectivity of the infinite gauge modulo TT outputs
and spatially constant shifts. The residual tensor is measured in
ordinary normalized torus L². -/
theorem operator_estimate (hh : Free h) (hn : 0 ≤ n) (hs : 297*n ≤ 1)
    (ha : ∀ x, Cap x h n) (hz : ∀ x, Cap x Z n) (f : R) (X : Vec R) (ht : Free T) :
    (1 - 297*n)^2 * energy f X ≤
      avg (pair (metricRate h Z f X - T) (metricRate h Z f X - T)) := by
  have hp := sub_nonneg.mpr hs
  have he := residual_sq (flatGauge f X) (metricRate h Z f X - T) (1 - 297*n)
  have hq := mul_le_mul_of_nonneg_left (lower hh hn ha hz f X ht) hp
  exact (mul_le_mul_of_nonneg_left (flat_estimate f X) (sq_nonneg (1 - 297*n))).trans
    (by linarith)

#print axioms flat_estimate
#print axioms pairing_bound
#print axioms operator_estimate
end ADM.Quantum.TorusLapse
