import TorusShortChord

/-! # Two phase settings resolve each point on the half-period without a turning-point loss -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

variable {A : Family} {α β : Labels} {L K κ ν D : ℝ} {p q : ℝ → ↥neutral}

theorem first_derivative (κ L v : ℝ) : HasDerivAt (fringe (κ*L))
    (κ*L/2 * (conj (1:ℂ) * phasor κ L v).im) v := by
  have hm : phasor κ L v = Complex.exp (((-(κ*L*v) : ℝ):ℂ)*Complex.I) := by
    unfold phasor; congr 1; push_cast; ring
  rw [hm,map_one,one_mul,Complex.exp_ofReal_mul_I_im,Real.sin_neg]
  refine (((((hasDerivAt_id' v).const_mul (κ*L)).cos).const_add 1).div_const 2).congr_deriv ?_
  ring

theorem second_derivative (κ L v : ℝ) : HasDerivAt (second (κ*L))
    (κ*L/2 * (conj Complex.I * phasor κ L v).im) v := by
  rw [Complex.conj_I,neg_mul,Complex.neg_im,Complex.I_mul_im,phasor_re]
  refine (((((hasDerivAt_id' v).const_mul (κ*L)).sin).const_sub 1).div_const 2).congr_deriv ?_
  ring

def Separates (f g : ℝ → ℝ) (ν : ℝ) :=
  ∀ r ∈ Icc 0 (halfPeriod ν), ∀ t ∈ Icc 0 (halfPeriod ν),
    sensitivity ν * |r-t| ≤ max |f r - f t| |g r - g t|

theorem separate (ha : Stable A s) (hl : Center A s α L) (hk : Center A s β K)
    (hp : Localized α p) (hq : Localized β q) (ho : ∀ h > 0, ⟪p h,q h⟫_ℂ = 0)
    (hn : κ*(K-L) ≠ 0) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Separates
      (scan A κ s (plus p q) (plus p q) h)
      (scan A κ s (quad p q) (plus p q) h) (κ*(K-L)) := by
  let ν := κ*(K-L)
  have ht := fringe_current ha hl hk hp hq ho κ (duration_pos hn).le (sensitivity_pos hn)
  filter_upwards [self_mem_nhdsWithin,ht] with h hh hg
  let P (r : ℂ) := scan A κ s (detector p q r) (plus p q) h
  have hs (r : ℂ) : Differentiable ℝ (P r) :=
    fun v => (scan_derivative A κ s _ _ hh v).differentiableAt
  have h1 : Differentiable ℝ (fringe ν) :=
    fun v => (first_derivative κ (K-L) v).differentiableAt
  have h2 : Differentiable ℝ (second ν) :=
    fun v => (second_derivative κ (K-L) v).differentiableAt
  intro r hr t ht
  have hb := transfer (convex_Icc _ _) (hs 1) h1 (b:=sensitivity ν) (fun v hv => by
    rw [(first_derivative κ (K-L) v).deriv]
    exact hg v hv 1 norm_one) hr ht
  have hc := transfer (convex_Icc _ _) (hs Complex.I) h2 (b:=sensitivity ν) (fun v hv => by
    rw [(second_derivative κ (K-L) v).deriv]
    exact hg v hv _ Complex.norm_I) hr ht
  change sensitivity ν * |r-t| ≤ max |P 1 r - P 1 t| |P Complex.I r - P Complex.I t|
  have hd := chord hn hr ht
  have h3 := le_max_left |P 1 r - P 1 t| |P Complex.I r - P Complex.I t|
  have h4 := le_max_right |P 1 r - P 1 t| |P Complex.I r - P Complex.I t|
  change 4*sensitivity ν * |r-t| ≤ |fringe ν r - fringe ν t| + |second ν r - second ν t| at hd
  linarith

#print axioms first_derivative
#print axioms second_derivative
#print axioms separate

end ADM.Quantum.TorusAtlas.Clip.Short
