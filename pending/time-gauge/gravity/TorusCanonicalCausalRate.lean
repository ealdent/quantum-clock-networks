import TorusCanonicalCausalFringe
import TorusCanonicalCone

/-! # Signed response of the coherent phase comparison at coincident centers -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Causal
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.LocalAction.Torus (chord)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Pulse (localUnitary)
open Measurement (epoch signal)
open Pair.Sample (IsPOVM ev ev_eq)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1400000
variable {s c a δ σ ε C : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K : Set Fock.Space} {Z : Set X}

open ADM.Slice.Tidal (oscillation)

/-- Coincident-center limiting signed mean at reference phase i, written in
the free time difference. -/
def response (p : Profile δ) (q : Profile σ) (b : Slot) (l j τ : ℝ) : ℝ :=
  Real.sin ((-2*l*j)*oscillation (p.combine q) b τ)

def slope (p : Profile δ) (q : Profile σ) (b : Slot) (l j : ℝ) : ℝ :=
  (-2*l*j)*gradient (p.combine q) b 0

theorem same_center (p : Profile δ) (q : Profile σ) (b : Slot)
    (s c r t l j : ℝ) (y : X) :
    (twist l j (signal p q b b s c r t y y)).im =
      response p q b l j (epoch s c t - epoch s c r) := by
  rw [Measurement.signal,sub_self,kernel_coincident,twist]
  have he (u : ℝ) : -(l:ℂ)*(j:ℂ)*(2*Complex.I*(u:ℂ)) =
      (((-2*l*j)*u:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [he,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  rw [Complex.add_im,Complex.ofReal_im,zero_add,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,Complex.I_im,mul_one,zero_mul,add_zero]
  rfl

theorem response_zero (p : Profile δ) (q : Profile σ) (b : Slot) (l j : ℝ) :
    response p q b l j 0 = 0 := by simp [response,ADM.Slice.Tidal.oscillation]

theorem response_diff (p : Profile δ) (q : Profile σ) (b : Slot) (l j : ℝ) :
    HasDerivAt (response p q b l j) (slope p q b l j) 0 := by
  have hd := ((osc_diff (p.combine q) b 0).const_mul (-2*l*j)).sin
  have hz : oscillation (p.combine q) b 0 = 0 := by simp [ADM.Slice.Tidal.oscillation]
  rw [hz,mul_zero,Real.cos_zero,one_mul] at hd
  exact hd

theorem slope_ne (p : Profile δ) (q : Profile σ) (b : Slot)
    {l j : ℝ} (hl : l ≠ 0) (hj : j ≠ 0) : slope p q b l j ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hl) hj)
    ((half_pos (p.combine q).one).trans_le (gradient_pos (p.combine q) b)).ne'

/-- The derivative is of the limiting fringe, after the nonlinear and cutoff
limits. It is nonzero for every nonzero pair of fixed pulse strengths. -/
theorem epoch_response (p : Profile δ) (q : Profile σ) (b : Slot)
    (s r : ℝ) (y : X) {l j : ℝ} (hl : l ≠ 0) (hj : j ≠ 0) (hc : c ≠ 0) :
    let v := slope p q b l j *
      (1 / HJ.Flow.size c (Weyl.proper s c r) * (1 / HJ.Flow.hubble c))
    v ≠ 0 ∧ HasDerivAt (fun t : ℝ => (twist l j (signal p q b b s c r t y y)).im) v r := by
  have hp : HasDerivAt (Weyl.proper s c) (1 / HJ.Flow.hubble c) r :=
    ((hasDerivAt_id' r).const_add s).div_const (HJ.Flow.hubble c)
  have hη : HasDerivAt (fun t => epoch s c t - epoch s c r)
      (1 / HJ.Flow.size c (Weyl.proper s c r) * (1 / HJ.Flow.hubble c)) r :=
    ((HJ.Flow.DeSitter.eta_deriv c (Weyl.proper s c r)).comp r hp).sub_const (epoch s c r)
  refine ⟨mul_ne_zero (slope_ne p q b hl hj) (mul_ne_zero
    (one_div_ne_zero (HJ.Flow.size_pos _ _).ne') (one_div_ne_zero (Weyl.rate_ne hc))),?_⟩
  simp_rw [same_center]
  have hd := HasDerivAt.comp r (show HasDerivAt (response p q b l j) (slope p q b l j)
    (epoch s c r - epoch s c r) from by rw [sub_self]; exact response_diff p q b l j) hη
  exact hd

/-- A common nonzero-time window, with no tuning as the two times approach.
The distinguishing signal has at least linear size in the free time gap. -/
theorem linear_window (p : Profile δ) (q : Profile σ) (b : Slot)
    {l j : ℝ} (hl : l ≠ 0) (hj : j ≠ 0) :
    ∃ D > (0:ℝ), ∀ τ : ℝ, 0 < |τ| → |τ| < D →
      |slope p q b l j| / 2 * |τ| < |response p q b l j τ| := by
  have hn := half_lt_self (abs_pos.mpr (slope_ne p q b hl hj))
  have hh := (response_diff p q b l j).tendsto_slope_zero.abs.eventually (lt_mem_nhds hn)
  have hlower : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ),
      |slope p q b l j|/2 < |response p q b l j t / t| := by
    simpa only [zero_add,response_zero,sub_zero,smul_eq_mul,div_eq_inv_mul] using hh
  obtain ⟨D,hD,hsub⟩ := _root_.Metric.mem_nhdsWithin_iff.mp hlower
  refine ⟨D,hD,fun t ht ht' => ?_⟩
  have h : |slope p q b l j| / 2 < |response p q b l j t / t| :=
    hsub (a:=t) ⟨by simpa only [_root_.Metric.mem_ball,Real.dist_eq,sub_zero] using ht',
      abs_pos.mp ht⟩
  rw [abs_div,lt_div_iff₀ ht] at h
  exact h

#print axioms same_center
#print axioms response_zero
#print axioms response_diff
#print axioms slope_ne
#print axioms epoch_response
#print axioms linear_window

end ADM.Quantum.Osgood.Quadratic.Canonical.Causal
