import TorusCanonicalDecoder

/-! # A local curvature clock with a uniform error budget -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

open ADM.Slice (X)
open ADM.Slice.WaveSharp (phase phase_norm phase_add angle)
open Smear (Profile)
open Scalar (omega)
open HJ.Flow (hubble)
open Measurement (epoch epoch_gap)
open scoped Real
namespace Spectrum
variable {δ r t d : ℝ} {b : Slot} {p : Profile δ} {m : Fock.Mode}

variable (F : Line p b 1) (G : Line p b (√2)) (M : Measurement s c a)
  {Z : Set X} {N : ℕ}

def readings (N : ℕ) (y : X) (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) :=
  (F.trace M N y h β t, G.trace M N y h β t)

theorem readings_limit (hc : c ≠ 0) (hn : 1 ≤ N) (hZ : IsCompact Z) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ y ∈ Z, ∀ t : Reading a,
        dist (ideal s c t) (readings F G M N y h β t) < ε := by
  filter_upwards [F.trace_limit M hc hn hZ he,G.trace_limit M hc hn hZ he]
    with h hh hg β hm y hy t
  rw [dist_comm,Prod.dist_eq]
  have f := hh β hm y hy t
  rw [one_mul] at f
  exact max_lt (by rw [dist_eq_norm]; exact f) (by rw [dist_eq_norm]; exact hg β hm y hy t)

theorem robust (hc : c ≠ 0) (hn : 1 ≤ N) (hZ : IsCompact Z) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ y ∈ Z, ∀ t : Reading a, ∀ z : ℂ × ℂ, ∀ e : ℝ, ∀ r : Reading a,
      dist (ideal s c r) z ≤ dist (ideal s c t) z + e →
      |t.val-r.val| < amplification s c a *
        (2 * (ε + dist (readings F G M N y h β t) z) + e) := by
  filter_upwards [readings_limit F G M hc hn hZ he] with h hh β hm y hy t z e r hfit
  refine (inverse_error s hc hfit).trans_lt
    (mul_lt_mul_of_pos_left ?_ (amplification_pos s a hc))
  have hu := hh β hm y hy t
  have hd := dist_triangle (ideal s c t) (readings F G M N y h β t) z
  linarith only [hd,hu]

/-- Any fixed selection of a nearest point on the ideal curve works
for all matched frames. No prior value of t enters this selection. -/
theorem decode (hc : c ≠ 0) (ha : 0 ≤ a) :
    ∃ f : ℂ × ℂ → Reading a, ∀ {N : ℕ}, 1 ≤ N → ∀ Z : Set X, IsCompact Z →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ y ∈ Z, ∀ t : Reading a,
        |t.val - (f (readings F G M N y h β t)).val| < ε := by
  obtain ⟨f,hf⟩ := decoder_exists s hc ha
  refine ⟨f,fun {N} hn Z hZ ε he => ?_⟩
  let A := amplification s c a
  have hA : 0 < A := amplification_pos s a hc
  filter_upwards [robust F G M hc hn hZ (show 0 < ε/(2*A) by positivity)]
    with h hh β hm y hy t
  let z := readings F G M N y h β t
  refine (hh β hm y hy t z 0 (f z) (by simpa using hf z t)).trans_eq ?_
  rw [show readings F G M N y h β t = z from rfl,dist_self,add_zero,add_zero]
  change A * (2 * (ε/(2*A))) = ε
  field_simp

#print axioms readings_limit
#print axioms robust
#print axioms decode

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
