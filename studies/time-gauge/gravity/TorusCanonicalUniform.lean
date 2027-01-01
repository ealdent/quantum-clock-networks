import TorusCanonicalDiagonal
import TorusCanonicalEstimate

/-! # Compact uniformity of the calibrated laboratory. -/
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
open TwoPoint (between)
variable {s c a : ℝ} {u : Atlas s c}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (A : Finset Site) (β : ScaleTT.Frame) (r t : Reading a)

variable {S : ℝ → Finset Site} {K : Set ↥neutral} {ε : ℝ} {ρ w}
theorem Fits.estimate_compact (hf : Fits ρ w S) (C : ℝ) (hc : 0 ≤ C)
    (hK : IsCompact K) {L : Set ↥neutral} (hL : IsCompact L) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ r t : Reading a, ∀ x ∈ K, ∀ P : End, Supported (S h) P → ‖P‖ ≤ C →
        observe (beam s c r t) P x ∈ L →
        ‖observe (experiment ρ w (S h) (atPlanck β h) r t) P x -
          observe (beam s c r t) P x‖ < ε := by
  have hp : 0 < ε/(C+1) := by positivity
  filter_upwards [hf.2 K hK _ hp,hf.2 L hL _ hp] with h h1 h2 β hm r t x hx P hP hb hy
  refine (estimate ρ w _ _ r t hP x).trans_lt ?_
  have hl := mul_le_mul_of_nonneg_left (h1 _ hm r t x hx).le (norm_nonneg P)
  refine (add_lt_add_of_le_of_lt
    (hl.trans (mul_le_mul_of_nonneg_right hb hp.le)) (h2 _ hm r t _ hy)).trans_eq ?_
  rw [←add_one_mul,mul_div_cancel₀ _ (by positivity : C+1 ≠ 0)]

theorem compact_output (s c a : ℝ) (P : End) (hK : IsCompact K) :
    IsCompact ((fun y : Reading a × Reading a × ↥neutral =>
      observe (beam s c y.1 y.2.1) P y.2.2) '' (univ ×ˢ univ ×ˢ K)) := by
  letI := Sequence.compact_reading a
  let Y := Reading a × Reading a × ↥neutral
  have hb : ∀ x, Continuous (fun y : Y => beam s c y.1 y.2.1 x) :=
    beam_continuous _ _ continuous_fst.subtype_val continuous_snd.fst.subtype_val
  exact (isCompact_univ.prod (isCompact_univ.prod hK)).image <|
    move (reverse hb) (P.continuous.comp (move hb continuous_snd.snd))

theorem Fits.local_limit (hf : Fits ρ w S) {A : Finset Site} {P : End}
    (hp : Supported A P) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ r t : Reading a, ∀ x ∈ K,
        ‖observe (experiment ρ w (S h) (atPlanck β h) r t) P x -
          observe (beam s c r t) P x‖ < ε := by
  filter_upwards [hf.1.eventually (eventually_ge_atTop A),
    hf.estimate_compact ‖P‖ (norm_nonneg P) hK (compact_output s c a P hK) he]
      with h ha hh β hm r t x hx
  exact hh β hm r t x hx P (hp.mono ha) le_rfl
    ⟨(r,t,x),⟨mem_univ _,mem_univ _,hx⟩,rfl⟩

#print axioms Fits.estimate_compact
#print axioms compact_output
#print axioms Fits.local_limit

end ADM.Quantum.Osgood.Quadratic.Canonical
