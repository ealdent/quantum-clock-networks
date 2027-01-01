import TorusCanonicalSuccessiveRegion
/-! # The measured 2 × 2 table remains non-product after display selection -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Successive
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1600000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}

open MeasureTheory
attribute [local instance] reading_open
variable {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {μ : Measure (Reading a × Reading a)} [IsFiniteMeasure μ] {B : Set (ℝ × ℝ)}

/-- The signed minor is bounded away from zero uniformly over matched
calibrations, both observation times and the entire indicated part of K. -/
theorem Ready.minor_bound (H : Ready R N q d y C K) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ r t : Reading a, ∀ l v, |l| ≤ C → |v| ≤ C →
        Linked (law q d y s c r t l v x) →
        1/512 < minor (fun i j => sample R (N h) q d y h β r t l v x univ {(i,j)}) := by
  filter_upwards [H.near,R.loss_small.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/384))]
    with h hn he β hm x hx hx₁ r t l v hl hv hf
  apply hf.bounds.robust
  intro i j
  have hi := hn.event H.reach hm hx hx₁ r t hl hv univ {(i,j)}
  rw [displays_all,one_mul,singleton] at hi
  exact hi.trans (by linarith only [he])

def predicted (q : Profile σ) (d : Slot) (y : X) (s c l v : ℝ) (x : Fock.Space)
    (μ : Measure (Reading a × Reading a)) (B : Set (ℝ × ℝ)) (i j : Fin 2) :=
  (∫ z in footprint B, law q d y s c z.1 z.2 l v x i j ∂μ) / μ.real (footprint B)

theorem predicted_bounds (hx : ‖x‖ = 1) (hb : MeasurableSet B) (hp : 0 < μ.real (footprint B))
    (hw : ∀ r t : Reading a, (r.val,t.val) ∈ B → Linked (law q d y s c r t l v x)) :
    Bounds (predicted q d y s c l v x μ B) := by
  let f (i j : Fin 2) (z : Reading a × Reading a) := law q d y s c z.1 z.2 l v x i j
  have ht (i j : Fin 2) : IntegrableOn (f i j) (footprint B) μ := by
    refine Integrable.of_bound (law_cont q d y s c a l v x i j).aestronglyMeasurable 1 ?_
    refine ae_of_all _ fun z => ?_
    have hg := flags_unit q d y s c z.1 z.2 l v hx {(i,j)}
    rw [singleton] at hg
    rw [Real.norm_eq_abs,abs_of_nonneg hg.1]
    exact hg.2
  have low (i j : Fin 2) (h₀ : ∀ z ∈ footprint (a:=a) B, 1/8 ≤ f i j z) :
      1/8 ≤ predicted q d y s c l v x μ B i j := by
    apply (le_div_iff₀ hp).mpr
    have hh := setIntegral_mono_on (integrableOn_const (C:=(1:ℝ)/8)) (ht i j)
      (footprint_meas hb) h₀
    rw [setIntegral_const,smul_eq_mul,mul_comm] at hh
    exact hh
  have high (i j : Fin 2) (h₀ : ∀ z ∈ footprint (a:=a) B, |f i j z| ≤ 1/64) :
      |predicted q d y s c l v x μ B i j| ≤ 1/64 := by
    have hnn : 0 ≤ predicted q d y s c l v x μ B i j := by
      unfold predicted law
      exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) hp.le
    rw [abs_of_nonneg hnn,predicted]
    apply (div_le_iff₀ hp).mpr
    have hh := setIntegral_mono_on (ht i j) (integrableOn_const (C:=(1:ℝ)/64))
      (footprint_meas hb) (fun z hz => (le_abs_self _).trans (h₀ z hz))
    rw [setIntegral_const,smul_eq_mul,mul_comm] at hh
    exact hh
  exact ⟨low 0 0 (fun z hz => (hw z.1 z.2 hz).bounds.left),
    low 1 1 (fun z hz => (hw z.1 z.2 hz).bounds.right),
    high 0 1 (fun z hz => (hw z.1 z.2 hz).bounds.upper),
    high 1 0 (fun z hz => (hw z.1 z.2 hz).bounds.lower)⟩

/-- Only displayed scales and ports are selected. No conditioning on true
times occurs in the finite-h experimental probability. -/
def observed (R : Protocol P L Y) (N : ℝ → ℕ) (q : Profile σ) (d : Slot) (y : X)
    (β : ScaleTT.Frame) (l v : ℝ) (x : Fock.Space)
    (μ : Measure (Reading a × Reading a)) (B : Set (ℝ × ℝ)) (h : ℝ) (i j : Fin 2) :=
  pooled R N q d y β l v x μ B {(i,j)} h / pooled R N q d y β l v x μ B univ h

theorem Ready.prior_minor (H : Ready R N q d y C K)
    (hm : Pair.Matched s β) (hx : x ∈ K) (hx₁ : ‖x‖ = 1) (hl : |l| ≤ C) (hv : |v| ≤ C)
    (hb : MeasurableSet B) (hf : ∀ᵐ z ∂μ, (z.1.val,z.2.val) ∉ frontier B)
    (hp : 0 < μ.real (footprint B))
    (hw : ∀ r t : Reading a, (r.val,t.val) ∈ B → Linked (law q d y s c r t l v x)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < pooled R N q d y β l v x μ B univ h ∧
      1/512 < minor (observed R N q d y β l v x μ B h) := by
  have hi (i j : Fin 2) :
      ∀ᶠ h : ℝ in 𝓝[>] 0, |observed R N q d y β l v x μ B h i j -
        predicted q d y s c l v x μ B i j| ≤ 1/64 := by
    have ht := (H.conditional hm hx hx₁ hl hv hb hf hp {(i,j)}).2
    simp_rw [singleton] at ht
    filter_upwards [_root_.Metric.tendsto_nhds.mp ht _ (by norm_num : (0:ℝ)<1/64)] with h hh
    rw [Real.dist_eq] at hh
    exact hh.le
  have hs := (H.conditional hm hx hx₁ hl hv hb hf hp univ).1
  filter_upwards [hs,eventually_all.mpr (fun i => eventually_all.mpr (hi i))] with h hh he
  exact ⟨hh,(predicted_bounds hx₁ hb hp hw).robust he⟩

#print axioms Ready.minor_bound
#print axioms predicted_bounds
#print axioms Ready.prior_minor

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
