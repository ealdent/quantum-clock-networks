import TorusShearUniformCompact

/-! # Combining uniform readout estimates through the actual bounded kicks -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
open Readout (pointer)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

variable {s c a T ε p h t d δ : ℝ} {u : Atlas s c} {j : Fin 5}
  {Γ : ℝ → ℝ → TorusAtlas.State} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {E : Fock.Lift.Scheme} {J : Reserve E} {R : ℕ} {w : Window u a}
  {K : Set Fock.Space} {M : ℕ → Marks}

namespace Uniform
open ADM.Slice (kick)
open Surface (Source)
variable {Y : ℝ → ℝ → End} {b : ℝ → ℝ → ℝ}

/-- Both parameters are inside every limit. The control Y is independent of p. -/
structure Tracks (J : Reserve E) (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (d T : ℝ) (Y : ℝ → ℝ → End) (b : ℝ → ℝ → ℝ) : Prop where
  sa : ∀ h t, IsSelfAdjoint (Y h t)
  bound : ∀ h t, ‖Y h t‖ ≤ 1
  range : ∀ p, |p| ≤ d → ∀ t, |t| ≤ T → |b p t| ≤ 1
  limit : ∀ {K : Set Fock.Space} {δ : ℝ}, IsCompact K → 0 < δ →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ p, |p| ≤ d → ∀ t, |t| ≤ T → ∀ x ∈ K,
      ‖Y h t (pre J R a ρ j p h x) - (b p t:ℂ) • pre J R a ρ j p h x‖ < δ

theorem read (f : Counter.Fan u a j d T ε Γ) (w : Window u a)
    (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (J : Reserve E) (R : ℕ) :
    Tracks J R a ρ j d T (sampleAt w β ρ j) (fun p => pointer u a (Γ p) j) where
  sa := sampleAt_sa w β ρ j
  bound := sampleAt_norm w β ρ j
  range p hp _ ht := ((f.rays p hp).bound w ht).trans (by norm_num)
  limit := f.compact w hb β ρ J R

theorem constant :
    Tracks J R a ρ j d T (fun _ _ => 1) (fun _ _ => 1) where
  sa _ _ := IsSelfAdjoint.one End
  bound _ _ := (1:End).opNorm_le_bound zero_le_one
    (fun x => by rw [ContinuousLinearMap.one_apply,one_mul])
  range _ _ _ _ := by simp
  limit {_ _} _ hδ := by
    filter_upwards with h p _ t _ x _
    simpa using hδ

theorem Tracks.transfer (f : Tracks J R a ρ j d T Y b) {B : WaveOp}
    (hb : IsSelfAdjoint B) (l : ℝ) (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ p, |p| ≤ d → ∀ t, |t| ≤ T → ∀ x ∈ K,
      ‖kick l (jointOp J R L (Y h t) B) (pre J R a ρ j p h x) -
        pre J R a ρ j p h (kick (l*b p t) B x)‖ < δ := by
  let σ := δ / (|l|+1)
  let η := σ / (2+‖B‖)
  have hσ : 0 < σ := by unfold σ;positivity
  have hη : 0 < η := by unfold η;positivity
  obtain ⟨D,hD,hstage⟩ := stage B hK |l|
  filter_upwards [carrierOp_limit B hD hη] with L hL
  filter_upwards [f.limit hD hη,f.limit (hD.image B.continuous) hη]
    with h h₁ h₂ p hp t ht x hx
  rw [← scale_kick]
  refine (Kick.bound ((b p t:ℂ) • B) (jointOp_sa (L:=L) (J:=J) (R:=R) (f.sa h t) hb)
    (pre J R a ρ j p h) x (ε:=σ) (le_refl |l|) ?_).trans_lt ?_
  · intro r hr
    rw [scale_kick,ContinuousLinearMap.smul_apply,map_smul]
    let y := kick (r*b p t) B x
    have hy := hstage x hx _ (scale_le hr (f.range p hp t ht))
    refine (jordan_error (Y h t) (carrierOp J R L B).val (f.bound h t) (f.range p hp t ht)
      (pre J R a ρ j p h y) (pre J R a ρ j p h (B y))).trans ?_
    rw [pre_error]
    have hu : (2+‖B‖)*η = σ := mul_div_cancel₀ _ (by positivity)
    have h₃ := mul_le_mul (carrierOp_norm J R L B) (h₁ p hp t ht y hy).le
      (norm_nonneg _) (norm_nonneg B)
    exact (add_le_add (add_le_add (hL J R y hy).le (h₂ p hp t ht (B y)
      (mem_image_of_mem _ hy)).le) h₃).trans_eq (by linarith only [hu])
  · have he : σ * (|l|+1) = δ := div_mul_cancel₀ _ (by positivity)
    exact (mul_lt_mul_of_pos_left (lt_add_one _) hσ).trans_eq he

/-- A common compact range for intermediate states lets both orderings use
the same finite cutoffs, also when a kick is unknown. -/
structure Stages (J : Reserve E) (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (d T : ℝ) (U : Wire) (A : ℝ → ℝ → WaveOp) : Prop where
  gate : ∀ n L h t, U n L h t ∈ unitary End
  images : ∀ {K : Set Fock.Space}, IsCompact K → ∃ D : Set Fock.Space, IsCompact D ∧
    ∀ p, |p| ≤ d → ∀ t, |t| ≤ T → ∀ x ∈ K, A p t x ∈ D
  limit : ∀ {K : Set Fock.Space} {δ : ℝ}, IsCompact K → 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ p, |p| ≤ d → ∀ t, |t| ≤ T → ∀ x ∈ K,
      ‖U n L h t (pre J R a ρ j p h x) - pre J R a ρ j p h (A p t x)‖ < δ

theorem Stages.chain {U V : Wire} {A B : ℝ → ℝ → WaveOp}
    (f : Stages J R a ρ j d T U A) (g : Stages J R a ρ j d T V B) :
    Stages J R a ρ j d T (fun n L h t => U n L h t * V n L h t)
      (fun p t => A p t * B p t) where
  gate n L h t := (unitary End).mul_mem (f.gate n L h t) (g.gate n L h t)
  images {_} hK := by
    obtain ⟨D,hD,hg⟩ := g.images hK
    obtain ⟨W,hW,hf⟩ := f.images hD
    exact ⟨W,hW,fun p hp t ht x hx => hf p hp t ht _ (hg p hp t ht x hx)⟩
  limit {_ δ} hK hδ := by
    obtain ⟨D,hD,hg⟩ := g.images hK
    filter_upwards [f.limit hD (half_pos hδ),g.limit hK (half_pos hδ)] with n h₁ h₂
    filter_upwards [h₁,h₂] with L h₃ h₄
    filter_upwards [h₃,h₄] with h ho hi p hp t ht x hx
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (U n L h t (pre J R a ρ j p h (B p t x))) _).trans_lt ?_
    rw [← map_sub,Causal.apply_norm (f.gate n L h t)]
    exact (add_lt_add (hi p hp t ht x hx) (ho p hp t ht _ (hg p hp t ht x hx))).trans_eq
      (add_halves δ)

#print axioms read
#print axioms constant
#print axioms Tracks.transfer
#print axioms Stages.chain
end Uniform
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
