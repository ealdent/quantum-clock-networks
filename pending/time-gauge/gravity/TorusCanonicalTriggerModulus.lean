import TorusCanonicalTriggerCompare
/-! # Uniform continuity over compact signal inputs, bounded strengths and the full chart -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
open Filter Set Successive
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
set_option maxHeartbeats 1800000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}
variable {n k : ℕ} {β : ScaleTT.Frame} {x : Fock.Space} {l v : ℝ}
  {r t : Reading a} {g : ℕ → Reading a} {f : ℕ → ℕ → Reading a}

private theorem act_joint {Z : Type} [TopologicalSpace Z] (q : Profile σ)
    (d : Slot) (y : X) (s c : ℝ) (i : Fin 2) {r : Z → Reading a}
    {l : Z → ℝ} {x : Z → Fock.Space}
    (hr : Continuous r) (hl : Continuous l) (hx : Continuous x) :
    Continuous (fun z => Successive.act q d y s c (r z) (l z) i (x z)) := by
  have ht := (Kick.epoch_continuous s c).comp (continuous_subtype_val.comp hr)
  have hh := (pair_cont q d y).comp (hl.prodMk (ht.prodMk hx))
  simp only [Function.comp_def] at hh
  fin_cases i
  · change Continuous (fun z => Successive.act q d y s c (r z) (l z) 0 (x z))
    simp only [Successive.act,fork_plus]
    exact continuous_const.smul (hx.add hh)
  change Continuous (fun z => Successive.act q d y s c (r z) (l z) 1 (x z))
  simp only [Successive.act,fork_minus]
  exact continuous_const.smul (hx.sub hh)

private theorem law_joint {Z : Type} [TopologicalSpace Z] (q : Profile σ)
    (d : Slot) (y : X) (s c : ℝ) (i j : Fin 2) {r t : Z → Reading a}
    {l v : Z → ℝ} {x : Z → Fock.Space}
    (hr : Continuous r) (ht : Continuous t) (hl : Continuous l) (hv : Continuous v)
    (hx : Continuous x) :
    Continuous (fun z => law q d y s c (r z) (t z) (l z) (v z) (x z) i j) :=
  (act_joint q d y s c j ht hv (act_joint q d y s c i hr hl hx)).norm.pow 2

theorem stable_uniform (q : Profile σ) (d : Slot) (y : X) (s c a C : ℝ)
    (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ ζ > (0:ℝ), ∀ e : ℝ, e < ζ → ∀ x ∈ K, ∀ r t : Reading a, ∀ l v : ℝ,
      |l| ≤ C → |v| ≤ C → StableAt q d y s c r t l v x e η := by
  letI := Sequence.compact_reading a
  let F (z : (Reading a × Reading a) × (Reading a × Reading a) × (ℝ × ℝ) × Fock.Space) :=
    gap q d y s c z.2.1.1 z.2.1.2 z.1.1 z.1.2 z.2.2.1.1 z.2.2.1.2 z.2.2.2
  have hc : Continuous F := by
    unfold F gap
    refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
    apply Continuous.abs
    apply Continuous.sub <;> apply law_joint <;> fun_prop
  have hk := isCompact_univ (X:=Reading a × Reading a)
  let A := Icc (-C) C
  have ha : IsCompact A := isCompact_Icc
  have hu := (hk.prod (hk.prod ((ha.prod ha).prod hK))).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨γ,hγ,hδ⟩ := _root_.Metric.uniformContinuousOn_iff.mp hu η hη
  refine ⟨γ/2,by positivity,fun e he x hx r t l v hl hv r' t' h₁ h₂ => ?_⟩
  let z := ((r,t),(l,v),x)
  have hz : z ∈ (univ ×ˢ ((A ×ˢ A) ×ˢ K)) :=
    ⟨mem_univ _,⟨abs_le.mp hl,abs_le.mp hv⟩,hx⟩
  have h := hδ ((r',t'),z) ⟨mem_univ _,hz⟩ ((r,t),z) ⟨mem_univ _,hz⟩ (by
    rw [Prod.dist_eq,Prod.dist_eq,dist_self]
    exact max_lt (max_lt (show |r'.val-r.val| < γ from by linarith)
      (show |t'.val-t.val| < γ from by linarith)) hγ)
  have zero : F ((r,t),z) = 0 := by simp [F,z,gap]
  rw [zero,Real.dist_eq,sub_zero] at h
  exact (le_abs_self _).trans h.le

#print axioms stable_uniform

end ADM.Quantum.Osgood.Quadratic.Canonical.Trigger
