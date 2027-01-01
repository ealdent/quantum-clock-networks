import TorusCanonicalSuccessiveCat
import TorusCanonicalSuccessiveIntervention
/-! # A common finite detector and two related tests -/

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

open ADM.Slice.LocalAction.Torus (chord)

theorem pair_cont (q : Profile σ) (d : Slot) (y : X) :
    Continuous (fun z : ℝ × ℝ × Fock.Space => pairKick q d y z.1 z.2.1 z.2.2) := by
  have he := (Fock.Pulse.localUnitary_joint q d).comp
    (show Continuous (fun z : ℝ × ℝ × Fock.Space => (-z.1,z.2.1,y,z.2.2)) from by fun_prop)
  have hf := (Fock.Pulse.localUnitary_joint q d).comp
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_const (y:=(0:X))).prodMk he)))
  simp only [Function.comp_def] at hf
  simp only [pairKick,ContinuousLinearMap.mul_apply]
  exact hf

theorem act_cont {Z : Type} [TopologicalSpace Z] (q : Profile σ) (d : Slot) (y : X)
    (s c l : ℝ) (i : Fin 2) {r : Z → Reading a} {x : Z → Fock.Space}
    (hr : Continuous r) (hx : Continuous x) :
    Continuous (fun z => act q d y s c (r z) l i (x z)) := by
  have ht := (Kick.epoch_continuous s c).comp (continuous_subtype_val.comp hr)
  have hh := (pair_cont q d y).comp ((continuous_const (y:=l)).prodMk (ht.prodMk hx))
  simp only [Function.comp_def] at hh
  fin_cases i
  · change Continuous (fun z => act q d y s c (r z) l 0 (x z))
    simp only [act,fork_plus]
    exact continuous_const.smul (hx.add hh)
  change Continuous (fun z => act q d y s c (r z) l 1 (x z))
  simp only [act,fork_minus]
  exact continuous_const.smul (hx.sub hh)

theorem law_cont (q : Profile σ) (d : Slot) (y : X) (s c a l v : ℝ)
    (x : Fock.Space) (i j : Fin 2) :
    Continuous (fun z : Reading a × Reading a => law q d y s c z.1 z.2 l v x i j) :=
  (act_cont q d y s c v j continuous_snd (act_cont q d y s c l i continuous_fst
    continuous_const)).norm.pow 2

/-- The correlations hold on a neighborhood, not just when the epochs agree. -/
theorem linked_near {r t : Reading a} {l v : ℝ} {x : Fock.Space}
    (H : Linked (law q d y s c r t l v x)) :
    ∀ᶠ z : Reading a × Reading a in 𝓝 (r,t), Linked (law q d y s c z.1 z.2 l v x) := by
  have ht (i j : Fin 2) := (law_cont q d y s c a l v x i j).continuousAt (x:=(r,t))
  filter_upwards [(ht 0 0).eventually (lt_mem_nhds H.left),
    (ht 1 1).eventually (lt_mem_nhds H.right),(ht 0 1).eventually (gt_mem_nhds H.upper),
    (ht 1 0).eventually (gt_mem_nhds H.lower)] with z ha hb hc hd
  exact ⟨ha,hb,hc,hd⟩

private theorem faint (q : Profile σ) (d : Slot) (y : X) (η : ℝ) (hK : IsCompact K) :
    ∃ v : ℝ, v ≠ 0 ∧ ∀ x ∈ K, ‖pairKick q d y v η x - x‖ < 1/32 := by
  let f (z : ℝ × Fock.Space) := ‖pairKick q d y z.1 η z.2 - z.2‖
  have hf := (pair_cont q d y).comp
    (show Continuous (fun z : ℝ × Fock.Space => (z.1,η,z.2)) from by fun_prop)
  have hg : Continuous f := (hf.sub continuous_snd).norm
  have h0 : ∀ x : Fock.Space, f (0,x) = 0 := by
    intro x
    simp only [f,pairKick,neg_zero,Fock.Pulse.localUnitary,Fock.Pulse.U_zero,mul_one,
      ContinuousLinearMap.one_apply,sub_self,norm_zero]
  obtain ⟨n,hn⟩ := (Spectrum.small_compact
    tendsto_one_div_add_atTop_nhds_zero_nat hK hg h0 (by norm_num : (0:ℝ)<1/32)).exists
  exact ⟨1 / ((n:ℝ)+1),by positivity,hn⟩

/-- The same local packets can demonstrate two different phenomena.
1. An unobserved earlier test changes a later marginal.
2. Two later tests have correlated outcomes even after the marginals are refitted. -/
structure Setting (L : ArrayClock p b s c a) (q : Profile σ) (d : Slot) (y : X)
    (r t : Reading a) (l v : ℝ) (K : Set Fock.Space) (z : Fock.Space) : Prop where
  silent : SilentShift L.scan y
  separate : σ+σ < chord 0 y
  start : r.val = 0
  later : 0 < t.val
  norm : ‖z‖ = 1
  links : Linked (law q d y s c t t v v z)
  shift : ∀ x ∈ K, ‖x‖ = 1 →
    flags q d y s c r t l v x bright = 1/2 ∧ 3/4 < flags q d y s c r t 0 v x bright

theorem setting (L : ArrayClock p b s c a) (d : Slot)
    (ha : 0 < a) (hc : c ≠ 0) {radius τ : ℝ} (hr : 0 < radius) (ht : 0 < τ)
    (hK : IsCompact K) :
    ∃ (y : X) (σ : ℝ) (_ : 0 < σ) (q : Profile σ) (r t : Reading a) (l v : ℝ) (z : Fock.Space),
      ‖y‖ < radius ∧ t.val < τ ∧ Setting L q d y r t l v K z := by
  obtain ⟨y,hy,hsize,σ,hσ,hσ',hg⟩ := patch L hr
  let q := Smear.profile hσ hσ'
  obtain ⟨r,t,hr₀,ht₀,hτ,_,_,hh⟩ :=
    Causal.contrast_exists q q d s hg ha hc one_ne_zero ht
  let vac := Fock.embed Fock.ground
  obtain ⟨v,hv,hsmall⟩ := faint q d y (epoch s c t) (hK.insert vac)
  obtain ⟨l,hpair⟩ := tune_pair (r:=r) (t:=t) hh.inside hh.apart hv
  obtain ⟨z,hz,hlinked⟩ := correlated (Spectrum.Spectator.kick_unitary ..)
    (Spectrum.Spectator.kick_unitary ..) hpair Fock.ground_norm (hsmall vac (mem_insert ..))
  refine ⟨y,σ,hσ,q,r,t,l,v,z,hsize,hτ,hy,hg,hr₀,ht₀,hz,hlinked,fun x hx hx₁ => ?_⟩
  rw [bright_eq,bright_eq]
  constructor
  · exact half (Spectrum.Spectator.kick_unitary ..) (Spectrum.Spectator.kick_unitary ..) hpair hx₁
  have hi : pairKick q d y 0 (epoch s c r) = 1 := by
    simp only [pairKick,neg_zero,Fock.Pulse.localUnitary,Fock.Pulse.U_zero,mul_one]
  unfold marginal law updated act
  rw [hi]
  exact idle (Spectrum.Spectator.kick_unitary ..) hx₁
    ((hsmall x (mem_insert_of_mem _ hx)).trans (by norm_num))

#print axioms pair_cont
#print axioms act_cont
#print axioms law_cont
#print axioms linked_near
#print axioms setting

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
