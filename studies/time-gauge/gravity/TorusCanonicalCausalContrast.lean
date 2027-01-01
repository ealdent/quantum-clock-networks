import TorusCanonicalCausalConditional

/-! # Same strengths and epochs, changing only the second center -/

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

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Spectrum (ArrayClock Protocol displacement_pos)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {τ : ℝ} {p₀ : Profile τ} {b₀ : Slot}
  {L : ArrayClock p₀ b₀ s c a} {R : Protocol P L K} {N : ℝ → ℕ}

def trial (r t : Reading a) (l j : ℝ) (y z : X) : Question a :=
  ⟨r,t,y,z,l,j,1,norm_one⟩

theorem opposite (y : X) : chord y (fun i => y i + π) = 1 := by
  have h := ADM.Slice.LocalAction.Torus.chord_coord_le y (fun i => y i + π) 0
  rw [show y 0 - (y 0 + π) = -π by ring,neg_div,Real.sin_neg,Real.sin_pi_div_two,
    abs_neg,abs_one] at h
  exact le_antisymm (ADM.Slice.LocalAction.Torus.chord_le_one _ _) h

/-- One tested pair at the same offset and two different centers. -/
structure Contrast (p : Profile δ) (q : Profile σ) (b : Slot) (s c : ℝ)
    (r t : Reading a) (l j : ℝ) (y z : X) : Prop where
  inside : signal p q b b s c r t y y ≠ 0
  apart : δ + σ + |epoch s c t - epoch s c r|/2 < chord y z
  high : (trial r t l j y y).chance p q b b s c 1 = 1
  low : (trial r t l j y z).chance p q b b s c 1 = 0

/-- The budget τ can be arbitrarily small. The tuned j is finite once
the offset has been chosen, with no uniform bound as the gap shrinks. -/
theorem contrast_exists (p : Profile δ) (q : Profile σ) (b : Slot) (s : ℝ)
    {y z : X} (hyz : δ + σ < chord y z) (ha : 0 < a) (hc : c ≠ 0)
    {l : ℝ} (hl : l ≠ 0) {e : ℝ} (he : 0 < e) :
    ∃ r t : Reading a, r.val = 0 ∧ 0 < t.val ∧ t.val < e ∧
      ∃ j : ℝ, j ≠ 0 ∧ Contrast p q b s c r t l j y z := by
  have hs := (Measurement.signal_near p q b s 0 hc).filter_mono (nhdsGT_le_nhdsNE _)
  have hg := ((Measurement.epoch_shift s 0 hc).mono_left (nhdsGT_le_nhdsNE _)).mono_right
    nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0,
      δ + σ + |epoch s c t - epoch s c 0|/2 < chord y z :=
    ((hg.abs.div_const 2).const_add (δ+σ)).eventually
      (gt_mem_nhds (by simpa only [abs_zero,zero_div,add_zero] using hyz))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (min e a) :=
    Ioo_mem_nhdsGT (lt_min he ha)
  obtain ⟨t,ht,hs',hsmall'⟩ := (hp.and (hs.and hsmall)).exists
  let r : Reading a := ⟨0,by simpa only [abs_zero] using ha.le⟩
  let v : Reading a := ⟨t,by rw [abs_of_pos ht.1]; exact (lt_min_iff.mp ht.2).2.le⟩
  have hlow : δ + σ + |epoch s c v - epoch s c r|/2 < chord y z := hsmall'
  have hn : signal p q b b s c r v y y ≠ 0 := hs' y
  let j := -π/(l*(signal p q b b s c r v y y).im)
  have hhigh : twist l j (signal p q b b s c r v y y) = -1 := tune hn hl
  have hj : j ≠ 0 := by
    intro hj
    rw [hj,twist,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero] at hhigh
    norm_num at hhigh
  refine ⟨r,v,rfl,ht.1,(lt_min_iff.mp ht.2).1,j,hj,hn,hlow,?_,?_⟩
  · change ‖twist l j (signal p q b b s c r v y y) - 1‖^2/4 = 1
    rw [hhigh,show (-1:ℂ) - 1 = -(2:ℂ) by norm_num,norm_neg,Complex.norm_ofNat]
    norm_num
  change ‖twist l j (signal p q b b s c r v y z) - 1‖^2/4 = 0
  rw [outside hlow,sub_self,norm_zero]
  norm_num

theorem Question.eventually_fits (Q : Question a) (R : Protocol P L K) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Q.fits (R.steps h) (_root_.Metric.closedBall 0 (R.steps h:ℝ)) := by
  have hn : Tendsto (fun h => (R.steps h:ℝ)) (𝓝[>] 0) atTop :=
    tendsto_natCast_atTop_atTop.comp R.grows
  filter_upwards [hn.eventually (eventually_ge_atTop ‖Q.y‖),
    hn.eventually (eventually_ge_atTop ‖Q.z‖),hn.eventually (eventually_ge_atTop |Q.l|),
    hn.eventually (eventually_ge_atTop |Q.j|)] with h hy hz hl hj
  exact ⟨by simpa only [_root_.Metric.mem_closedBall,dist_zero_right] using hy,
    by simpa only [_root_.Metric.mem_closedBall,dist_zero_right] using hz,hl,hj⟩

/-- A clock tape event may be chosen even after fixing the pulse comparison.
The bound pays for its actual mass. The two settings are alternatives. -/
theorem Together.separate (H : Together R N p q b b) {r t : Reading a}
    {l j : ℝ} {y z : X} (hc : Contrast p q b s c r t l j y z)
    {m : ℝ} (hmass : 0 < m) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ u₀ : Reading a, ∀ S : Finset (R.Tape h), m ≤ mass R h β u₀ x S →
      1 - ε < conditional R (N h) p q b b h β u₀ (trial r t l j y y) x S ∧
      conditional R (N h) p q b b h β u₀ (trial r t l j y z) x S < ε := by
  filter_upwards [H.conditioned hmass he,(trial r t l j y y).eventually_fits R,
    (trial r t l j y z).eventually_fits R] with h hh hi ho β hm x hx hx1 u₀ S hS
  have hb := hh β hm x hx hx1 u₀ _ hi S hS
  have hd := hh β hm x hx hx1 u₀ _ ho S hS
  rw [hc.high,abs_lt] at hb
  rw [hc.low,sub_zero,abs_lt] at hd
  exact ⟨by linarith [hb.1],hd.2⟩

#print axioms opposite
#print axioms contrast_exists
#print axioms Question.eventually_fits
#print axioms Together.separate

end ADM.Quantum.Osgood.Quadratic.Canonical.Causal
