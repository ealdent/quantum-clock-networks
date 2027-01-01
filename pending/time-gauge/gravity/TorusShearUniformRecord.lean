import TorusShearUniformTransfer
import TorusCanonicalCausalFringe

/-! # One translated detector and reference for all unknown kicks -/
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

theorem Tracks.retime (f : Tracks J R a ρ j d T Y b)
    (hm : Tendsto M atTop atTop) (l : ℝ) :
    Stages J R a ρ j d T (ShearGate.retime J R M Y l) (fun p t => Fock.flow (l*b p t)) where
  gate n L h t := advance_unit _ _ (M n) L (f.sa h t) l
  images {_} hK := by
    have hD := ((isCompact_Icc (a:= -|l|) (b:= |l|)).prod hK).image Fock.flow_law.joint
    exact ⟨_,hD,fun p hp t ht x hx =>
      ⟨(l*b p t,x),⟨abs_le.mp (scale_le le_rfl (f.range p hp t ht)),hx⟩,rfl⟩⟩
  limit {_ δ} hK hδ := by
    filter_upwards [hm.eventually (number_compact hK (half_pos hδ))] with n hn
    filter_upwards [f.transfer (number_sa (M n)) (-l) hK (half_pos hδ)] with L hL
    filter_upwards [hL] with h hh p hp t ht x hx
    have hs := hh p hp t ht x hx
    rw [neg_mul] at hs
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (pre J R a ρ j p h (kick (-(l*b p t)) (number (M n)) x)) _).trans_lt ?_
    rw [← map_sub (pre J R a ρ j p h),LinearIsometry.norm_map]
    exact (add_lt_add hs (hn x hx _)).trans_eq (add_halves δ)

theorem bare (z : Source) (l : ℝ) :
    Stages J R a ρ j d T (ray J R (fun _ _ => 1) z l) (fun _ _ => z.ideal l) where
  gate n L _ _ := send_unit _ _ n L (IsSelfAdjoint.one End) z l
  images {_} hK := by
    have hD := hK.image (z.ideal l).continuous
    exact ⟨_,hD,fun _ _ _ _ _ hx => mem_image_of_mem _ hx⟩
  limit {_ δ} hK hδ := by
    have f := constant (J:=J) (R:=R) (a:=a) (ρ:=ρ) (j:=j) (d:=d) (T:=T)
    filter_upwards [z.cutoff |l| hK (half_pos hδ)] with n hn
    filter_upwards [f.transfer (z.field_sa n) l hK (half_pos hδ)] with L hL
    filter_upwards [hL] with h hh p hp t ht x hx
    have hs := hh p hp t ht x hx
    rw [mul_one] at hs
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (pre J R a ρ j p h (kick l (z.field n) x)) _).trans_lt ?_
    rw [← map_sub (pre J R a ρ j p h),LinearIsometry.norm_map]
    exact (add_lt_add hs (hn x hx _ le_rfl)).trans_eq (add_halves δ)

theorem Tracks.delay (f : Tracks J R a ρ j d T Y b)
    (hm : Tendsto M atTop atTop) (z : Surface.Trial) (l r : ℝ) :
    Stages J R a ρ j d T (ShearGate.delayedTrial J R M Y z l r)
      (fun p t => (Regraph.move z (l*b p t)).detector.ideal r) := by
  have hu := ((f.retime hm (-l)).chain (bare z.detector r)).chain (f.retime hm l)
  simp only [Regraph.detector,Regraph.slide_ideal,neg_mul] at hu ⊢
  exact hu

#print axioms Tracks.retime
#print axioms bare
#print axioms Tracks.delay
end Uniform

namespace Counter
open Pair.Sample (ev)
open ADM.Gowdy.Weyl (phase)
open Regraph (Datum Mark Valid period quadrature)
variable {U : Datum}

/-- The coherent order test and the phase record use the very same runs. -/
theorem Fan.records (f : Fan u a j d T ε Γ) (w : Window u a)
    (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (J : Reserve E) (R : ℕ) (hm : Tendsto M atTop atTop)
    (g : Valid U) (m : Mark) (hK : IsCompact K) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : Marks in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ p, |p| ≤ d → ∀ t, |t| ≤ T → ∀ x ∈ K, ‖x‖ = 1 →
      let z := pointer u a (Γ p) j t
      let v := pre J R a ρ j p h x
      |ev v (Regraph.measure J R M w β ρ j g m n L h t 1) - Regraph.response z| < δ ∧
      ‖Regraph.compare J R M w β ρ j g m n L h t v - phase (-Real.sin z) • v‖ < δ := by
  let q := Regraph.quadrature g m
  let r : ℝ := -(1/4)
  have A := (Uniform.read f w hb β ρ J R).delay hm q (period m) r
  have B := Uniform.bare (J:=J) (R:=R) (a:=a) (ρ:=ρ) (j:=j) (d:=d) (T:=T)
    q.standard q.strength
  filter_upwards [(A.chain B).limit hK (half_pos hδ),
    (B.chain A).limit hK (half_pos hδ)] with n h₁ h₂
  filter_upwards [h₁,h₂] with L h₃ h₄
  filter_upwards [h₃,h₄] with h hh hk p hp t ht x hx hx'
  let z := pointer u a (Γ p) j t
  let b := Regraph.move q (period m*z)
  let v := pre J R a ρ j p h x
  have H : Causal.Report (Regraph.trial J R M w β ρ j g m n L h t)
      (reference J R q n L h t) (b.phase r) v δ := by
    refine ⟨A.gate n L h t,B.gate n L h t,b.phase_norm _,?_⟩
    have ha := hh p hp t ht x hx
    have hc := hk p hp t ht x hx
    erw [b.exchange,ContinuousLinearMap.smul_apply,map_smul] at ha
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (b.phase r • pre J R a ρ j p h
        (((b.standard.ideal b.strength * b.detector.ideal r)) x)) _).trans_lt ?_
    rw [← smul_sub,norm_smul,b.phase_norm,one_mul,norm_sub_rev (pre J R a ρ j p h _)]
    exact (add_lt_add ha hc).trans_eq (add_halves _)
  have he : b.phase r = phase (-Real.sin z) := Regraph.quadrature_phase g m z
  rw [he] at H
  refine ⟨?_,H.loop⟩
  have hi := H.imag_part (((pre J R a ρ j p h).norm_map x).trans hx')
  rw [Causal.fringe,phase,← Complex.cos_add_sin_I,← Complex.ofReal_cos,
    ← Complex.ofReal_sin,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,
    Complex.ofReal_re,zero_add,Real.sin_neg,abs_lt] at hi
  change |ev v (Causal.effect (Regraph.trial J R M w β ρ j g m n L h t)
    (reference J R q n L h t) Complex.I 1) - (1+Real.sin (Real.sin z))/2| < δ
  rw [abs_lt]
  constructor <;> linarith only [hi.1,hi.2]

#print axioms Fan.records
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
