import TorusShearUniformSensor

/-! # Finite apparatus, one common schedule and two-sided clock resolution -/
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

namespace Counter
open Synthesis
open Regraph (Datum Mark Valid period)
variable {U : Datum} {b v : ℝ}

structure Settings where
  n : ℕ
  k : ℕ
  L : Marks
  limit : ℝ
  cutoff : 1 ≤ n
  length : 1 ≤ k
  positive : 0 < limit

/-- The apparatus remains fixed over the whole band. Only its query duration
is varied. The launch X carries the unknown momentum, with the other arm
produced by true oscillator parity. -/
structure Calibrated (u : Atlas s c) (a : ℝ) (j : Fin 5)
    (Γ : ℝ → ℝ → TorusAtlas.State) (b d T δ : ℝ)
    (D : ℝ → Synthesis.Device) (X : ℝ → ↥neutral) : Prop where
  accuracy : 0 < δ
  run : ∀ p, b ≤ |p| → |p| ≤ d → ∀ t, |t| ≤ T →
    Resolved (D t) (optic j) (X p) (mirror j (X p))
      (pointer u a (Γ p) j t) (pointer u a (Γ (-p)) j t) δ ∧
    ‖⟪X p,mirror j (X p)⟫_ℂ‖ ≤ δ

theorem Band.schedule (r : Band u a j b d T ε v Γ)
    (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) (J : Reserve E) (R : ℕ) (hm : Tendsto M atTop atTop)
    (g : Valid U) (m : Mark) (hK : IsCompact K) :
    ∃ S : ℝ → Settings, ∀ δ, 0 < δ → ∀ h, 0 < h → h < (S δ).limit →
      ∀ x ∈ K, ‖x‖ = 1 →
      Calibrated u a j Γ b d T δ
        (sensor J R M w β ρ j g m (S δ).n (S δ).k (S δ).L h)
        (fun p => pre J R a ρ j p h x) := by
  have H (δ : ℝ) (hδ : 0 < δ) :
      ∃ z : Settings, ∀ h, 0 < h → h < z.limit → ∀ x ∈ K, ‖x‖ = 1 →
        Calibrated u a j Γ b d T δ
          (sensor J R M w β ρ j g m z.n z.k z.L h) (fun p => pre J R a ρ j p h x) := by
    have hh := r.phases (w:=w) (β:=β) (ρ:=ρ) (J:=J) (R:=R) hb hm g m hK hδ
    obtain ⟨n,hn,hn'⟩ := (hh.and (eventually_ge_atTop 1)).exists
    obtain ⟨k,hk,hk'⟩ := (hn.and (eventually_ge_atTop 1)).exists
    obtain ⟨L,hL⟩ := hk.exists
    rw [eventually_nhdsWithin_iff] at hL
    obtain ⟨H,hH,hsub⟩ := Metric.mem_nhds_iff.mp hL
    refine ⟨⟨n,k,L,H,hn',hk',hH⟩,?_⟩
    intro h hh₀ hh' x hx hx'
    refine ⟨hδ,?_⟩
    intro p hl hp t ht
    have hi : h ∈ Metric.ball (0:ℝ) H := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hh₀]
      exact hh'
    rw [mirror_switch]
    exact hsub hi hh₀ p hl hp t ht x hx hx'
  choose S hs using H
  refine ⟨fun δ => if h : 0 < δ then S δ h else S 1 zero_lt_one,?_⟩
  intro δ hδ
  simp only [dif_pos hδ]
  exact hs δ hδ

variable {D : ℝ → Synthesis.Device} {X : ℝ → ↥neutral} {τ : ℝ}

def coherent (D : Synthesis.Device) (j : Fin 5) (x : ↥neutral) :=
  Synthesis.score D (optic j) (mixer (mirror j) x)

def mixture (D : Synthesis.Device) (j : Fin 5) (x : ↥neutral) (r : ℝ) :=
  blend D (optic j) x (mirror j x) r

theorem Calibrated.fringe (q : Calibrated u a j Γ b d T δ D X)
    (hl : b ≤ |p|) (hp : |p| ≤ d) (ht : |t| ≤ T) :
    |coherent (D t) j (X p) - (1/2 - dial u a j Γ p t/4)| < δ ∧
    ∀ r ∈ Icc (0:ℝ) 1, |mixture (D t) j (X p) r - 1/2| < δ := by
  have h := (q.run p hl hp t ht).1
  have hc := h.coherent _ Complex.norm_I
  rw [h.phase,← mixer_cat (Q:=mirror j) (x:=X p) rfl,signed_phase] at hc
  exact ⟨hc,fun _ hr => blend_close hr h.arm₁ h.arm₂⟩

theorem Calibrated.recoil (q : Calibrated u a j Γ b d T δ D X) (w : Window u a)
    (r : Band u a j b d T ε v Γ) (hl : b ≤ |p|) (hp : |p| ≤ d)
    (he : δ ≤ v*|t|/64) (ht : |t| ≤ T) :
    Recoil (D t) j (X p) (rise u a j p * |t|) := by
  have hm := r.mirrored hl hp
  obtain ⟨h,hxy⟩ := q.run p hl hp t ht
  exact Resolved.recoil (Q:=mirror j) rfl rfl h hxy (hm.positive.bound w ht)
    (hm.reflected.bound w ht) (hm.gap t ht) q.accuracy (he.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (r.lower p hl hp)
        (abs_nonneg _)) (by norm_num)))

/-- Time differences on a fixed unknown launch. Different launches need not
agree on the conversion of the reading to elapsed seconds. -/
theorem Calibrated.ticks (q : Calibrated u a j Γ b d T δ D X)
    (r : Band u a j b d T ε v Γ) (hl : b ≤ |p|) (hp : |p| ≤ d)
    (ht : |t| ≤ T) (hτ : |τ| ≤ T) :
    v*|t-τ|/4 - 2*δ < |coherent (D t) j (X p) - coherent (D τ) j (X p)| := by
  have h := (mul_le_mul_of_nonneg_right (r.lower p hl hp) (abs_nonneg (t-τ))).trans
    (r.ticks p hl hp t τ ht hτ).1
  let f := fun z => 1/2 - dial u a j Γ p z/4
  let e := fun z => coherent (D z) j (X p)
  have h₁ : |f t - e t| < δ := by rw [abs_sub_comm];exact (q.fringe hl hp ht).1
  have h₂ : |e τ - f τ| < δ := (q.fringe hl hp hτ).1
  have h₃ : v*|t-τ|/4 ≤ |f t - f τ| := by
    unfold f
    rw [sub_sub_sub_cancel_left,abs_sub_comm (dial u a j Γ p τ/4),← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact div_le_div_of_nonneg_right h (by norm_num)
  change _ < |e t - e τ|
  linarith only [h₃,h₁,h₂,abs_sub_le (f t) (e t) (f τ),abs_sub_le (e t) (e τ) (f τ)]

#print axioms Band.schedule
#print axioms Calibrated.fringe
#print axioms Calibrated.recoil
#print axioms Calibrated.ticks
end Counter
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
