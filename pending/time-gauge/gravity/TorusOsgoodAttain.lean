import TorusOsgoodSharp

/-! # Compact readouts and asymptotically norm-one sharp initial selectors -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open AntiWick (Fock)
open AntiWick.Infinite (analyze law resolution_sq operator operator_sub operator_norm
  operator_selfAdjoint operator_const diagonal diagonal_integrable operator_square)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1200000
variable {κ : Type} [DecidableEq κ]

open AntiWick (Invariant)
open AntiWick.Infinite (AllMode neutral physical component)

open AntiWick.Infinite (embed End)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A₀ B₀ P₀ : Detector} {h a b c : ℝ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window time time_mem continuum rate)
variable {s : ℝ} {u : Atlas s c}

open TorusAtlas (weaken cutoff includeFinite)
open TorusAtlas.Clip (data restrict projection compactSet)
open TorusQuantum (modeIn decode)
variable {frame β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {R S : Finset Site}


variable {F G U : ℝ → Detector} {α : ℝ → ℝ} {ι : Type} {L : Filter ι}
  {b₀ : ι → ScaleTT.Frame} {v : ι → ↥neutral}

/-- The compact data can include time. An energy separating an orbit suffices,
provided the readout is constant on that orbit. -/
theorem Reading.of_compact {K : Type*} [TopologicalSpace K] [T2Space K]
    {B : Set K} {E H : K → ℝ} (hk : IsCompact B)
    (he : ContinuousOn E B) (hu : ContinuousOn H B)
    (hn : ∀ x ∈ B, 0 ≤ E x) (hz : ∀ x ∈ B, E x = 0 → H x = 0)
    (h : ∀ t, |t| ≤ T → ∀ z, ∃ x ∈ B,
      E x ≤ (F t).value z ∧ H x = (U t).value z - α t) :
    Reading T F U α := by
  constructor
  · obtain ⟨M,hM⟩ := hk.bddAbove_image hu.abs
    refine ⟨M,fun t ht z => ?_⟩
    obtain ⟨x,hx,_,e⟩ := h t ht z
    rw [← e]
    exact hM ⟨x,hx,rfl⟩
  · intro ε hε
    obtain ⟨δ,hδ,hc⟩ := compact_modulus hk he hu hn hz ε hε
    refine ⟨δ,hδ,fun t ht z he' => ?_⟩
    obtain ⟨x,hx,hx',e⟩ := h t ht z
    rw [← e]
    exact hc _ hx (hx'.trans_lt he')

theorem shrinking_scale {f h : ι → ℝ} (hf : Tendsto f L (𝓝 0))
    (hh : Tendsto h L (𝓝 0)) (hp : ∀ j, 0 < h j) :
    ∃ ε : ι → ℝ, (∀ j, 0 < ε j) ∧ Tendsto ε L (𝓝 0) ∧
      Tendsto (fun j => f j / ε j) L (𝓝 0) := by
  let g (j : ι) := Real.sqrt (|f j| + h j)
  have e : ∀ j, 0 < g j := fun j => Real.sqrt_pos.mpr (by have := hp j; positivity)
  have he : Tendsto g L (𝓝 0) := by
    simpa only [abs_zero,zero_add,Real.sqrt_zero] using (hf.abs.add hh).sqrt
  refine ⟨g,e,he,squeeze_zero_norm (fun j => ?_) he⟩
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (e j),div_le_iff₀ (e j)]
  rw [← sq]
  unfold g
  rw [Real.sq_sqrt (by have := hp j; positivity)]
  exact le_add_of_nonneg_right (hp j).le

/-- One normalized concentrating family suffices for nonvanishing localizers.
The localized operator bound then holds on the entire physical space. -/
theorem Comparison.attain (p : Comparison T D C β ρ w F G) (r : Reading T F U α)
    (ht : 0 ≤ T) (hb : ∀ j, (b₀ j).width = β.width)
    (hh : Tendsto (fun j => (b₀ j).hbar) L (𝓝 0))
    (hv : ∀ᶠ j in L, ‖v j‖ = 1)
    (hy : Tendsto (fun j => expect ((F 0).dilate (b₀ j).unit).act (v j)) L (𝓝 0)) :
    ∃ ε : ι → ℝ, (∀ j, 0 < ε j) ∧ Tendsto ε L (𝓝 0) ∧
      let X := fun j => ((F 0).dilate (b₀ j).unit).sharp (ε j)
      Tendsto (fun j => ‖(X j).act‖) L (𝓝 1) ∧ UniformZero L T (fun j t =>
        ‖(pull (b₀ j) ρ w t (U t) - (α t:ℂ) • (1:End)) * (X j).act‖) := by
  obtain ⟨ε,hp,he,hq⟩ := shrinking_scale hy hh (fun j => (b₀ j).hbar_pos)
  refine ⟨ε,hp,he,?_,p.localized r ht hb hh (sharp_window _ he
    (Eventually.of_forall fun j => (hp j).le))⟩
  have h₀ := (p.classical 0 (by rwa [abs_zero])).1
  exact sharp_full (Eventually.of_forall hp)
    (Eventually.of_forall fun j z => h₀ ((b₀ j).unit • z)) hv hq

#print axioms Reading.of_compact
#print axioms shrinking_scale
#print axioms Comparison.attain
end ADM.Quantum.Osgood
