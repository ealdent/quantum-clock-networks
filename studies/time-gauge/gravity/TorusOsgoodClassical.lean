import TorusOsgoodScale

/-! # Sufficient conditions entirely in physical coordinates -/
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


def measureAt (d : ℝ) (F : ℝ → Detector) := fun t => (F t).dilate d

/-- An approximation at one fixed inner cutoff, with no dependence on ℏ or
the outer section. Physical phase coordinates use the frame with unit 1. -/
structure ClassicalTest (T η δ : ℝ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (F G B V : ℝ → Detector) (R : Finset Site) (M : ℝ) : Prop where
  target : TimeContinuous G
  test : TimeContinuous B
  rate : TimeContinuous V
  slopes : ∀ t, |t| ≤ T → ∃ L : ℝ, ∀ᶠ r in 𝓝[≠] t, ∀ z,
    |(r-t)⁻¹ * ((B r).value z - (B t).value z)| ≤ L
  derivative : ∀ t, |t| ≤ T → ∀ z, HasDerivAt (fun r => (B r).value z) ((V t).value z) t
  value_error : ∀ t, |t| ≤ T → ∀ z, |(F t).value z - (B t).value z| ≤ η
  transport : ∀ t, |t| ≤ T → ∃ (H : Probe (Mode R)) (hH : JetCap univ H.env.val M 1),
    (B t).Lifts (embed R) H ∧ ∀ z, |(V t).value z +
      fullBracket (unitFrame β) ρ w t hH.probe z - (G t).value z| ≤ δ

variable {F G B V : ℝ → Detector} {η δ M : ℝ}

theorem ClassicalTest.realize (e : ClassicalTest T η δ β ρ w F G B V R M) :
    ∃ γ : ℝ, ∀ frame : ScaleTT.Frame, frame.width = β.width →
      ∃ P, ClockTest T η δ γ frame ρ w (measureAt frame.unit F) (measureAt frame.unit G)
        (measureAt frame.unit B) (measureAt frame.unit V) P := by
  obtain ⟨j,hj,hK⟩ := clock_sections β ρ w R
  let k := jetRate (Mode R) (M*1+M*1*1)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  refine ⟨j*k,?_⟩
  intro frame hb
  have parts (t : ℝ) : ∃ P : Detector, |t| ≤ T →
      ClockSections frame ρ w t (j*k) ((B t).dilate frame.unit) P ∧
      ∀ z, |(V t).value (frame.unit • z) + P.value z - (G t).value (frame.unit • z)| ≤ δ := by
    by_cases ht : |t| ≤ T
    · obtain ⟨H,hH,hL,hD⟩ := e.transport t ht
      have hw := hH.probe.dilate frame.positive.le
      have hl := hL.dilate frame.unit
      refine ⟨clockBracket frame ρ w t hw hl,fun _ =>
        ⟨hK frame hb t k hk hw hl (profile_cost hH frame.positive.le),?_⟩⟩
      intro z
      change |(V t).value (frame.unit • z) + fullBracket frame ρ w t hw z -
        (G t).value (frame.unit • z)| ≤ δ
      rw [bracket_units hb ρ w t hH.probe]
      exact hD _
    exact ⟨B t,fun h => (ht h).elim⟩
  choose P hP using parts
  refine ⟨P,e.target.dilate _,e.test.dilate _,e.rate.dilate _,?_,?_,
    fun t ht => (hP t ht).1,fun t ht z => e.value_error t ht (frame.unit • z),
    fun t ht => (hP t ht).2⟩
  · intro t ht
    obtain ⟨L,hL⟩ := e.slopes t ht
    exact ⟨L,hL.mono fun r hr => ae_of_all _ fun z => hr (frame.unit • z)⟩
  · exact fun t ht => ae_of_all _ fun z => e.derivative t ht (frame.unit • z)

#print axioms ClassicalTest.realize
end ADM.Quantum.Osgood
