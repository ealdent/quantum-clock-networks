import TorusOrbitBoundDynamics

/-! # A quantitative physical witness from a single moving trial -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)} {M : ℝ}


theorem mean_drift (A V P : Probe AllMode) (K : Fock AllMode →L[ℂ] Fock AllMode)
    {v : Fock AllMode} (hv : ‖v‖ ≤ 1) (hc : 0 ≤ C) (he : 0 ≤ ε)
    (hb : ∀ z, TangentBound D C ε ε (A.value z) (V.value z + P.value z))
    (hk : ‖K - P.op‖ ≤ η) :
    TangentBound D C ε (ε+η) (expect A.op v) (expect (V.op + K) v) := by
  have hA : (husimi v hv).Admissible (fun z => V.value z + P.value z) := by
    apply Law.bounded _ (V.measurable.add P.measurable) (b:=V.cap+P.cap)
    intro z
    exact (abs_add_le _ _).trans (add_le_add (V.bounded z) (P.bounded z))
  have hJ := (husimi v hv).tangent_bound hc he he (A.admissible hv) hA hb
  rw [probe_add_mean _ _ hv,A.mean hv] at hJ
  have hq := expect_le (B:=V.op+K) (R:=V.op+P.op) hv
    (by rwa [add_sub_add_left_eq_sub] : ‖V.op+K-(V.op+P.op)‖ ≤ η)
  intro r hr hu
  have ht := hJ r hr hu
  change |expect (V.op+P.op) v| ≤ _ * (expect A.op v + ε) + _ at ht
  rw [abs_le] at ht hq ⊢
  constructor <;> linarith only [ht,hq]

def observed (frame : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (F : ℝ → Detector) (x : ↥neutral) (t : ℝ) :=
  expect ((F t).dilate frame.unit).act (clockU frame ρ w t x)

theorem Dominates.witness {B : Trial T R} (h : Dominates D C ε β ρ w F B)
    (hc : 0 ≤ C) (he : 0 ≤ ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ frame : ScaleTT.Frame, frame.width = β.width →
    ∀ x : ↥neutral, ‖x‖ ≤ 1 →
      Witness D C T ε (ε+M*frame.hbar) (observed frame ρ w F x)
        (B.measure frame (fockPath frame ρ w x)) (B.current frame ρ w (fockPath frame ρ w x)) := by
  obtain ⟨m,hm,hu⟩ := B.error β ρ w
  refine ⟨m,hm,fun frame hb x hx => ?_⟩
  have hn (t : ℝ) : ‖fockPath frame ρ w x t‖ ≤ 1 := by
    change ‖clockU frame ρ w t x‖ ≤ 1
    rwa [LinearIsometryEquiv.norm_map]
  refine ⟨fun t ht => ?_,fun _ ht => B.measure_deriv frame ρ w hx ht,fun t ht => ?_⟩
  · exact expect_le (B:=((F t).dilate frame.unit).op) (R:=(B.observation frame t).op)
      (hn t) (operator_distance _ ((F t).dilate frame.unit).measurable ((F t).dilate frame.unit).bounded _ (B.observation frame t).measurable
        (B.observation frame t).bounded (fun z => h.close t ht (frame.unit • z)))
  · refine mean_drift ((F t).dilate frame.unit).toProbe (B.change frame t)
      (B.symbolRate frame ρ w ht) _ (hn t) hc he ?_ (hu frame hb t ht)
    intro z
    rw [B.total_eq hb]
    exact h.drift _ ht (frame.unit • z)

#print axioms Dominates.witness
end ADM.Quantum.Osgood
