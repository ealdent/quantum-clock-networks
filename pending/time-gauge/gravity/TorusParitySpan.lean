import TorusParityLinked

/-! # The norm-closed span of operators preserving any one site parity -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveParity
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short WaveRead AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

abbrev Operator := ↥neutral →L[ℂ] ↥neutral

def Respects (i : Site) (B : Operator) : Prop :=
  ∀ x : ↥neutral, ⟪parity i x,B (parity i x)⟫_ℂ = ⟪x,B x⟫_ℂ

def Basic (i j k : Site) : Set Operator :=
  {B | Respects i B ∨ Respects j B ∨ Respects k B}

/-- No restriction on the other sites or on total occupation. -/
def Alternatives (i j k : Site) := (Submodule.span ℂ (Basic i j k)).topologicalClosure

theorem of_commutes {B : Operator} (hc : ∀ x, B (parity i x) = parity i (B x)) :
    Respects i B := by
  intro x
  rw [hc]
  exact (parity i).inner_map_map _ _

theorem inclusion {B : Operator} (hb : Respects i B ∨ Respects j B ∨ Respects k B) :
    B ∈ Alternatives i j k :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (show B ∈ Basic i j k from hb))

def offset (k : Site) (B : Operator) (x : ↥neutral) :=
  ⟪parity k x,B (parity k x)⟫_ℂ - ⟪x,B x⟫_ℂ

theorem offset_zero (t : Triad i j k) {x : ↥neutral} (hx : OnTriangle i j k x)
    {B : Operator} (hb : B ∈ Alternatives i j k) : offset k B x = 0 := by
  obtain ⟨h1,h2⟩ := linked t hx
  have hc : Continuous (fun T : Operator => offset k T x) := by
    unfold offset
    fun_prop
  have hl : (↑(Submodule.span ℂ (Basic i j k)) : Set Operator) ⊆
      {T | offset k T x = 0} := by
    intro T ht
    change T ∈ Submodule.span ℂ (Basic i j k) at ht
    change offset k T x = 0
    induction ht using Submodule.span_induction with
    | mem A h =>
      apply sub_eq_zero.mpr
      rcases h with h|h|h
      · rw [h1,h x]
      · rw [h2,h x]
      · exact h x
    | zero => simp [offset]
    | add u v _ _ hu hv =>
      rw [offset,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,inner_add_right,
        inner_add_right,sub_eq_zero.mp hu,sub_eq_zero.mp hv,sub_self]
    | smul a u _ hu =>
      rw [offset,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,inner_smul_right,
        inner_smul_right,sub_eq_zero.mp hu,sub_self]
  exact closure_minimal hl (isClosed_eq hc continuous_const) hb

#print axioms of_commutes
#print axioms inclusion
#print axioms offset_zero

end ADM.Quantum.TorusAtlas.Clip.WaveParity
