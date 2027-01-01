import TorusCanonicalShearGateSend

/-! # Translating the graph itself in conformal time -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
namespace Regraph
open TorusSpace ADM.Slice.GraphFlux ADM.Slice.Tidal
open Quantum.LatticeTT (freq)
open Surface (Source Trial)


def later (T : R) (d : ℝ) := T + d • (1:R)

theorem normal_later (T : R) (d : ℝ) : ADM.Slice.GraphFlux.normal (later T d) = ADM.Slice.GraphFlux.normal T := by
  funext i
  simp [ADM.Slice.GraphFlux.normal,later,Derivation.map_smul]

theorem space {T : R} (ht : Spacelike T) (d : ℝ) : Spacelike (later T d) := by
  simpa only [Spacelike,normal_later] using ht

theorem gate_later (T : R) (d : ℝ) : ADM.Slice.GraphFlux.gate (later T d) = ADM.Slice.GraphFlux.gate T := by
  rw [ADM.Slice.GraphFlux.gate,normal_later,ADM.Slice.GraphFlux.gate]

theorem inverse_later {T : R} (ht : Spacelike T) (d : ℝ) (F : Data) :
    inverseAt (later T d) F = inverseAt T F := by
  rw [inverseAt_eq (space ht d),inverseAt_eq ht]
  apply gate_injective ht
  rw [gate_solve ht,← gate_later T d,gate_solve (space ht d)]

theorem arg_later (T : R) (m : Label) (d : ℝ) (x : Point) :
    arg (later T d) (freq m.val.1) m.val.1 0 x =
      arg T (freq m.val.1) m.val.1 0 x + freq m.val.1 * d := by
  simp only [arg,later,map_add,map_smul,smul_eq_mul,map_one]
  ring

theorem wave_cos (T : R) (m : Label) (d : ℝ) :
    ADM.Slice.GraphFlux.wave (later T d) (m,false) =
      (Real.cos (freq m.val.1*d)) • ADM.Slice.GraphFlux.wave T (m,false) -
        (Real.sin (freq m.val.1*d)) • ADM.Slice.GraphFlux.wave T (m,true) := by
  have h : C (later T d) (freq m.val.1) m.val.1 0 =
      Real.cos (freq m.val.1*d) • C T (freq m.val.1) m.val.1 0 -
        Real.sin (freq m.val.1*d) • C T (freq m.val.1) m.val.1 (-(π/2)) := by
    apply eval_ext
    intro x
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,C_eval,C_eval,C_eval,arg_later]
    have he : arg T (freq m.val.1) m.val.1 (-(π/2)) x =
        arg T (freq m.val.1) m.val.1 0 x - π/2 := by unfold arg; ring
    rw [he,Real.cos_sub_pi_div_two,Real.cos_add]
    ring
  simp only [ADM.Slice.GraphFlux.wave,datum,ADM.Slice.GraphFlux.offset,h]
  apply Prod.ext <;> funext i j <;>
    simp [times,ADM.Slice.GraphFlux.field,smul_sub,smul_smul,mul_comm]

theorem wave_sin (T : R) (m : Label) (d : ℝ) :
    ADM.Slice.GraphFlux.wave (later T d) (m,true) =
      (Real.sin (freq m.val.1*d)) • ADM.Slice.GraphFlux.wave T (m,false) +
        (Real.cos (freq m.val.1*d)) • ADM.Slice.GraphFlux.wave T (m,true) := by
  have h : C (later T d) (freq m.val.1) m.val.1 (-(π/2)) =
      Real.sin (freq m.val.1*d) • C T (freq m.val.1) m.val.1 0 +
        Real.cos (freq m.val.1*d) • C T (freq m.val.1) m.val.1 (-(π/2)) := by
    apply eval_ext
    intro x
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,C_eval,C_eval,C_eval]
    have he (U : R) : arg U (freq m.val.1) m.val.1 (-(π/2)) x =
        arg U (freq m.val.1) m.val.1 0 x - π/2 := by unfold arg; ring
    rw [he,he,Real.cos_sub_pi_div_two,Real.cos_sub_pi_div_two,arg_later,Real.sin_add]
    ring
  simp only [ADM.Slice.GraphFlux.wave,datum,ADM.Slice.GraphFlux.offset,h]
  apply Prod.ext <;> funext i j <;>
    simp [times,ADM.Slice.GraphFlux.field,smul_add,smul_smul,mul_comm]

#print axioms wave_cos
#print axioms wave_sin
#print axioms inverse_later
end Regraph
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
