import SliceFluxDetector

/-! # Convert arbitrary smooth physical readouts to and from flux tests locally -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
open Tidal (Slot)
variable {c ħ : ℝ} {τ : R} {x : Point}

def array (h : Spacelike (conformal c τ)) (ħ : ℝ) (G : Data) : Data :=
  plain h (gain c ħ τ • G)

def dial (c : ℝ) (hh : 0 < ħ) (τ : R) (F : Data) : Data :=
  reciprocal (gain c ħ τ) (fun x => (gain_pos c hh τ x).ne') • gate (conformal c τ) F

theorem array_read (h : Spacelike (conformal c τ)) (ħ : ℝ) (G : Data) (i : Index) :
    coefficient (conformal c τ) i (array h ħ G) =
      (2:ℝ)⁻¹ * avg (gain c ħ τ * dot G (wave (conformal c τ) i)) := by
  rw [array,plain_read,dot_scale]

theorem array_dial (h : Spacelike (conformal c τ)) (hh : 0 < ħ) (F : Data) :
    array h ħ (dial c hh τ F) = F := by
  rw [array,dial,smul_smul,mul_reciprocal,one_smul,plain_gate]

theorem zero_weight {F : Data} (hz : ZeroAt F x) (g : R) : ZeroAt (g • F) x := by
  constructor <;> intro j k <;> simp [hz.1,hz.2,smul_eq_mul]

theorem array_zero (h : Spacelike (conformal c τ)) {G : Data}
    (hz : ZeroAt G x) (ħ : ℝ) : ZeroAt (array h ħ G) x :=
  plain_zero h (zero_weight hz _)

theorem dial_zero (c : ℝ) (hh : 0 < ħ) (τ : R) {F : Data}
    (hz : ZeroAt F x) : ZeroAt (dial c hh τ F) x :=
  zero_weight (gate_zero _ hz) _

theorem array_single (h : Spacelike (conformal c τ)) (ħ : ℝ) (u : Slot) (g : R) :
    array h ħ (single g u) = detector h ħ u g := by
  have he (i j : I) (z : R) : z • unitEntry g i j = unitEntry (g*z) i j := by
    funext a b
    simp [unitEntry,smul_eq_mul,mul_ite,mul_comm]
  cases u <;> simp [array,detector,single,he]

#print axioms array_read
#print axioms array_dial
#print axioms zero_weight
#print axioms array_zero
#print axioms dial_zero
#print axioms array_single

end ADM.Slice.GraphFlux
