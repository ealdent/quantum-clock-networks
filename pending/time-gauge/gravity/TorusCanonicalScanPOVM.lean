import TorusCanonicalEight

/-! # Eight fixed positive effects of finite wave support -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

open ADM.Slice (X)
open ADM.Slice.WaveSharp (phase phase_norm phase_add angle)
open Smear (Profile)
open Scalar (omega)
open HJ.Flow (hubble)
open Measurement (epoch epoch_gap)
open scoped Real
namespace Spectrum
variable {δ r t d : ℝ} {b : Slot} {p : Profile δ} {m : Fock.Mode}

open Pair.Sample (yes no yes_no yes_sa no_sa yes_pos no_pos ev ev_real IsPOVM)
open scoped BigOperators
variable {A : Finset Site}

variable {ρ w J} {D : Layout J} (P : Apparatus ρ w D) (S : Scan p b)

/-- A strictly positive scale uniform over the four positions. -/
def rangeBound (p : Profile δ) (b : Slot) := Fock.Bounded.meterBound 2 p b + 1

theorem range_pos (p : Profile δ) (b : Slot) : 0 < rangeBound p b := by
  unfold rangeBound Fock.Bounded.meterBound
  positivity

def Scan.operator (h : ℝ) (i : Fin 4) : End :=
  ((rangeBound p b : ℂ)⁻¹) • (P.fixed h (Fock.Bounded.meter 2 p b 0 (S.site i))).val

theorem Scan.operator_le (h : ℝ) (i : Fin 4) : ‖S.operator P h i‖ ≤ 1 := by
  unfold Scan.operator
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [ContinuousLinearMap.smul_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (range_pos _ _),one_mul,inv_mul_le_iff₀ (range_pos _ _)]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  exact (P.fixed_norm h _).trans ((Fock.Bounded.meter_uniform ..).trans
    (le_add_of_nonneg_right zero_le_one))

theorem Scan.operator_sa (h : ℝ) (i : Fin 4) : IsSelfAdjoint (S.operator P h i) := by
  unfold IsSelfAdjoint Scan.operator
  rw [star_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,P.fixed_star,
    (Fock.Bounded.meter_sa ..).star_eq]

def Scan.effects (h : ℝ) : Fin 8 → End := eight (S.operator P h)

theorem Scan.povm (h : ℝ) : IsPOVM (S.effects P h) :=
  eight_povm (S.operator_sa P h) (S.operator_le P h)

theorem eight_support {G : Fin 4 → End} (hp : ∀ i, Supported A (G i)) (j : Fin 8) :
    Supported A (eight G j) := by
  unfold eight coin side
  apply Supported.scale
  split
  · exact ((unit_supported A).add (hp _)).scale _
  unfold no
  apply Supported.scale
  rw [sub_eq_add_neg,← neg_one_smul ℂ]
  exact (unit_supported A).add ((hp _).scale _)

theorem Scan.support (h : ℝ) (j : Fin 8) :
    Supported (D.sites (P.level h) ∪ Pair.band (P.band h)) (S.effects P h j) :=
  eight_support (G := S.operator P h) (fun _ => (P.fixed_support h _).scale _) j

#print axioms range_pos
#print axioms Scan.operator_le
#print axioms Scan.operator_sa
#print axioms Scan.povm
#print axioms eight_support
#print axioms Scan.support

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
