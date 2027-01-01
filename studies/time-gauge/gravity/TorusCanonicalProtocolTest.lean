import TorusCanonicalProtocolBase

/-! # A fixed physical yes or no test for each signal observable -/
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

open Pair.Sample (ev IsPOVM)
open Trials (Record empirical risk weight)
open scoped BigOperators Classical
variable {A : Finset Site} {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable {N count : ℝ → ℕ} {n : ℕ} {radius : ℝ}

open Fock.Pulse (U U_norm U_zero localUnitary)
open Apparatus (mean)
variable (L : ArrayClock p b s c a) {x : Fock.Space} {B : Device}

variable {P L} (R : Protocol P L K)

open Pair.Sample (yes no yes_no yes_sa no_sa yes_pos no_pos ev_real)

def testBit (P : Apparatus ρ w D) (h : ℝ) (B : Device) (i : Fin 2) :=
  if i = 0 then yes (P.fixed h B).val else no (P.fixed h B).val

def prediction (s c : ℝ) (x : Fock.Space) (B : Device) (t : ℝ) :=
  (1/2:ℝ) * (1 + responseAt s c x B t)

theorem prediction_continuous (s c : ℝ) (x : Fock.Space) (B : Device) :
    Continuous (prediction s c x B) :=
  continuous_const.mul (continuous_const.add (responseAt_continuous s c x B))

theorem prediction_unit (hx : ‖x‖ = 1) (hb : ‖B‖ ≤ 1) (s c t : ℝ) :
    prediction s c x B t ∈ Icc (0:ℝ) 1 := by
  have ht := abs_le.mp (responseAt_le hx hb s c t)
  unfold prediction
  constructor <;> linarith

variable (P) in
theorem test_povm (h : ℝ) (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1) : IsPOVM (testBit P h B) := by
  have hi := P.fixed_self h hs
  have hu := (P.fixed_norm h B).trans hb
  constructor
  · intro i
    unfold testBit
    split
    · exact yes_sa hi
    · exact no_sa hi
  · intro i
    unfold testBit
    split
    · exact yes_pos hu
    · exact no_pos hu
  · rw [Fin.sum_univ_two,testBit,if_pos rfl,testBit,if_neg (by decide),yes_no]

theorem yes_bound {A : End} (hA : ‖A‖ ≤ 1) : ‖yes A‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,yes,ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply]
  have ha : ‖A x‖ ≤ ‖x‖ := (A.le_of_opNorm_le hA x).trans_eq (one_mul _)
  linarith [norm_add_le x (A x)]

theorem test_supported (P : Apparatus ρ w D) (h : ℝ) (B : Device) (i : Fin 2) :
    Supported (D.sites (P.level h) ∪ Pair.band (P.band h)) (testBit P h B i) := by
  have hb := P.fixed_support h B
  unfold testBit
  split
  · exact ((unit_supported _).add hb).scale _
  · rw [no,sub_eq_add_neg]
    have hs := hb.scale (-1)
    have hn : (-1:ℂ) • (P.fixed h B).val = -(P.fixed h B).val := by
      refine ContinuousLinearMap.ext fun x => ?_
      rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,neg_smul,one_smul]
    rw [hn] at hs
    exact ((unit_supported _).add hs).scale _

theorem test_probability {y : ↥neutral} (P : Apparatus ρ w D) (h : ℝ)
    (B : Device) (hy : ‖y‖ = 1) :
    ev y (testBit P h B 0) = (1/2:ℝ) * (1 + ev y (P.fixed h B).val) := by
  rw [testBit,if_pos rfl,yes,ev_real,map_add,Pair.Sample.ev_one,hy,one_pow]

#print axioms prediction_continuous
#print axioms prediction_unit
#print axioms test_povm
#print axioms yes_bound
#print axioms test_supported
#print axioms test_probability

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
