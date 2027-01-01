import TorusCanonicalFour
import TorusCanonicalEffects

/-! # A fixed eight-outcome measurement without compatibility assumptions -/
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

def side (P : End) (j : Fin 2) := if j = 0 then yes P else no P

def coin (D : Fin 4 → End) (z : Fin 4 × Fin 2) : End :=
  ((1/4:ℝ):ℂ) • side (D z.1) z.2

def label : Fin 4 × Fin 2 ≃ Fin 8 := finProdFinEquiv

/-- Choose a position uniformly, perform its binary measurement,
and record both. No joint measurability hypothesis on different sites. -/
def eight (D : Fin 4 → End) (j : Fin 8) := coin D (label.symm j)

theorem eight_povm {D : Fin 4 → End} (hs : ∀ i, IsSelfAdjoint (D i))
    (hb : ∀ i, ‖D i‖ ≤ 1) : IsPOVM (eight D) := by
  constructor
  · intro i
    unfold eight coin side
    split
    · unfold IsSelfAdjoint
      rw [star_smul,(yes_sa (hs _)).star_eq,Complex.star_def,Complex.conj_ofReal]
    unfold IsSelfAdjoint
    rw [star_smul,(no_sa (hs _)).star_eq,Complex.star_def,Complex.conj_ofReal]
  · intro i x
    unfold eight coin
    rw [ev_real]
    refine mul_nonneg (by norm_num) ?_
    unfold side
    split
    · exact yes_pos (hb _) x
    exact no_pos (hb _) x
  refine (Equiv.sum_comp label.symm (coin D)).trans ?_
  have h (i : Fin 4) :
      ∑ j : Fin 2, coin D (i,j) = ((1/4:ℝ):ℂ) • (1 : End) := by
    rw [Fin.sum_univ_two]
    change ((1/4:ℝ):ℂ) • yes (D i) + ((1/4:ℝ):ℂ) • no (D i) = _
    rw [← smul_add ((1/4:ℝ):ℂ) (yes (D i)) (no (D i)),yes_no]
  rw [Fintype.sum_prod_type]
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ,
    smul_smul]
  norm_num

theorem frequency_difference (D : Fin 4 → End) (i : Fin 4) (x : ↥neutral) :
    ev x (eight D (label (i,0))) - ev x (eight D (label (i,1))) = ev x (D i) / 4 := by
  simp only [eight,label.symm_apply_apply]
  change ev x (((1/4:ℝ):ℂ) • yes (D i)) - ev x (((1/4:ℝ):ℂ) • no (D i)) = _
  rw [yes,no,ev_real,ev_real,ev_real,ev_real,map_add,map_sub]
  ring

#print axioms eight_povm
#print axioms frequency_difference

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
