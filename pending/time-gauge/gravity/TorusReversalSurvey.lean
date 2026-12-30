import TorusReversal
import TorusGravitonSurveyBlind
import TorusReference

/-! # A reversal-invariant finite survey -/
noncomputable section
namespace ADM.Quantum.Reversal
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Osgood Osgood.Pair Osgood.Pair.Survey
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Sample (Hilbert)
open Edge (Parameters angle)
open Real (exp)
variable {s c a x t k h D C ε η : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {n m : ℕ} {i : Site} {y : Hilbert}

open Edge (elapsed duration travel travel_unit)
open Sample (ev)
variable {v : Atlas s (-c)} {B : Set Hilbert} {δ p : ℝ} {F : End}

theorem reversal : Reference.Reversal J := ⟨J_J,J_smul⟩

def fair : End →ₗ[ℝ] End := (1/2:ℝ) • (LinearMap.id + mirror)

theorem fair_value (F : End) : fair F = (1/2:ℝ) • (F + mirror F) := rfl

theorem fair_even (F : End) : mirror (fair F) = fair F := by
  rw [fair_value,map_smul,mirror_add,mirror_mirror,add_comm]

theorem fair_unit : fair 1 = 1 := by
  rw [fair_value,mirror_one,← two_smul ℝ,smul_smul]
  norm_num

theorem fair_born (y : Hilbert) (F : End) :
    ev y (fair F) = (ev y F + ev (J y) F)/2 := by
  rw [fair_value,map_smul,map_add,ev_mirror,smul_eq_mul]
  ring

private theorem join_sa {R : Type} [Ring R] [StarRing R] {A B : R}
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) : star (A + B) = A + B := by
  rw [star_add,show star A = A from ha,show star B = B from hb]

theorem fair_sa (hF : IsSelfAdjoint F) : IsSelfAdjoint (fair F) := by
  rw [fair_value]
  have ha : IsSelfAdjoint (((1/2:ℝ):ℂ) • (F + mirror F)) := by
    unfold IsSelfAdjoint
    rw [star_smul,Complex.star_def,Complex.conj_ofReal,
      join_sa (R:=End) hF (mirror_sa hF)]
  simpa only [Complex.coe_smul] using ha

theorem fair_povm {M : Fin m → End} (hM : Sample.IsPOVM M) :
    Sample.IsPOVM (fun k => fair (M k)) := by
  refine ⟨fun k => fair_sa (hM.selfadjoint k),?_,?_⟩
  · intro k y
    rw [fair_born]
    exact div_nonneg (add_nonneg (hM.positive k y) (hM.positive k (J y))) (by norm_num)
  · rw [← map_sum,hM.total,fair_unit]

variable (U : Universal)

theorem finite_povm (n : ℕ) :
    Sample.IsPOVM (fun k => fair (ArrayMeter.measurement (meter n (U.index n))
      (resolution n) ((Fintype.equivFin (Survey.Result n)).symm k))) :=
  fair_povm (meter_povm _ _ _)

theorem fair_event (n : ℕ) (S : Finset (Survey.Result n)) :
    fair (U.event n S) =
      ∑ o ∈ S, fair (ArrayMeter.measurement (meter n (U.index n)) (resolution n) o) :=
  map_sum fair _ _

theorem event_effect (n : ℕ) (S : Finset (Survey.Result n)) :
    Reference.Effect (U.event n S) :=
  ⟨ArrayMeter.event_sa (meter_sa n (U.index n)) (meter_commute _ _) (resolution n) S,
    U.event_range n S⟩

theorem event_le {S T : Finset (Survey.Result n)} (y : Hilbert) (h : S ⊆ T) :
    ev y (U.event n S) ≤ ev y (U.event n T) :=
  ArrayMeter.event_mono (meter_sa n (U.index n)) (meter_norm _ _) (meter_commute _ _) y h

theorem event_split (y : Hilbert) (P : Survey.Result n → Prop) [DecidablePred P] :
    ev y (U.event n (Finset.univ.filter P)) +
      ev y (U.event n (Finset.univ.filter (fun o => ¬P o))) = ‖y‖^2 := by
  unfold Universal.event Apparatus.event
  rw [ArrayMeter.event_born,ArrayMeter.event_born,
    Finset.sum_filter_add_sum_filter_not,ArrayMeter.prob_sum]

#print axioms reversal
#print axioms fair_value
#print axioms fair_even
#print axioms fair_unit
#print axioms fair_born
#print axioms fair_sa
#print axioms fair_povm
#print axioms finite_povm
#print axioms fair_event
#print axioms event_effect
#print axioms event_le
#print axioms event_split

end ADM.Quantum.Reversal
