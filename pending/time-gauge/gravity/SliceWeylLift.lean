import SliceWeylLiftWord
import SliceWeylLiftEnergy

/-! # Recovery of the unencoded radiation commutator on every fixed core vector -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Lift
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick.Infinite (neutral)

variable {Y : Type} [TopologicalSpace Y]

def Reading.packet (p : Reading Y) (y : Y) := shift (p.time y) 0 p.a

theorem Reading.square (p : Reading Y) (y : Y) :
    Summable (fun k => ‖p.packet y k‖^2) := shift_sum _ _ p.ha

theorem Reading.nozero (p : Reading Y) (y : Y) (i : Fin 2) : p.packet y (0,i) = 0 := by
  rw [packet,shift,p.h0,mul_zero]

def Reading.standard (p : Reading Y) (y : Y) : Module.End ℂ Core :=
  radiation (p.packet y) (p.square y) (p.nozero y)

theorem Reading.act_total (p : Reading Y) (y : Y) (x : Core) :
    p.act total y x = p.standard y x := by
  let t := p.time y
  have hi : translate t 0 (coreMove total t x) = x := by
    apply embed.injective
    change flow (-t) (spatial 0 (embed (coreMove total t x))) = embed x
    rw [spatial_zero,coreMove_val,move_total,← ContinuousLinearMap.mul_apply,
      ← flow_law.add,neg_add_cancel,flow_law.zero,ContinuousLinearMap.one_apply]
  have he := radiation_shift t 0 p.ha p.h0 (coreMove total t x)
  rw [spatial_zero,hi] at he
  exact embed.injective he

theorem standard_word (ps : List (Reading Y)) (y : Y) (x : Core) :
    word ps total y x = ps.foldr (fun p v => p.standard y v) x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change p.act total y (word ps total y x) = _
    rw [p.act_total,ih]; rfl

namespace Reserve
variable {E : ℕ → Occ → Occ} (h : Reserve E)

/-- Both orders use the same neutralization, dispersion and physical input.
A position or packet cutoff independent of the input is unnecessary. -/
theorem commutator_limit (p q : Reading Y) (x : Core) {K : Set Y} (hK : IsCompact K)
    (d : Y → ℂ) (hd : ∀ y ∈ K, p.standard y (q.standard y x) -
        q.standard y (p.standard y x) = d y • x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ y ∈ K,
      ‖(h.query R p y (h.query R q y (h.identify R x))).val -
       (h.query R q y (h.query R p y (h.identify R x))).val -
       d y • (h.identify R x).val‖ < ε := by
  filter_upwards [h.sequence_uniform [p,q] x hK (half_pos he),
    h.sequence_uniform [q,p] x hK (half_pos he)] with R hp hq y hy
  let a := (h.query R p y (h.query R q y (h.identify R x))).val
  let b := (h.query R q y (h.query R p y (h.identify R x))).val
  let c := h.physical R (embed (p.standard y (q.standard y x)))
  let e := h.physical R (embed (q.standard y (p.standard y x)))
  have ha : ‖a - c‖ < ε/2 := by
    have h' := hp y hy
    rw [standard_word] at h'
    exact h'
  have hb : ‖b - e‖ < ε/2 := by
    have h' := hq y hy
    rw [standard_word] at h'
    exact h'
  have hce : c - e = d y • (h.identify R x).val := by
    unfold c e
    rw [← map_sub,← map_sub,hd y hy,map_smul,map_smul,h.identify_apply]
  change ‖a - b - d y • (h.identify R x).val‖ < ε
  rw [← hce,show a - b - (c - e) = a - c - (b - e) by abel]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add ha hb).trans_eq (add_halves ε))

theorem ccr_limit (p q : Reading Y) (x : Core) {K : Set Y} (hK : IsCompact K)
    (d : Y → ℂ) (hd : ∀ y ∈ K, HasSum (fun m =>
      conj (p.packet y m) * q.packet y m - conj (q.packet y m) * p.packet y m) (d y))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ y ∈ K,
      ‖(h.query R p y (h.query R q y (h.identify R x))).val -
       (h.query R q y (h.query R p y (h.identify R x))).val -
       d y • (h.identify R x).val‖ < ε := by
  apply h.commutator_limit p q x hK d _ he
  intro y hy
  exact DFunLike.congr_fun (radiation_comm (p.square y) (q.square y)
    (p.nozero y) (q.nozero y) (hd y hy)) x

theorem commute_limit (p q : Reading Y) (x : Core) {K : Set Y} (hK : IsCompact K)
    (hc : ∀ y ∈ K, Commute (p.standard y) (q.standard y))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ y ∈ K,
      ‖(h.query R p y (h.query R q y (h.identify R x))).val -
       (h.query R q y (h.query R p y (h.identify R x))).val‖ < ε := by
  have hs := h.commutator_limit p q x hK (fun _ => 0) (fun y hy => by
    rw [zero_smul,sub_eq_zero]
    exact DFunLike.congr_fun (hc y hy).eq x) he
  simpa only [zero_smul,sub_zero] using hs

#print axioms Reading.act_total
#print axioms standard_word
#print axioms commutator_limit
#print axioms ccr_limit
#print axioms commute_limit

end Reserve
end ADM.Slice.Tidal.Fock.Lift
