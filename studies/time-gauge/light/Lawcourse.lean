import Onlylaw
import Everyrate

/- **Schrödinger's equation with another law.** `Onlylaw` speaks of what the energy of another law does to the state that never changes. Here this is joined to the course of the light. Suppose the matter follows Schrödinger's equation along the light with another law, up to a rest. Then the energy of this law takes the state to zero up to the same rest and the strength of single quanta (`misses`). The proof compares both sides at the first moment of each course (`law_point`). `course_floor` does the same for the closed universe. -/
namespace Lawcourse
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
open OneTime (turn turn_add)
open Waveclocks (energy Field beside)
open Portrait (area)
open Asklight (acts seen push rest acts_seen seen_norm seen_sum rest_norm rest_le)
open Lightclock (turned turned_zero)
open Populated (sizes)
open Anymatter (floor)
open Strongstate (later)
open Pairsums Lightforce Courses Ownpace Ratespread Weakuniverse Zeroenergy Fieldrules Tamerules Threeways Lawsteps

variable {κ : Type*} [Fintype κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {Φ : (κ →₀ ℕ) → W} {f' : κ → ℝ} {R' : ℝ → W ≃ₗᵢ[ℂ] W} {h' : W →L[ℂ] W}

/-- **Schrödinger's equation at the first moment.** The matter has the energy `h'` by itself and feels the force `F`. -/
theorem law_point (gen : ∀ w t, HasDerivAt (fun t => (R' t).symm w) (Complex.I • (R' t).symm (h' w)) t) (t : Tame Φ) {F : (κ → ℂ) → W →L[ℂ] W} {r' : (κ → ℂ) → W} {E' δ : ℝ} (C : Course (area κ) (turned f') R' F (seen Φ) r' E' δ) (z : κ → ℂ) :
    seen (counted f' E' Φ) z + h' (seen Φ z) + F z (seen Φ z) + r' z = 0 := by
  have cont : ∀ w, Continuous fun t => (R' t).symm w := fun w => continuous_iff_continuousAt.mpr fun t => (gen w t).continuousAt
  have zero : along (turned f') (seen Φ) E' z 0 = seen Φ z := by rw [along, turned_zero, mul_zero]; simp [turn]
  have d := (C.moves z 0).sub (gen (seen Φ z) 0)
  have on := read_on (R := fun t => (R' t).symm) cont (u := fun t => along (turned f') (seen Φ) E' z t - seen Φ z) (by simp only [zero, sub_self]) ((goes_on t f' E' z).sub_const (seen Φ z))
  simp only [map_sub] at on
  have k := on.unique d
  have o : turn 0 = 1 := by simp [turn]
  rw [zero, C.start, mul_zero, o, one_smul, map_smul] at k
  have s : Complex.I • (R' 0).symm (seen (counted f' E' Φ) z + h' (seen Φ z) + F z (seen Φ z) + r' z) = 0 := by
    rw [add_assoc (seen (counted f' E' Φ) z + h' (seen Φ z)), map_add, map_add, smul_add, smul_add, k]
    module
  have s' := (smul_eq_zero.mp s).resolve_left Complex.I_ne_zero
  exact (R' 0).symm.injective (by rw [s', map_zero])

variable [DecidableEq κ]

/-- The energy of another law, minus `E'`, applied to the state. -/
noncomputable def missed (f' : κ → ℝ) (h' : W →L[ℂ] W) (A' : κ → W →L[ℂ] W) (E' : ℝ) (Φ : (κ →₀ ℕ) → W) : (κ →₀ ℕ) → W := fun n => ((energy f' n - E' : ℝ) : ℂ) • Φ n + h' (Φ n) + acts A' Φ n

omit [CompleteSpace W] in
theorem sum_parts (s : Finset κ) (F : κ → States κ W) : (∑ k ∈ s, F k).parts = ∑ k ∈ s, (F k).parts := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, parts_add, ih]

/-- In the words of `Lawsteps`. -/
theorem missed_does (S : Ways W) (A : Law κ) (l a E' : ℝ) (t : Tame Φ) : missed A.g ((a : ℂ) • 1 + S.mix A.m) (fun k => (l : ℂ) • S.mix (A.D k)) E' Φ = (does rules S A l (E' - a) (make Φ t)).parts := by
  have w : (∑ k, (rules : Rules κ W _).on (S.mix (A.D k)) (wave rules (lone k l) (lone k l) (make Φ t))).parts = acts (fun k => (l : ℂ) • S.mix (A.D k)) Φ := by
    rw [sum_parts, acts_parts]
    refine Finset.sum_congr rfl fun k _ => funext fun n => ?_
    have e := wave_lone (G := (rules : Rules κ W _)) k 1 1 l (make Φ t)
    rw [show (fun i => 1 * lone k l i) = lone k l from funext fun i => one_mul _, Complex.ofReal_one, one_smul, one_smul] at e
    have a : adjoint ((l : ℂ) • S.mix (A.D k)) = (l : ℂ) • S.mix (A.D k) := by rw [LinearIsometryEquiv.map_smulₛₗ, mix_star, Complex.conj_ofReal]
    rw [e, a]
    show S.mix (A.D k) ((l : ℂ) • (√(n k + 1 : ℕ) : ℂ) • Φ (n + Finsupp.single k 1) + (l : ℂ) • (√(n k) : ℂ) • Φ (n - Finsupp.single k 1)) = (√(n k) : ℂ) • (l : ℂ) • S.mix (A.D k) (Φ (n - Finsupp.single k 1)) + (√(n k + 1 : ℕ) : ℂ) • (l : ℂ) • S.mix (A.D k) (Φ (n + Finsupp.single k 1))
    simp only [map_add, map_smul]
    module
  funext n
  rw [missed, ← w]
  show _ = (energy A.g n : ℂ) • Φ n + S.mix A.m (Φ n) + (∑ k, (rules : Rules κ W _).on (S.mix (A.D k)) (wave rules (lone k l) (lone k l) (make Φ t))).parts n - ((E' - a : ℝ) : ℂ) • Φ n
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, one_apply]
  push_cast
  module

/-- **If the matter follows another law up to the rest `δ`, the energy of this law takes the state to zero** up to `δ` and the strength `g` of single quanta. -/
theorem misses (gen : ∀ w t, HasDerivAt (fun t => (R' t).symm w) (Complex.I • (R' t).symm (h' w)) t) (one : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (t : Tame Φ) {A' : κ → W →L[ℂ] W} {r' : (κ → ℂ) → W} {E' g δ : ℝ} (g0 : 0 ≤ g) (δ0 : 0 ≤ δ) (hg : ∑ k, ‖A' k‖ ^ 2 ≤ g ^ 2) (C : Course (area κ) (turned f') R' (push A') (seen Φ) r' E' δ) (tm : Tame (missed f' h' A' E' Φ)) :
    len (missed f' h' A' E' Φ) ≤ g + δ := by
  have rn := rest_norm A' one.summable
  have rl : ∫ z, ‖rest A' Φ z‖ ^ 2 ∂(area κ) ≤ g ^ 2 := (rest_le A' one.summable).trans (by rw [one.tsum_eq, mul_one]; exact hg)
  have same : ∀ z, seen (missed f' h' A' E' Φ) z = rest A' Φ z - r' z := fun z => by
    have a := (((seen_sum (counted_tame t f' E').sq z).add ((seen_sum one.summable z).mapL h')).add (acts_seen A' one.summable z)).congr_fun fun n => (?_ : Askall.amp n z • missed f' h' A' E' Φ n = _)
    · rw [(seen_sum tm.sq z).unique a]
      have p := law_point gen t C z
      rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← p]
      abel
    · rw [missed, smul_add, smul_add, map_smul, counted]
  have k := apart_l2 rn.1 C.small g0 δ0 rl C.rest
  have e := (seen_norm tm.sq).2
  simp only [same] at e
  rwa [e] at k

/-- **What holds for the matter in the universe holds for the matter without the size**, for any law. -/
theorem course_floor {A : κ → W →L[ℂ] W} {e E' δ : ℝ} {i : ℕ} {r' : (κ → ℂ) → Field Unit W} (one : HasSum (fun n => ‖Φ n‖ ^ 2) 1) (C : Course (area κ) (turned f') (sizes (later e R')) (push fun k => beside (κ := Unit) (A k)) (seen fun n => floor i (Φ n)) r' E' δ) :
    Course (area κ) (turned f') R' (push A) (seen Φ) (fun z => adjoint (floor i) (r' z)) (E' - (e - 2 * i)) δ := by
  have small : ∀ v, ‖adjoint (floor (Q := W) i) v‖ ≤ ‖v‖ := fun v => by
    have a : ‖floor (Q := W) i‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun w => by rw [Zeroenergy.floor_norm, one_mul]
    have b := le_opNorm (adjoint (floor (Q := W) i)) v
    rw [LinearIsometryEquiv.norm_map] at b
    exact b.trans (mul_le_of_le_one_left (norm_nonneg _) a)
  have mem : MemLp (fun z => adjoint (floor (Q := W) i) (r' z)) 2 (area κ) := (adjoint (floor (Q := W) i)).comp_memLp' C.small
  have sn := Asklight.seen_norm one.summable
  refine ⟨C.keeps, C.start, C.goes, Lightclock.push_sym _, sn.1, sn.2.trans one.tsum_eq, mem, le_trans (integral_mono ((memLp_two_iff_integrable_sq_norm mem.1).mp mem) ((memLp_two_iff_integrable_sq_norm C.small.1).mp C.small) fun z => pow_le_pow_left₀ (norm_nonneg _) (small _) 2) C.rest, fun z t => ?_⟩
  have k := ((adjoint (floor (Q := W) i)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (C.moves z t)
  have al : ∀ t, turn ((e - 2 * i) * t) * turn (-E' * t) = turn (-(E' - (e - 2 * i)) * t) := fun t => by rw [← turn_add]; congr 1; ring
  have left : (fun t => (R' t).symm (along (turned f') (seen Φ) (E' - (e - 2 * i)) z t)) = fun t => adjoint (floor (Q := W) i) ((sizes (later e R') t).symm (along (turned f') (seen fun n => floor i (Φ n)) E' z t)) := funext fun t => by
    rw [back_floor, along, along, seen_floor one.summable, map_smul, map_smul, map_smul, floor_undo, smul_smul, al]
  rw [left]
  refine k.congr_deriv ?_
  show adjoint (floor (Q := W) i) (-Complex.I • _) = _
  have p : push (fun k => beside (κ := Unit) (A k)) (turned f' t z) (floor i (seen Φ (turned f' t z))) = floor i (push A (turned f' t z) (seen Φ (turned f' t z))) := push_floor i _ _
  rw [map_smul, back_floor, map_add, along, along, seen_floor one.summable, map_smul, p, map_smul, map_smul, map_smul, floor_undo, ← smul_add, map_smul, smul_smul (turn ((e - 2 * i) * t)) (turn (-E' * t)), al, ← smul_add, map_smul]

#print axioms law_point
#print axioms sum_parts
#print axioms missed_does
#print axioms misses
#print axioms course_floor
end Lawcourse
