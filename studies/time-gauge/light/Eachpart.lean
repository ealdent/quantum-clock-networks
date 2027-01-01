import Inquanta
import Onlywaves

/- **The parts of a state with fixed numbers of quanta in the other waves.** An atom, or any other matter, acts on one wave `k` of a field. The other waves go on freely. A state of the whole is the sum of its parts: in each part every wave except `k` has a fixed number of quanta (`part`). The parts are at right angles (`part_apart`), their squared lengths add up (`parts_all`), and for every quantity that does not change the numbers of quanta of the other waves the state shows the sum of what the parts show (`parts_show`). The law of the whole leaves each part alone (`part_goes`). So each part of a state that never changes is a state that never changes, with the same energy (`part_rests`). -/
namespace Eachpart
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap MeasureTheory
open OneTime (turn)
open Inlight (Evolves)
open Stored (Store same at_smul)
open Waveclocks (Field energy law)
open Truecounts (weigh weigh_at at_zero)
open Truelight (glow weigh_law weigh_star)
open Inquanta (glow_at sq_sum)

section anyspace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **What the free law and the additional energy leave alone, the full law leaves alone.** The operator `C` can be exchanged with the free law `U₀` and with the additional energy `H`. Then it can be exchanged with the full law `U`. -/
theorem keeps {U₀ U : ℝ → V ≃ₗᵢ[ℂ] V} {H : V →L[ℂ] V} (hU : Evolves U₀ U fun _ => H) {C : V →L[ℂ] V} (free : ∀ t x, C (U₀ t x) = U₀ t (C x)) (add : ∀ x, C (H x) = H (C x)) (t : ℝ) (x : V) : U t (C x) = C (U t x) := by
  have back : ∀ s z, C ((U₀ s).symm z) = (U₀ s).symm (C z) := fun s z => by
    apply (U₀ s).injective
    rw [← free, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  have moves : ∀ s, HasDerivAt (fun s => C ((U₀ s).symm (U s x))) (-Complex.I • (U₀ s).symm (H (U₀ s (C ((U₀ s).symm (U s x)))))) s := fun s => by
    have d := ((C.restrictScalars ℝ).hasFDerivAt (x := (U₀ s).symm (U s x))).comp_hasDerivAt s (hU.moves x s)
    have e : -Complex.I • (U₀ s).symm (H (U₀ s (C ((U₀ s).symm (U s x))))) = C (-Complex.I • (U₀ s).symm (H (U s x))) := by
      rw [← free, LinearIsometryEquiv.apply_symm_apply, ← add, ← back, map_smul]
    rw [e]
    exact d
  have start : (fun s => C ((U₀ s).symm (U s x))) 0 = C x := by
    show C ((U₀ 0).symm (U 0 x)) = C x
    rw [hU.start, LinearIsometryEquiv.symm_apply_apply]
  have p := Onlywaves.path hU start moves t
  rw [p]
  show U₀ t (C ((U₀ t).symm (U t x))) = C (U t x)
  rw [← free, LinearIsometryEquiv.apply_symm_apply]

omit [CompleteSpace V] in
/-- A state that is not zero has the length one after division by its length. -/
theorem unit_of {x : V} (ne : x ≠ 0) : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
  rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]

end anyspace

section sums
variable {κ : Type*}

/-- The patterns in which the waves other than `k` have the quanta of `r`. -/
def others (k : κ) (r : κ →₀ ℕ) : Set (κ →₀ ℕ) := (fun n : κ →₀ ℕ => n.erase k) ⁻¹' {r}

theorem others_in {k : κ} {r n : κ →₀ ℕ} (h : n.erase k = r) : n ∈ others k r := h

theorem others_out {k : κ} {r n : κ →₀ ℕ} (h : n.erase k ≠ r) : n ∉ others k r := h

/-- **A sum over all patterns can be taken part by part.** First the terms are added in which the waves other than `k` have the quanta of `r`, and then the results are added over all `r`. -/
theorem fibers {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {F : (κ →₀ ℕ) → E} (hF : Summable F) (k : κ) : ∑' r : κ →₀ ℕ, ∑' n, (others k r).indicator F n = ∑' n, F n := by
  rw [← (hF.hasSum.tsum_fiberwise fun n : κ →₀ ℕ => n.erase k).tsum_eq]
  exact tsum_congr fun r => (tsum_subtype (others k r) F).symm

end sums

section field
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The number one at the patterns in which the waves other than `k` have the quanta of `r`, and zero at all other patterns. -/
noncomputable def sel (k : κ) (r n : κ →₀ ℕ) : ℂ := (others k r).indicator (fun _ => 1) n

omit [Countable κ] in
theorem sel_in {k : κ} {r n : κ →₀ ℕ} (h : n.erase k = r) : sel k r n = 1 := Set.indicator_of_mem (others_in h) _

omit [Countable κ] in
theorem sel_out {k : κ} {r n : κ →₀ ℕ} (h : n.erase k ≠ r) : sel k r n = 0 := Set.indicator_of_notMem (others_out h) _

omit [Countable κ] in
theorem sel_small (k : κ) (r n : κ →₀ ℕ) : ‖sel k r n‖ ≤ 1 := by
  by_cases h : n.erase k = r
  · rw [sel_in h, norm_one]
  · rw [sel_out h, norm_zero]
    exact zero_le_one

omit [Countable κ] in
/-- The number depends only on the quanta of the other waves. -/
theorem sel_of (k : κ) (r : κ →₀ ℕ) {n n' : κ →₀ ℕ} (h : n.erase k = n'.erase k) : sel k r n = sel k r n' := by
  by_cases e : n'.erase k = r
  · rw [sel_in e, sel_in (h.trans e)]
  · rw [sel_out e, sel_out (h ▸ e)]

omit [Countable κ] in
theorem sel_next (k : κ) (r n : κ →₀ ℕ) : sel k r (n + Finsupp.single k 1) = sel k r n :=
  sel_of k r (by rw [Finsupp.erase_add, Finsupp.erase_single, add_zero])

omit [Countable κ] in
theorem sel_last (k : κ) (r n : κ →₀ ℕ) : sel k r (n - Finsupp.single k 1) = sel k r n := by
  classical
  refine sel_of k r (Finsupp.ext fun i => ?_)
  by_cases h : i = k
  · rw [h, Finsupp.erase_same, Finsupp.erase_same]
  · rw [Finsupp.erase_ne h, Finsupp.erase_ne h, Finsupp.tsub_apply, Finsupp.single_eq_of_ne h, Nat.sub_zero]

/-- **The part of a state in which the other waves have the quanta of `r`.** At the patterns in which all waves except `k` have the quanta of `r`, the state stays as it is. At all other patterns it becomes zero. The wave `k` must have no quanta in `r`, otherwise the part is zero (`part_pattern`). -/
noncomputable def part (k : κ) (r : κ →₀ ℕ) : Field κ W →L[ℂ] Field κ W := weigh (sel k r) (sel_small k r)

omit [CompleteSpace W] in
theorem part_at (k : κ) (r : κ →₀ ℕ) (v : Field κ W) (n : κ →₀ ℕ) : part k r v n = sel k r n • v n := weigh_at v n

omit [CompleteSpace W] in
theorem part_in {k : κ} {r n : κ →₀ ℕ} (h : n.erase k = r) (v : Field κ W) : part k r v n = v n := by
  rw [part, weigh_at, sel_in h, one_smul]

omit [CompleteSpace W] in
theorem part_out {k : κ} {r n : κ →₀ ℕ} (h : n.erase k ≠ r) (v : Field κ W) : part k r v n = 0 := by
  rw [part, weigh_at, sel_out h, zero_smul]

omit [CompleteSpace W] in
/-- In a part all waves except `k` have the quanta of `r`. -/
theorem part_fixed {k : κ} {r : κ →₀ ℕ} {v : Field κ W} {c : ℂ} (n : κ →₀ ℕ) (h : (c • part k r v) n ≠ 0) (i : κ) (ik : i ≠ k) : n i = r i := by
  by_cases e : n.erase k = r
  · rw [← e, Finsupp.erase_ne ik]
  · rw [at_smul, part_out e, smul_zero] at h
    exact absurd rfl h

omit [CompleteSpace W] in
/-- A part that is not zero belongs to a pattern without quanta in the wave `k`. -/
theorem part_pattern {k : κ} {r : κ →₀ ℕ} {v : Field κ W} (ne : part k r v ≠ 0) : r.erase k = r := by
  by_contra h
  refine ne (same fun n => ?_)
  rw [at_zero]
  refine part_out (fun e => h ?_) v
  rw [← e]
  exact Finsupp.ext fun i => by
    by_cases ik : i = k
    · rw [ik, Finsupp.erase_same, Finsupp.erase_same]
    · rw [Finsupp.erase_ne ik]

omit [CompleteSpace W] in
/-- **Parts with different quanta in the other waves are at right angles.** -/
theorem part_apart (k : κ) {r r' : κ →₀ ℕ} (h : r ≠ r') (x y : Field κ W) : ⟪part k r x, part k r' y⟫_ℂ = 0 := by
  rw [Inquanta.inner_sum]
  refine (tsum_congr fun n => ?_).trans tsum_zero
  by_cases e : n.erase k = r
  · rw [part_out (fun e' => h (e.symm.trans e')), inner_zero_right]
  · rw [part_out e, inner_zero_left]

omit [CompleteSpace W] in
/-- **The squared lengths of the parts add up to the squared length of the state.** -/
theorem parts_all (k : κ) (v : Field κ W) : ‖v‖ ^ 2 = ∑' r : κ →₀ ℕ, ‖part k r v‖ ^ 2 := by
  rw [(sq_sum v).2, ← fibers (sq_sum v).1 k]
  refine tsum_congr fun r => ?_
  rw [(sq_sum (part k r v)).2]
  refine tsum_congr fun n => ?_
  by_cases e : n.erase k = r
  · rw [part_in e, Set.indicator_of_mem (others_in e)]
  · rw [part_out e, Set.indicator_of_notMem (others_out e), norm_zero, zero_pow two_ne_zero]

omit [Countable κ] [CompleteSpace W] in
/-- The terms of the inner product of two states of a field can be added. -/
theorem inner_summable (x y : Field κ W) : Summable fun n => ⟪x n, y n⟫_ℂ := by
  have i : Integrable (fun n => ⟪x n, y n⟫_ℂ) (Measure.count : Measure (κ →₀ ℕ)) := L2.integrable_inner x y
  exact (integrable_count_iff.mp i).of_norm

omit [CompleteSpace W] in
/-- **The state shows the sum of what its parts show.** This holds for every quantity `X` that can be exchanged with all parts, that is, which does not change the numbers of quanta of the waves other than `k`. So for such quantities the state is a mixture of its parts. -/
theorem parts_show (k : κ) (v : Field κ W) (X : Field κ W →L[ℂ] Field κ W) (com : ∀ r, X * part k r = part k r * X) : ⟪v, X v⟫_ℂ = ∑' r : κ →₀ ℕ, ⟪part k r v, X (part k r v)⟫_ℂ := by
  have s := inner_summable v (X v)
  rw [Inquanta.inner_sum, ← fibers s k]
  refine tsum_congr fun r => ?_
  have c : X (part k r v) = part k r (X v) := congrArg (fun A : Field κ W →L[ℂ] Field κ W => A v) (com r)
  rw [c, Inquanta.inner_sum]
  refine tsum_congr fun n => ?_
  by_cases e : n.erase k = r
  · rw [part_in e, part_in e, Set.indicator_of_mem (others_in e)]
  · rw [part_out e, Set.indicator_of_notMem (others_out e), inner_zero_left]

variable {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {g : W →L[ℂ] W} {N : κ → ℕ} {k : κ} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {Φ : Field κ W} {E : ℝ}

omit [CompleteSpace W] in
/-- The free law leaves the parts alone. -/
theorem part_law (r : κ →₀ ℕ) (t : ℝ) (v : Field κ W) : part k r (law f R t v) = law f R t (part k r v) := weigh_law t v

/-- The interaction of the matter with the wave `k` leaves the parts alone, because it only changes the number of quanta of the wave `k`. -/
theorem part_glow (r : κ →₀ ℕ) (v : Field κ W) : part k r (glow (fun _ => g) N {k} v) = glow (fun _ => g) N {k} (part k r v) := by
  refine same fun n => ?_
  rw [part_at, glow_at, glow_at, part_at, part_at, sel_next, sel_last, map_smul, map_smul, smul_add]
  congr 1
  · exact smul_comm _ _ _
  · exact smul_comm _ _ _

/-- **The law of the whole leaves the parts alone.** -/
theorem part_goes (hU : Evolves (law f R) U fun _ => glow (fun _ => g) N {k}) (r : κ →₀ ℕ) (t : ℝ) (v : Field κ W) : U t (part k r v) = part k r (U t v) :=
  keeps hU (fun t x => part_law r t x) (part_glow r) t v

/-- **Each part of a state that never changes is a state that never changes, with the same energy.** This also holds for the part divided by a number. -/
theorem part_rests (hU : Evolves (law f R) U fun _ => glow (fun _ => g) N {k}) (rest : ∀ t, U t Φ = turn (-E * t) • Φ) (r : κ →₀ ℕ) (c : ℂ) (t : ℝ) : U t (c • part k r Φ) = turn (-E * t) • c • part k r Φ := by
  rw [map_smul, part_goes hU, rest, map_smul, smul_comm]

end field

#print axioms keeps
#print axioms unit_of
#print axioms others_in
#print axioms others_out
#print axioms fibers
#print axioms sel_in
#print axioms sel_out
#print axioms sel_small
#print axioms sel_of
#print axioms sel_next
#print axioms sel_last
#print axioms part_at
#print axioms part_in
#print axioms part_out
#print axioms part_fixed
#print axioms part_pattern
#print axioms part_apart
#print axioms parts_all
#print axioms inner_summable
#print axioms parts_show
#print axioms part_law
#print axioms part_glow
#print axioms part_goes
#print axioms part_rests
end Eachpart
