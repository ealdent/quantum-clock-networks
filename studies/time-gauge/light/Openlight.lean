import Openfield

/- **The law of matter and infinitely many waves that act on each other.** The matter is anything with any law `R`, and its energy need not have a bound. The conditions on the waves are those of `Openfield`. Then there is exactly one law of the whole for which every state obeys Schrödinger's equation at every pattern of the quanta (`exists_moves`, `one_moves`). If a state obeys an equation without time at every pattern, it obeys this equation for the law of the whole (`from_patterns`). -/
namespace Openlight
open scoped InnerProductSpace Topology
open ContinuousLinearMap MeasureTheory Filter Anyrest Openlaw Openpaths Stored Waveclocks Truecounts Atomlight Openfield
open OneTime (turn turn_norm turn_add)

variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The state of the matter that belongs to the pattern `n`. -/
noncomputable def spot (n : κ →₀ ℕ) : Field κ W →L[ℂ] W :=
  LinearMap.mkContinuous { toFun := fun v => v n, map_add' := fun v w => at_add v w n, map_smul' := fun c v => at_smul c v n } 1 fun v => by
    rw [one_mul]
    have := (Cutlight.size_sum v).summable.le_tsum n fun m _ => sq_nonneg _
    rw [(Cutlight.size_sum v).tsum_eq] at this
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

theorem spot_at (n : κ →₀ ℕ) (v : Field κ W) : spot n v = v n := rfl

theorem spot_moves {F : ℝ → Field κ W} {G : Field κ W} {t : ℝ} (h : HasDerivAt F G t) (n : κ →₀ ℕ) : HasDerivAt (fun t => F t n) (G n) t := by
  have k := ((spot (W := W) n).hasFDerivAt (x := F t)).restrictScalars ℝ
  exact k.comp_hasDerivAt t h

variable [CompleteSpace W]

/-- A path that has a derivative at every pattern has a derivative, if the derivatives form a continuous path. -/
theorem by_patterns {F G : ℝ → Field κ W} (Gc : Continuous G) (h : ∀ n t, HasDerivAt (fun t => F t n) (G t n) t) (t : ℝ) : HasDerivAt F (G t) t := by
  have e : ∀ t, F t = F 0 + ∫ s in (0 : ℝ)..t, G s := fun t => same fun n => by
    have c : Continuous fun s => G s n := (spot n).continuous.comp Gc
    have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h n s) (c.intervalIntegrable 0 t)
    have i : (∫ s in (0 : ℝ)..t, G s) n = ∫ s in (0 : ℝ)..t, G s n := ((spot n).intervalIntegral_comp_comm (Gc.intervalIntegrable 0 t)).symm
    rw [at_add, i, k, add_sub_cancel]
  exact ((intervalIntegral.integral_hasDerivAt_right (Gc.intervalIntegrable 0 t) Gc.stronglyMeasurable.stronglyMeasurableAtFilter Gc.continuousAt).const_add (F 0)).congr_of_eventuallyEq (Eventually.of_forall e)

variable {A : κ → W →L[ℂ] W}

omit [Countable κ] [CompleteSpace W] in
theorem into_sum (A : κ → W →L[ℂ] W) (φ : (κ →₀ ℕ) → W) (n : κ →₀ ℕ) : into A φ n = ∑ k ∈ n.support, (√(n k) : ℂ) • A k (φ (n - Finsupp.single k 1)) :=
  tsum_eq_sum fun k hk => by rw [Finsupp.notMem_support_iff.mp hk]; simp

/-- What the waves give if there is only the pattern `n`. -/
theorem gives_only (hA : Summable fun k => ‖A k‖ ^ 2) (L : ℕ) (n : κ →₀ ℕ) (w : W) : gives A hA L (only n w) = if total n ≤ L then ∑ k ∈ n.support, only (n - Finsupp.single k 1) ((√(n k) : ℂ) • adjoint (A k) w) else 0 := by
  classical
  refine same fun m => ?_
  have e : ∀ k, (√(m k + 1 : ℕ) : ℂ) • adjoint (A k) (only n w (m + Finsupp.single k 1)) = if m + Finsupp.single k 1 = n then (√(n k) : ℂ) • adjoint (A k) w else 0 := fun k => by
    rw [only_at]
    split_ifs with h
    · rw [← h, Finsupp.add_apply, Finsupp.single_eq_same]
    · rw [map_zero, smul_zero]
  have o : out A (only n w) m = ∑ k ∈ n.support, if m + Finsupp.single k 1 = n then (√(n k) : ℂ) • adjoint (A k) w else 0 := by
    rw [out, tsum_congr e]
    refine tsum_eq_sum fun k hk => if_neg fun h => hk ?_
    rw [Finsupp.mem_support_iff, ← h, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  have back : ∀ k ∈ n.support, (m + Finsupp.single k 1 = n ↔ m = n - Finsupp.single k 1) := fun k hk => by
    have le : Finsupp.single k 1 ≤ n := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk))
    exact ⟨fun h => by rw [← h, add_tsub_cancel_right], fun h => by rw [h, tsub_add_cancel_of_le le]⟩
  rw [gives_at, o]
  by_cases hn : total n ≤ L
  · rw [if_pos hn, at_sum]
    split_ifs with hm
    · exact Finset.sum_congr rfl fun k hk => by rw [only_at]; simp only [back k hk]
    · refine (Finset.sum_eq_zero fun k hk => ?_).symm
      rw [only_at, if_neg fun h => hm ?_]
      rw [← total_more m k, (back k hk).mpr h]
      exact hn
  · rw [if_neg hn, at_zero]
    split_ifs with hm
    · refine Finset.sum_eq_zero fun k _ => if_neg fun h => hn ?_
      rw [← h, total_more]
      exact hm
    · rfl

theorem takes_at (hA : Summable fun k => ‖A k‖ ^ 2) (L : ℕ) (v : Field κ W) (n : κ →₀ ℕ) : adjoint (gives A hA L) v n = if total n ≤ L then into A v n else 0 := by
  refine ext_inner_left ℂ fun w => ?_
  rw [← only_inner, adjoint_inner_right, gives_only]
  split_ifs
  · rw [sum_inner, into_sum, inner_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [only_inner, inner_smul_left, inner_smul_right, adjoint_inner_left, Complex.conj_ofReal]
  · rw [inner_zero_left, inner_zero_right]

/-- The cut energy does what the whole energy does, at all patterns with at most `L` quanta. -/
theorem between_at (hA : Summable fun k => ‖A k‖ ^ 2) (L : ℕ) (v : Field κ W) (n : κ →₀ ℕ) : adjoint (between A hA L) v n = if total n ≤ L then acts A v n else 0 := by
  rw [between, map_add, adjoint_adjoint, ContinuousLinearMap.add_apply, at_add, takes_at, gives_at]
  simp only [Nat.succ_le_succ_iff]
  split_ifs
  · rw [acts_parts hA (size_all v)]
  · rw [add_zero]

variable {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W}

omit [CompleteSpace W] in
theorem back_at (t : ℝ) (v : Field κ W) (n : κ →₀ ℕ) : (law f R t).symm v n = turn (energy f n * t) • (R t).symm (v n) := by
  obtain ⟨u, rfl⟩ := (law f R t).surjective v
  rw [LinearIsometryEquiv.symm_apply_apply, law_at, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul, ← turn_add, ← add_mul, neg_add_cancel, zero_mul, Wavedial.turn_zero, one_smul]

/-- **Schrödinger's equation for matter and all waves together.** `M` is a law of the whole. It does the same at every time and is continuous in time. For every state `v` and for every pattern `n` of the quanta it says: the derivative of the part of the state with this pattern is `- i` times the energy of the pattern, the energy of the matter and the energy between matter and light, applied to the state. The energy of the matter appears through its law `R`. -/
structure Moves (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (A : κ → W →L[ℂ] W) (M : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) : Prop where
  goes : Goes M
  rule : ∀ v n t, HasDerivAt (fun t => turn (energy f n * t) • (R t).symm (M t v n)) (-Complex.I • turn (energy f n * t) • (R t).symm (acts A (M t v) n)) t

theorem run_at (hA : Summable fun k => ‖A k‖ ^ 2) (L : ℕ) (t : ℝ) (v : Field κ W) (n : κ →₀ ℕ) : run (law f R) (adjoint (between A hA L)) t v n = if total n ≤ L then -Complex.I • turn (energy f n * t) • (R t).symm (acts A (law f R t v) n) else 0 := by
  show (-Complex.I • (law f R t).symm (adjoint (between A hA L) (law f R t v))) n = _
  rw [at_smul, back_at, between_at]
  split_ifs
  · rfl
  · rw [map_zero, smul_zero, smul_zero]

theorem moves_of (law_ : Goes R) (hA : Summable fun k => ‖A k‖ ^ 2) {M : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (h : Obeys (law f R) few (between A hA) M) : Moves f R A M where
  goes := h.goes
  rule v n t := by
    have p := spot_moves (pushed (steps law_ hA) (path_cont (free_goes law_) h v) (h.moves v) (total n) t) n
    have e : (fun t => few (total n) ((law f R t).symm (M t v)) n) = fun t => turn (energy f n * t) • (R t).symm (M t v n) := funext fun t => by rw [few_at, if_pos le_rfl, back_at]
    rw [e, map_zero, add_zero, run_at, if_pos le_rfl, LinearIsometryEquiv.apply_symm_apply] at p
    exact p

theorem obeys_of (law_ : Goes R) (hA : Summable fun k => ‖A k‖ ^ 2) {M : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (h : Moves f R A M) : Obeys (law f R) few (between A hA) M where
  goes := h.goes
  moves v := by
    have c : Continuous fun t => (law f R t).symm (M t v) := along_back (free_goes law_) (h.goes.cont v)
    refine summed (steps law_ hA) c fun L t => ?_
    have gc : Continuous fun t => run (law f R) (adjoint (between A hA L)) t ((law f R t).symm (M t v)) + few L 0 := (cut_cont (steps law_ hA) c L).add continuous_const
    refine by_patterns gc (fun n t => ?_) t
    rw [map_zero, add_zero, run_at, LinearIsometryEquiv.apply_symm_apply]
    simp only [few_at, back_at]
    split_ifs
    · exact h.rule v n t
    · exact hasDerivAt_const t 0

/-- **The law of matter and infinitely many waves exists.** The matter is anything, with any law `R`. Its energy need not have a bound. There are at most countably many waves with any frequencies `f k`. Every wave acts on the matter by its own quantity `A k` with the true strength, which has no bound. The only condition is that the sum of the squares of the `‖A k‖` is finite. -/
theorem exists_moves (law_ : Goes R) (hA : Summable fun k => ‖A k‖ ^ 2) : ∃ M, Moves f R A M := by
  obtain ⟨M, hM⟩ := exists_law (steps (f := f) law_ hA)
  exact ⟨M, moves_of law_ hA hM⟩

/-- **There is only one such law.** -/
theorem one_moves (law_ : Goes R) (hA : Summable fun k => ‖A k‖ ^ 2) {M M' : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (h : Moves f R A M) (h' : Moves f R A M') : M = M' :=
  one_law (steps law_ hA) (obeys_of law_ hA h) (obeys_of law_ hA h')

/-- **From patterns to the law.** The states `χ` and `η` are given. If `χ` obeys the equation without time with the source `η` at every pattern, then it obeys this equation for the law `M` of the whole. So nothing has to be assumed about the domain of the energy behind `M`. -/
theorem from_patterns (law_ : Goes R) (hA : Summable fun k => ‖A k‖ ^ 2) {M : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (h : Moves f R A M) {q : ℝ} {χ η : Field κ W}
    (rule : ∀ n t, HasDerivAt (fun t => turn ((energy f n + q) * t) • (R t).symm (χ n)) (-Complex.I • turn ((energy f n + q) * t) • (R t).symm (acts A χ n + η n)) t) (t : ℝ) :
    HasDerivAt (fun t => turn (q * t) • (M t).symm χ) (-Complex.I • turn (q * t) • (M t).symm η) t := by
  refine from_law (steps law_ hA) (obeys_of law_ hA h) (fun L t => ?_) t
  have gc : Continuous fun t => -Complex.I • turn (q * t) • (law f R t).symm (adjoint (between A hA L) χ + few L η) := ((Lawstands.turn_cont q).smul (Lawstands.back_cont (free_goes law_).cont _)).const_smul _
  refine by_patterns gc (fun n t => ?_) t
  have tt : ∀ t, turn (q * t) * turn (energy f n * t) = turn ((energy f n + q) * t) := fun t => by rw [← turn_add]; congr 1; ring
  simp only [at_smul, back_at, at_add, few_at, between_at]
  simp only [smul_smul (turn (q * _)), tt]
  split_ifs
  · exact rule n t
  · simp only [add_zero, map_zero, smul_zero]
    exact hasDerivAt_const t 0

#print axioms spot_at
#print axioms spot_moves
#print axioms by_patterns
#print axioms into_sum
#print axioms gives_only
#print axioms takes_at
#print axioms between_at
#print axioms back_at
#print axioms run_at
#print axioms moves_of
#print axioms obeys_of
#print axioms exists_moves
#print axioms one_moves
#print axioms from_patterns
end Openlight
