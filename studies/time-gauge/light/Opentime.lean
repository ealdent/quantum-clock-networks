import Openclock

/- **The time that one wave of a field shows.** `field_time` is the main theorem. It speaks only about the equation without time for the whole field and about Schrödinger's equation at every pattern of the other waves (`Follows`). `weak_quanta` says when the error is small. `universe_time` is the case of the whole energy zero, with a rest made of two parts. -/
namespace Opentime
open scoped InnerProductSpace Topology
open ContinuousLinearMap MeasureTheory Filter Anyrest Openpaths Stored Waveclocks Truecounts Atomlight Openfield Openlight Openclock Blocks Blockforce
open OneTime (turn turn_norm turn_add)
open Wavecourse (force)

/-- The derivative of a changing operator on a moving vector. The operator has to be continuous on each vector, and it has to have a derivative on the vector of this moment. -/
theorem slides {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {T : ℝ → V →L[ℂ] W} (small : ∀ s v, ‖T s v‖ ≤ ‖v‖) (cont : ∀ v, Continuous fun s => T s v) {y : ℝ → V} {y' : V} {d : W} {t : ℝ}
    (hy : HasDerivAt y y' t) (hT : HasDerivAt (fun s => T s (y t)) d t) : HasDerivAt (fun s => T s (y s)) (d + T t y') t := by
  rw [hasDerivAt_iff_tendsto_slope] at hy hT ⊢
  have e : slope (fun s => T s (y s)) t = fun s => slope (fun s => T s (y t)) t s + T s (slope y t s) := funext fun s => by
    have sm : ∀ (r : ℝ) (v : V), T s (r • v) = r • T s v := fun r v => ((T s).restrictScalars ℝ).map_smul r v
    rw [slope_def_module, slope_def_module, slope_def_module, sm, ← smul_add, map_sub]
    congr 1
    abel
  rw [e]
  refine hT.add (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
  have a := (tendsto_iff_norm_sub_tendsto_zero.mp hy).add (tendsto_iff_norm_sub_tendsto_zero.mp (((cont y').tendsto t).mono_left (nhdsWithin_le_nhds (s := {t}ᶜ))))
  rw [add_zero] at a
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) a
  have k : T s (slope y t s) - T t y' = T s (slope y t s - y') + (T s y' - T t y') := by rw [map_sub]; abel
  rw [k]
  exact (norm_add_le _ _).trans (add_le_add_right (small _ _) _)

variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A : κ → W →L[ℂ] W}

/-- **Schrödinger's equation, pattern by pattern, with one more force.** A path that obeys the equation of the law `M` with the additional force `F` obeys, at every pattern, the equation with the energy of the quanta, the energy of the matter, the energy between matter and all waves, and this force. -/
theorem in_patterns {M : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} (hM : Moves f R A M) {ψ F : ℝ → Field κ W} (h : ∀ t, HasDerivAt (fun t => (M t).symm (ψ t)) (-Complex.I • (M t).symm (F t)) t) (n : κ →₀ ℕ) (t : ℝ) :
    HasDerivAt (fun t => turn (energy f n * t) • (R t).symm (ψ t n)) (-Complex.I • turn (energy f n * t) • (R t).symm (Openfield.acts A (ψ t) n + F t n)) t := by
  set T : ℝ → Field κ W →L[ℂ] W := fun s => turn (energy f n * s) • (((R s).symm.toContinuousLinearEquiv : W →L[ℂ] W) ∘L (spot n ∘L ((M s).toContinuousLinearEquiv : Field κ W →L[ℂ] Field κ W))) with hT
  have T_at : ∀ s v, T s v = turn (energy f n * s) • (R s).symm (M s v n) := fun _ _ => rfl
  have small : ∀ s v, ‖T s v‖ ≤ ‖v‖ := fun s v => by
    rw [T_at, norm_smul, turn_norm, one_mul, LinearIsometryEquiv.norm_map, ← LinearIsometryEquiv.norm_map (M s) v, ← spot_at]
    have k := (Cutlight.size_sum (M s v)).summable.le_tsum n fun m _ => sq_nonneg _
    rw [(Cutlight.size_sum (M s v)).tsum_eq] at k
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp k
  have cont : ∀ v, Continuous fun s => T s v := fun v => continuous_iff_continuousAt.mpr fun s => (hM.rule v n s).continuousAt
  have k := slides small cont (h t) (hM.rule ((M t).symm (ψ t)) n t)
  simp only [T_at, LinearIsometryEquiv.apply_symm_apply, map_smul, at_smul] at k
  refine k.congr_deriv ?_
  rw [map_add, smul_add, smul_add, smul_comm (-Complex.I) (turn _) ((R t).symm (F t n))]

omit [Countable κ] in
theorem force_at (c θ : ℝ) (B : W →L[ℂ] W) (v : Field κ W) (n : κ →₀ ℕ) : force c (beside B) θ v n = force c B θ (v n) := by
  simp only [force, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, at_smul, at_add, beside_star, beside_at]

/-- **Schrödinger's equation for the matter and all waves other than `k₀`**, in a classical wave with the frequency of `k₀` and the strength of `c` quanta. At every pattern `m` of the other waves the derivative is `- i` times these energies, applied to the state: the energy of the quanta in the other waves, the energy of the matter, the energy between the matter and all other waves with their true strength, and the force of the classical wave on the matter. -/
def Follows (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (A : κ → W →L[ℂ] W) (k₀ : κ) (c : ℕ) (ψ : ℝ → Field (Others k₀) W) : Prop :=
  ∀ m t, HasDerivAt (fun t => turn (energy (fun k : Others k₀ => f k) m * t) • (R t).symm (ψ t m)) (-Complex.I • turn (energy (fun k : Others k₀ => f k) m * t) • (R t).symm (Openfield.acts (fun k : Others k₀ => A k) (ψ t) m + force c (A k₀) (f k₀ * t) (ψ t m))) t

/-- The mean number of quanta in the wave `k₀`, and one more. -/
noncomputable def meanOf (Φ : (κ →₀ ℕ) → W) (k₀ : κ) : ℝ := ∑' n : κ →₀ ℕ, ((n k₀ : ℝ) + 1) * ‖Φ n‖ ^ 2

omit [Countable κ] [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- If the mean number of all quanta is finite, so is the mean number in each wave. -/
theorem mean_each {Φ : (κ →₀ ℕ) → W} (one : Summable fun n => ‖Φ n‖ ^ 2) (quanta : Summable fun n => (total n : ℝ) * ‖Φ n‖ ^ 2) (k₀ : κ) : HasSum (fun n : κ →₀ ℕ => ((n k₀ : ℝ) + 1) * ‖Φ n‖ ^ 2) (meanOf Φ k₀) := by
  refine ((quanta.add one).of_nonneg_of_le (fun n => by positivity) fun n => ?_).hasSum
  have : (n k₀ : ℝ) * ‖Φ n‖ ^ 2 ≤ total n * ‖Φ n‖ ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast le_total n k₀) (sq_nonneg _)
  linarith

variable {E : ℝ} {Φ : (κ →₀ ℕ) → W}

/-- **Time in a field with infinitely many waves.** The matter is anything, with any law `R`; its energy need not have a bound. There are at most countably many waves, and each wave `k` exchanges single quanta with the matter through its own quantity `A k`, with the true strength. The sum of the squares of the `‖A k‖` is finite. The whole is in any state `Φ` with one exact energy `E` and a finite mean number of quanta. Nothing in this state ever changes.

Then *every* wave `k₀` with a positive frequency tells a time. Choose a number `L` of marks. The numbers of quanta of the wave are cut into blocks. For each block there is one solution `ψ i` of Schrödinger's equation for the matter and all other waves, which act on each other, in a classical wave (`Follows`). The state in which the mark `b` leaves the matter and the other waves is `ψ i` at the time of this mark, up to the turning of its phase. The squares of all errors add up to at most `4 (2 π / f k₀) ^ 2 ‖A k₀‖ ^ 2 (L + 2 T / L)`, where `T` is the mean number of quanta in this wave and one more. The chances of all answers add up to one. -/
theorem field_time (law_ : Goes R) (hA : Summable fun k => ‖A k‖ ^ 2) (st : Still f R A E Φ) (quanta : Summable fun n => (total n : ℝ) * ‖Φ n‖ ^ 2) {k₀ : κ} (f0 : 0 < f k₀) {L : ℕ} (L0 : 0 < L) {φ : ℕ → Field (Others k₀) W} (hφ : φ = rest Φ st.one.summable k₀) :
    ∃ s, 0 < s ∧ s ≤ L ∧ ∃ ψ : ℕ → ℝ → Field (Others k₀) W,
      (∀ i, ψ i 0 = left (start s L i) (size s L i) φ 0 ∧ (∀ t, ‖ψ i t‖ = ‖ψ i 0‖) ∧ Follows f R A k₀ (start s L i) (ψ i)) ∧
      (∀ I, ∑ i ∈ Finset.range I, ∑ b ∈ Finset.range (size s L i), ‖turn (-E * moment (f k₀) (size s L i) b) • left (start s L i) (size s L i) φ b - ψ i (moment (f k₀) (size s L i) b)‖ ^ 2 ≤ 4 * (2 * Real.pi / f k₀) ^ 2 * ‖A k₀‖ ^ 2 * (L + 2 * meanOf Φ k₀ / L)) ∧
      Tendsto (fun I => ∑ i ∈ Finset.range I, ∑ b ∈ Finset.range (size s L i), ‖left (start s L i) (size s L i) φ b‖ ^ 2) atTop (𝓝 1) := by
  obtain ⟨M, hM⟩ := exists_moves (f := fun k : Others k₀ => f k) (A := fun k : Others k₀ => A k) law_ (hA.comp_injective Subtype.val_injective)
  obtain ⟨s, s0, sL, ψ, sol, near, all⟩ := every_wave law_ hA st f0 (mean_each st.one.summable quanta k₀) L0 hM hφ
  refine ⟨s, s0, sL, ψ, fun i => ⟨(sol i).1, (sol i).2.1, fun m t => ?_⟩, near, all⟩
  have k := in_patterns hM (sol i).2.2 m t
  rwa [force_at] at k

/-- **The error is small if single quanta act weakly.** The wave `k₀` acts by `l d`, and `l ^ 2 T ≤ G ^ 2` bounds its strength. Then there is a number `L ≥ G / l` of marks for which the squares of all errors add up to at most `16 (2 π / f k₀) ^ 2 ‖d‖ ^ 2 (G + l) l`. This goes to zero with `l` if `G` stays the same. Nothing is asked of the strength of the other waves. -/
theorem weak_quanta (law_ : Goes R) (hA : Summable fun k => ‖A k‖ ^ 2) (st : Still f R A E Φ) (quanta : Summable fun n => (total n : ℝ) * ‖Φ n‖ ^ 2) {k₀ : κ} (f0 : 0 < f k₀) {l G : ℝ} (l0 : 0 < l) (G0 : 0 < G) {d : W →L[ℂ] W} (hd : A k₀ = (l : ℂ) • d) (strong : l ^ 2 * meanOf Φ k₀ ≤ G ^ 2) {φ : ℕ → Field (Others k₀) W} (hφ : φ = rest Φ st.one.summable k₀) :
    ∃ L : ℕ, 2 ≤ L ∧ G / l ≤ L ∧ ∃ s, 0 < s ∧ s ≤ L ∧ ∃ ψ : ℕ → ℝ → Field (Others k₀) W,
      (∀ i, ψ i 0 = left (start s L i) (size s L i) φ 0 ∧ (∀ t, ‖ψ i t‖ = ‖ψ i 0‖) ∧ Follows f R A k₀ (start s L i) (ψ i)) ∧
      (∀ I, ∑ i ∈ Finset.range I, ∑ b ∈ Finset.range (size s L i), ‖turn (-E * moment (f k₀) (size s L i) b) • left (start s L i) (size s L i) φ b - ψ i (moment (f k₀) (size s L i) b)‖ ^ 2 ≤ 16 * (2 * Real.pi / f k₀) ^ 2 * ‖d‖ ^ 2 * ((G + l) * l)) ∧
      Tendsto (fun I => ∑ i ∈ Finset.range I, ∑ b ∈ Finset.range (size s L i), ‖left (start s L i) (size s L i) φ b‖ ^ 2) atTop (𝓝 1) := by
  obtain ⟨L, L2, low, le⟩ := small_error l0 G0 strong d
  obtain ⟨s, s0, sL, ψ, sol, near, all⟩ := field_time law_ hA st quanta f0 (by omega : 0 < L) hφ
  rw [← hd] at le
  have c := mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 4 * (2 * Real.pi / f k₀) ^ 2)
  exact ⟨L, L2, low, s, s0, sL, ψ, sol, fun I => (near I).trans (by linarith), all⟩

/-- Two laws that do not disturb each other are one law together. -/
theorem both {R S : ℝ → W ≃ₗᵢ[ℂ] W} (hR : Goes R) (hS : Goes S) (com : ∀ s t v, R s (S t v) = S t (R s v)) : Goes fun t => (S t).trans (R t) where
  start v := by rw [LinearIsometryEquiv.trans_apply, hS.start, hR.start]
  group s t v := by simp only [LinearIsometryEquiv.trans_apply, hS.group, hR.group, com]
  cont v := along_law hR (hS.cont v)

/-- **The case of the whole energy zero, with a rest made of two parts.** `W` is the space of the matter and a second part, for example the size of space. `R` is the law of the matter and `S` the law of the second part. Both may have any energy, also one without a lower bound, and they do not disturb each other. So masses that grow with the size are not included here. They are in `Wholeworld.world_time`. The whole energy is zero, as general relativity demands. Then every wave tells a time in which both parts and all other waves together follow Schrödinger's equation. Because the energy is zero, no phase is left over. -/
theorem universe_time {S : ℝ → W ≃ₗᵢ[ℂ] W} (matter : Goes R) (size_ : Goes S) (com : ∀ s t v, R s (S t v) = S t (R s v)) (hA : Summable fun k => ‖A k‖ ^ 2) (st : Still f (fun t => (S t).trans (R t)) A 0 Φ) (quanta : Summable fun n => (total n : ℝ) * ‖Φ n‖ ^ 2) {k₀ : κ} (f0 : 0 < f k₀) {L : ℕ} (L0 : 0 < L) {φ : ℕ → Field (Others k₀) W} (hφ : φ = rest Φ st.one.summable k₀) :
    ∃ s, 0 < s ∧ s ≤ L ∧ ∃ ψ : ℕ → ℝ → Field (Others k₀) W,
      (∀ i, ψ i 0 = left (start s L i) (size s L i) φ 0 ∧ (∀ t, ‖ψ i t‖ = ‖ψ i 0‖) ∧ Follows f (fun t => (S t).trans (R t)) A k₀ (start s L i) (ψ i)) ∧
      (∀ I, ∑ i ∈ Finset.range I, ∑ b ∈ Finset.range (size s L i), ‖left (start s L i) (size s L i) φ b - ψ i (moment (f k₀) (size s L i) b)‖ ^ 2 ≤ 4 * (2 * Real.pi / f k₀) ^ 2 * ‖A k₀‖ ^ 2 * (L + 2 * meanOf Φ k₀ / L)) ∧
      Tendsto (fun I => ∑ i ∈ Finset.range I, ∑ b ∈ Finset.range (size s L i), ‖left (start s L i) (size s L i) φ b‖ ^ 2) atTop (𝓝 1) := by
  have k := field_time (both matter size_ com) hA st quanta f0 L0 hφ
  simpa only [neg_zero, zero_mul, Wavedial.turn_zero, one_smul] using k

#print axioms slides
#print axioms in_patterns
#print axioms force_at
#print axioms mean_each
#print axioms field_time
#print axioms weak_quanta
#print axioms both
#print axioms universe_time
end Opentime
