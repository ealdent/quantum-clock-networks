import Cutstates
import Lightclock

/- **The true equation without time has solutions with many quanta in every wave.** `Lightclock.Timeless` is the equation "energy times state = `E` times state" for matter and finitely many waves, with the true strength of light and no largest number of quanta. Here it is shown that it has solutions. The strengths of single quanta are any fixed ones, and nothing is asked of the frequencies. For every large energy `X` there is a solution of length one in which every wave has at least about `X` divided by its frequency and by the number of the waves, for all waves at once, with a chance as near to one as one likes (`true_states`, `strong_states`). The proof takes the states of `Cutstates` for the interaction that is cut off at `M` quanta, and lets `M` grow. The mean energy of the waves has a bound that does not depend on `M`, so nothing gets lost in the limit. -/
namespace Truestates
open scoped InnerProductSpace ComplexConjugate Topology
open ContinuousLinearMap Filter
open OneTime (turn)
open Waveclocks (Field energy)
open Geomcount Cutlight Cutstates
open Asklight (acts)
open Lightclock (Timeless)

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {h : W →L[ℂ] W}

omit [DecidableEq κ] in
/-- **The equation in plain form.** If the energy `h` of the matter is bounded, the equation without time holds if the energies of matter, light and interaction add up for every pattern of quanta. -/
theorem stands (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) {A : κ → W →L[ℂ] W} {E : ℝ} {Φ : (κ →₀ ℕ) → W} (plain : ∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts A Φ n) : Timeless f R A E Φ := fun n s => by
  refine ((Anyroom.turn_moves (energy f n - E) s).smul (hh (Φ n) s)).congr_deriv ?_
  rw [← plain n, map_sub, map_smul]
  push_cast
  module

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- **Nothing gets lost.** The states `v M` have the length one, and the mean energy of the waves in them is at most `Y`. If they have a limit for every pattern, the limit has the length one, and the same bound for the energy. -/
theorem nothing_lost (pos : ∀ k, 0 < f k) {u : Filter ℕ} [u.NeBot] {v : ℕ → (κ →₀ ℕ) → W} {Φ : (κ →₀ ℕ) → W} {T : ℕ → ℝ} {Y : ℝ} (Y0 : 0 < Y) (one : ∀ M, HasSum (fun n => ‖v M n‖ ^ 2) 1) (mean : ∀ M, HasSum (fun n => energy f n * ‖v M n‖ ^ 2) (T M)) (le : ∀ M, T M ≤ Y) (lim : ∀ n, Tendsto (fun M => v M n) u (𝓝 (Φ n))) :
    HasSum (fun n => ‖Φ n‖ ^ 2) 1 ∧ ∃ T', T' ≤ Y ∧ HasSum (fun n => energy f n * ‖Φ n‖ ^ 2) T' := by
  have e0 : ∀ n : κ →₀ ℕ, 0 ≤ energy f n := fun n => by
    rw [energy_sum]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (pos k).le
  have sq : ∀ n, Tendsto (fun M => ‖v M n‖ ^ 2) u (𝓝 (‖Φ n‖ ^ 2)) := fun n => ((lim n).norm).pow 2
  have most : ∀ t : Finset (κ →₀ ℕ), ∑ n ∈ t, ‖Φ n‖ ^ 2 ≤ 1 := fun t => le_of_tendsto (tendsto_finset_sum t fun n _ => sq n) (Eventually.of_forall fun M => sum_le_hasSum t (fun _ _ => sq_nonneg _) (one M))
  have mostE : ∀ t : Finset (κ →₀ ℕ), ∑ n ∈ t, energy f n * ‖Φ n‖ ^ 2 ≤ Y := fun t => le_of_tendsto (tendsto_finset_sum t fun n _ => (sq n).const_mul (energy f n)) (Eventually.of_forall fun M => (sum_le_hasSum t (fun n _ => mul_nonneg (e0 n) (sq_nonneg _)) (mean M)).trans (le M))
  have sE := summable_of_sum_le (fun n => mul_nonneg (e0 n) (sq_nonneg ‖Φ n‖)) mostE
  refine ⟨?_, _, sE.tsum_le_of_sum_le mostE, sE.hasSum⟩
  refine hasSum_of_isLUB_of_nonneg (f := fun n => ‖Φ n‖ ^ 2) 1 (fun _ => sq_nonneg _) ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact most t
  · refine le_of_forall_pos_le_add fun δ δ0 => ?_
    let t := (Allstrong.is_box pos (Y / δ)).toFinset
    have low : 1 - δ ≤ ∑ n ∈ t, ‖Φ n‖ ^ 2 := by
      refine ge_of_tendsto (tendsto_finset_sum t fun n _ => sq n) (Eventually.of_forall fun M => ?_)
      have a : HasSum _ _ := (one M).sub ((mean M).mul_left (δ / Y))
      have b : HasSum _ _ := hasSum_sum_of_ne_finset_zero (f := fun n => if n ∈ t then ‖v M n‖ ^ 2 else 0) (s := t) fun n hn => if_neg hn
      have c := hasSum_le (fun n => ?_) a b
      · rw [Finset.sum_congr rfl fun n hn => if_pos hn] at c
        refine le_trans ?_ c
        have := mul_le_mul_of_nonneg_left (le M) (by positivity : 0 ≤ δ / Y)
        rw [div_mul_cancel₀ _ Y0.ne'] at this
        linarith
      · have q := sq_nonneg ‖v M n‖
        split_ifs with hn
        · have := mul_nonneg (by positivity : 0 ≤ δ / Y) (mul_nonneg (e0 n) q)
          linarith
        · have big : Y / δ < energy f n := by
            by_contra no
            exact hn ((Set.Finite.mem_toFinset _).mpr (not_lt.mp no))
          have one_le : 1 ≤ δ / Y * energy f n := by
            rw [div_lt_iff₀ δ0] at big
            rw [div_mul_eq_mul_div, le_div_iff₀ Y0]
            linarith
          nlinarith
    linarith [hb ⟨t, rfl⟩]

/-- **The true equation without time has solutions with many quanta in all waves.** There are `d` waves with any frequencies `f k > 0`. The matter has finitely many levels, the law `R` and the energy `h`. The strengths of single quanta are any fixed operators `A k`. Take `0 < ε < 1` and any energy `X` from `enough f A ‖h‖ ε` on. Then there is a state `Φ` of length one that solves the equation, in the plain form and in the form `Timeless`, in which

* with a chance of at least `1 - ε` every wave has at least `⌊ε X / (8 d f k)⌋` and at most `⌊X log (8 d / ε) / f k⌋` quanta, for all waves at once,
* the energy `E` is at most `top d ε X = 2 X (d + log (16 / ε))`,
* the mean energy `T` of the waves is at most `2 * top d ε X`, and at most twice the energy `E` and a number that does not depend on `X`. -/
theorem true_states [FiniteDimensional ℂ W] [Nontrivial W] (pos : ∀ k, 0 < f k) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (hh : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) (A : κ → W →L[ℂ] W) {ε X : ℝ} (e0 : 0 < ε) (e1 : ε < 1) (X0 : 0 < X) (big : enough f A ‖h‖ ε ≤ X) :
    ∃ (E : ℝ) (Φ : (κ →₀ ℕ) → W), HasSum (fun n => ‖Φ n‖ ^ 2) 1 ∧ (∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts A Φ n) ∧ Timeless f R A E Φ ∧ 1 - ε ≤ ∑ n ∈ range (least f X (8 / ε)) (most f X (8 / ε)), ‖Φ n‖ ^ 2 ∧ E ≤ top (Fintype.card κ) ε X ∧ ∃ T, T ≤ 2 * top (Fintype.card κ) ε X ∧ T ≤ 2 * (E + (shift f A ‖h‖ ε + ‖h‖)) ∧ HasSum (fun n => energy f n * ‖Φ n‖ ^ 2) T := by
  choose L v one plain many high T hT rel mean using fun M : ℕ => cut_state pos cont group hh A e0 e1 X0 big (Nat.succ_ne_zero M)
  have sum : ∀ M, HasSum (fun n => ‖v M n‖ ^ 2) 1 := fun M => by simpa [one M] using size_sum (v M)
  let u := hyperfilter ℕ
  have uu : (u : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have : ProperSpace W := FiniteDimensional.proper ℂ W
  have ball : ∀ M n, v M n ∈ Metric.closedBall (0 : W) 1 := fun M n => by
    rw [mem_closedBall_zero_iff]
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp (le_hasSum (sum M) n fun _ _ => sq_nonneg _)
  have limits : ∀ n, ∃ x : W, Tendsto (fun M => v M n) u (𝓝 x) := fun n => by
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : W) 1).ultrafilter_le_nhds (u.map fun M => v M n) (le_principal_iff.mpr (show ∀ᶠ M in (u : Filter ℕ), v M n ∈ Metric.closedBall (0 : W) 1 from Eventually.of_forall fun M => ball M n))
    exact ⟨x, hx⟩
  choose Φ lim using limits
  have n0 : ∀ n : κ →₀ ℕ, 0 ≤ energy f n := fun n => by
    rw [energy_sum]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (pos k).le
  have low : ∀ M, -(shift f A ‖h‖ ε + ‖h‖) ≤ L M := fun M => by
    have := (mean M).nonneg fun n => mul_nonneg (n0 n) (sq_nonneg _)
    linarith [rel M]
  obtain ⟨E, hE, limE⟩ := (isCompact_Icc (a := -(shift f A ‖h‖ ε + ‖h‖)) (b := top (Fintype.card κ) ε X)).ultrafilter_le_nhds (u.map L) (le_principal_iff.mpr (show ∀ᶠ M in (u : Filter ℕ), L M ∈ Set.Icc _ _ from Eventually.of_forall fun M => ⟨low M, high M⟩))
  have limE : Tendsto L u (𝓝 E) := limE
  have Y0 : 0 < 2 * top (Fintype.card κ) ε X := by
    have := log_one e0 e1
    unfold top
    positivity
  obtain ⟨whole, T', le', mean'⟩ := nothing_lost pos Y0 sum mean hT lim
  have eq : ∀ n, ((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n) = acts A Φ n := fun n => by
    have a : Tendsto (fun M => ((L M - energy f n : ℝ) : ℂ) • v M n - h (v M n)) u (𝓝 (((E - energy f n : ℝ) : ℂ) • Φ n - h (Φ n))) :=
      (((Complex.continuous_ofReal.tendsto _).comp (limE.sub_const _)).smul (lim n)).sub ((h.continuous.tendsto _).comp (lim n))
    have b : Tendsto (fun M => acts A (v M) n) u (𝓝 (acts A Φ n)) :=
      tendsto_finset_sum _ fun k _ => ((((A k).continuous.tendsto _).comp (lim _)).const_smul _).add ((((adjoint (A k)).continuous.tendsto _).comp (lim _)).const_smul _)
    refine tendsto_nhds_unique a (b.congr' ?_)
    have few : ∀ᶠ M in (u : Filter ℕ), Asklight.total n ≤ M := uu (eventually_ge_atTop _)
    filter_upwards [few] with M hM
    rw [plain, cut_true A (v M) (fun k => Nat.lt_succ_of_le ((Asklight.le_total n k).trans hM)) (Nat.succ_ne_zero M)]
  refine ⟨E, Φ, whole, eq, stands hh eq, ?_, hE.2, T', le', ?_, mean'⟩
  swap
  · refine mean'.tsum_eq ▸ mean'.summable.tsum_le_of_sum_le fun t => ?_
    exact le_of_tendsto_of_tendsto (tendsto_finset_sum t fun n _ => (((lim n).norm).pow 2).const_mul (energy f n)) ((limE.add_const _).const_mul 2) (Eventually.of_forall fun M => (sum_le_hasSum t (fun n _ => mul_nonneg (n0 n) (sq_nonneg _)) (mean M)).trans (rel M))
  exact ge_of_tendsto (tendsto_finset_sum _ fun n _ => ((lim n).norm).pow 2) (Eventually.of_forall fun M => (many M).le)

/-- **As many quanta as one likes.** The matter has finitely many levels and any law `R` of its own that is continuous in time and does the same at every time. The strengths `A k` of single quanta are fixed. For every number `K` and every `ε > 0` the equation without time has a solution of length one in which, with a chance of at least `1 - ε`, every wave has at least `K` quanta, for all waves at once. The mean energy of the waves is finite. -/
theorem strong_states [FiniteDimensional ℂ W] [Nontrivial W] (pos : ∀ k, 0 < f k) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (A : κ → W →L[ℂ] W) (K : ℕ) {ε : ℝ} (e0 : 0 < ε) :
    ∃ (E : ℝ) (Φ : (κ →₀ ℕ) → W) (G : Finset (κ →₀ ℕ)), HasSum (fun n => ‖Φ n‖ ^ 2) 1 ∧ Timeless f R A E Φ ∧ (∀ n ∈ G, ∀ k, K ≤ n k) ∧ 1 - ε ≤ ∑ n ∈ G, ‖Φ n‖ ^ 2 ∧ Summable fun n => energy f n * ‖Φ n‖ ^ 2 := by
  obtain ⟨h, -, hh⟩ := Boxlaw.matter cont group
  set δ := min ε (1 / 2) with hδ
  have d0 : 0 < δ := lt_min e0 (by norm_num)
  have d1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set X := max 1 (max (enough f A ‖h‖ δ) (∑ k, K * (8 / δ * Fintype.card κ * f k))) with hX
  obtain ⟨E, Φ, one, -, true_, many, -, T, -, -, mean⟩ := true_states pos cont group hh A d0 d1 (X := X) (lt_max_of_lt_left one_pos) ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨E, Φ, _, one, true_, fun n hn k => ?_, le_trans (by linarith [min_le_left ε (1 / 2)]) many, mean.summable⟩
  refine le_trans (Nat.le_floor ?_) (range_mem.mp hn k).1
  have c0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨k⟩
  have p := pos k
  rw [le_div_iff₀ (by positivity)]
  refine (Finset.single_le_sum (f := fun k => (K : ℝ) * (8 / δ * Fintype.card κ * f k)) (fun i _ => ?_) (Finset.mem_univ k)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have := pos i
  positivity

#print axioms stands
#print axioms nothing_lost
#print axioms true_states
#print axioms strong_states
end Truestates
