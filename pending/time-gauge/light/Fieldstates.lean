import Fieldcuts
import Fieldlimits
import Opentime
import Atomintime

/- **Matter and infinitely many waves of light that act on each other in any way have states with exact energies.** The matter has finitely many independent states. The waves have positive frequencies, and only finitely many lie below each bound, as in a closed space. Each wave acts on the matter by its own quantity `A k`, with the true strength. The sum of the squares of the `‖A k‖` is finite, and nothing else is asked of them. Then near the energy of every pattern of quanta there is an exact energy of the whole (`there_is`). So the exact energies have no upper bound, and the light can have as much energy as one wants (`strong_light`). These states fulfil the conditions of `Opentime.field_time` (`still_states`).

Not claimed: that one chosen wave has many quanta. The theorem gives the energy of the whole, and it does not say how this energy is divided between the waves. -/
namespace Fieldstates
open scoped InnerProductSpace
open ContinuousLinearMap Filter Topology Stored Waveclocks Truecounts Atomlight Openfield Openlight Openclock Meanlight Fieldcuts Anyrest
open OneTime (turn)

variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

omit [Countable κ] in
/-- **The state `v` has the exact energy `E`.** For each pattern `q` of the quanta, the energy of the quanta, the energy `h` of the matter and the energy between the matter and all waves add up to `E`. -/
def Exact (f : κ → ℝ) (h : W →L[ℂ] W) (A : κ → W →L[ℂ] W) (E : ℝ) (v : Field κ W) : Prop := ∀ q, (energy f q : ℂ) • v q + (h (v q) + acts A v q) = (E : ℂ) • v q

variable {f : κ → ℝ} {h : W →L[ℂ] W} {A : κ → W →L[ℂ] W} {E : ℝ}

/-- What the waves and the matter do to each other at one pattern depends continuously on the state. -/
theorem acts_lim (hA : Summable fun k => ‖A k‖ ^ 2) {u : ℕ → Field κ W} {v : Field κ W} (lim : Tendsto u atTop (𝓝 v)) (q : κ →₀ ℕ) : Tendsto (fun j => acts A (u j) q) atTop (𝓝 (acts A v q)) := by
  have k := ((spot q).continuous.tendsto _).comp (((adjoint (between A hA (total q))).continuous.tendsto _).comp lim)
  have e : ∀ w : Field κ W, spot q (adjoint (between A hA (total q)) w) = acts A w q := fun w => by rw [spot_at, between_at, if_pos le_rfl]
  simpa only [Function.comp_def, e] using k

/-- **Exact energies near the energy of every pattern of quanta.** `q₀` is any pattern, for example many quanta in one wave and none in the others. There is a state of the whole with the length one and one exact energy `E`. The distance of `E` from the energy of `q₀` is at most `‖h‖ + 2 √a √(N + 1)`, where `a` is the sum of the squares of the strengths and `N` is the number of quanta in `q₀`. The mean energy of the quanta is finite. Nothing is cut off. -/
theorem there_is [FiniteDimensional ℂ W] [Nontrivial W] (self : adjoint h = h) (hA : Summable fun k => ‖A k‖ ^ 2) (pos : ∀ k, 0 < f k) (few_ : ∀ x, {k | f k ≤ x}.Finite) (q₀ : κ →₀ ℕ) :
    ∃ (E : ℝ) (v : Field κ W), ‖v‖ = 1 ∧ Exact f h A E v ∧ |E - energy f q₀| ≤ ‖h‖ + 2 * (√(∑' k, ‖A k‖ ^ 2) * √((total q₀ : ℝ) + 1)) ∧ Summable fun q => energy f q * ‖v q‖ ^ 2 := by
  classical
  obtain ⟨f₀, f0, low⟩ := lowest pos few_
  have fin := few_patterns f0 low few_
  set F : ℕ → Finset (κ →₀ ℕ) := fun j => (fin (energy f q₀ + j)).toFinset with hF
  have mem : ∀ j q, q ∈ F j ↔ energy f q ≤ energy f q₀ + j := fun j q => by rw [hF]; exact Set.Finite.mem_toFinset _
  set L : ℕ → ℕ := fun j => (F j).sup total + 1 with hL
  have fits : ∀ j, ∀ q ∈ F j, total q + 1 ≤ L j := fun j q hq => Nat.succ_le_succ (Finset.le_sup hq)
  have start : ∀ j, q₀ ∈ F j := fun j => (mem j q₀).mpr (le_add_of_nonneg_right (Nat.cast_nonneg j))
  choose E u one inside near eq using fun j => cut_state (f := f) (A := A) self hA (L j) (start j)
  set b := ‖h‖ + 2 * (√(∑' k, ‖A k‖ ^ 2) * √((total q₀ : ℝ) + 1)) with hb
  have e0 := energy_pos f0 low
  have mean : ∀ j, ∑' q, energy f q * ‖u j q‖ ^ 2 ≤ 2 * (energy f q₀ + b + ‖h‖) + 4 * (∑' k, ‖A k‖ ^ 2) / f₀ := fun j => by
    have := (cut_mean hA f0 low (one j) (inside j) (eq j)).2.1
    linarith [(abs_le.mp (near j)).2]
  have adds := fun j => (cut_mean hA f0 low (one j) (inside j) (eq j)).1
  obtain ⟨s, v, E', mono, lim, limE⟩ := Fieldlimits.settles e0 fin one adds mean near
  have at_ : ∀ q, Tendsto (fun k => u (s k) q) atTop (𝓝 (v q)) := fun q => ((spot q).continuous.tendsto _).comp lim
  refine ⟨E', v, tendsto_nhds_unique lim.norm (by simpa only [one] using tendsto_const_nhds), fun q => ?_, ?_, ?_⟩
  · have left := ((at_ q).const_smul (energy f q : ℂ)).add (((h.continuous.tendsto _).comp (at_ q)).add (acts_lim hA lim q))
    have right := ((Complex.continuous_ofReal.tendsto _).comp limE).smul (at_ q)
    refine tendsto_nhds_unique_of_eventuallyEq left right ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (energy f q - energy f q₀)
    filter_upwards [eventually_ge_atTop n] with k hk
    have big : (n : ℝ) ≤ s k := by exact_mod_cast hk.trans (mono.id_le k)
    have hq : q ∈ F (s k) := (mem _ _).mpr (by linarith)
    have c := cut_at (f := f) (h := h) hA (fits (s k)) (inside (s k)) hq
    rw [eq, at_smul] at c
    exact c.symm
  · exact le_of_tendsto' ((limE.sub_const _).abs) fun k => near (s k)
  · refine summable_of_sum_le (fun q => mul_nonneg (e0 q) (sq_nonneg _)) (c := 2 * (energy f q₀ + b + ‖h‖) + 4 * (∑' k, ‖A k‖ ^ 2) / f₀) fun T => ?_
    refine le_of_tendsto' (tendsto_finset_sum T fun q _ => ((at_ q).norm.pow 2).const_mul (energy f q)) fun k => ?_
    exact ((adds (s k)).sum_le_tsum T fun q _ => mul_nonneg (e0 q) (sq_nonneg _)).trans (mean (s k))

/-- **The mean energy of the quanta is near the exact energy**, for every state with one exact energy in which this mean is finite. `Q` is the mean energy of the quanta. -/
theorem light_energy (hA : Summable fun k => ‖A k‖ ^ 2) {f₀ : ℝ} (f0 : 0 < f₀) (low : ∀ k, f₀ ≤ f k) {v : Field κ W} (one : ‖v‖ = 1) (ex : Exact f h A E v) (fin : Summable fun q => energy f q * ‖v q‖ ^ 2) :
    |E - ∑' q, energy f q * ‖v q‖ ^ 2| ≤ ‖h‖ + 2 * √((∑' k, ‖A k‖ ^ 2) * (∑' q, energy f q * ‖v q‖ ^ 2) / f₀) := by
  classical
  set a := ∑' k, ‖A k‖ ^ 2 with ha
  have a0 : 0 ≤ a := tsum_nonneg fun _ => sq_nonneg _
  set Q := ∑' q, energy f q * ‖v q‖ ^ 2 with hQ
  have e0 := energy_pos f0 low
  have part : ∀ F : Finset (κ →₀ ℕ), ∀ L, ‖gives A hA L (onto F v)‖ ≤ √(a * Q / f₀) := fun F L => by
    have le : ∀ n, (total n : ℝ) * ‖onto F v n‖ ^ 2 ≤ energy f n * ‖v n‖ ^ 2 / f₀ := fun n => by
      have c : ‖onto F v n‖ ^ 2 ≤ ‖v n‖ ^ 2 := by
        rw [onto_at]
        split_ifs
        · exact le_rfl
        · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
      have d : (total n : ℝ) ≤ energy f n / f₀ := (le_div_iff₀' f0).mpr (total_energy low n)
      calc _ ≤ energy f n / f₀ * ‖v n‖ ^ 2 := mul_le_mul d c (sq_nonneg _) (div_nonneg (e0 n) f0.le)
        _ = _ := by ring
    have t := (fin.div_const f₀).of_nonneg_of_le (fun n => by positivity) le
    refine Real.le_sqrt_of_sq_le ((gives_mean hA t L).trans ?_)
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ a0
    rw [hQ, ← tsum_div_const]
    exact t.tsum_le_tsum le (fin.div_const f₀)
  have full : ∀ L, ‖gives A hA L v‖ ≤ √(a * Q / f₀) := fun L => by
    have le : ∀ n, (total n : ℝ) * ‖v n‖ ^ 2 ≤ energy f n * ‖v n‖ ^ 2 / f₀ := fun n => by
      have d : (total n : ℝ) ≤ energy f n / f₀ := (le_div_iff₀' f0).mpr (total_energy low n)
      calc _ ≤ energy f n / f₀ * ‖v n‖ ^ 2 := mul_le_mul_of_nonneg_right d (sq_nonneg _)
        _ = _ := by ring
    have t := (fin.div_const f₀).of_nonneg_of_le (fun n => by positivity) le
    refine Real.le_sqrt_of_sq_le ((gives_mean hA t L).trans ?_)
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ a0
    rw [hQ, ← tsum_div_const]
    exact t.tsum_le_tsum le (fin.div_const f₀)
  have each : ∀ F : Finset (κ →₀ ℕ), |∑ q ∈ F, (E * ‖v q‖ ^ 2 - energy f q * ‖v q‖ ^ 2)| ≤ ‖h‖ + 2 * √(a * Q / f₀) := fun F => by
    set L := F.sup total + 1 with hL
    have short : ‖onto F v‖ ≤ 1 := one ▸ weigh_small v
    have expand : ∀ y : Field κ W, ⟪onto F v, y⟫_ℂ = ∑ q ∈ F, ⟪v q, y q⟫_ℂ := fun y => by
      have e : onto F v = ∑ q ∈ F, only q (v q) := same fun n => by
        rw [onto_at, at_sum]
        simp only [only_at, Finset.sum_ite_eq]
      rw [e, sum_inner]
      exact Finset.sum_congr rfl fun q _ => only_inner q (v q) y
    have e : ((∑ q ∈ F, (E * ‖v q‖ ^ 2 - energy f q * ‖v q‖ ^ 2) : ℝ) : ℂ) = ⟪onto F v, joint h A hA L v⟫_ℂ := by
      rw [expand, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have k : h (v q) + acts A v q = ((E - energy f q : ℝ) : ℂ) • v q := by
        rw [Complex.ofReal_sub, sub_smul, ← ex q, add_sub_cancel_left]
      rw [joint_at hA v (Nat.succ_le_succ (Finset.le_sup hq)), k, inner_smul_right, inner_self_eq_norm_sq_to_K]
      push_cast
      simp only [Complex.coe_algebraMap]
      ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e, joint, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, inner_add_right, inner_add_right, adjoint_inner_right]
    have b1 : ‖⟪onto F v, beside h v⟫_ℂ‖ ≤ ‖h‖ := by
      have c := ((beside (κ := κ) h).le_opNorm v).trans (mul_le_mul_of_nonneg_right (beside_norm h) (norm_nonneg _))
      rw [one, mul_one] at c
      exact (norm_inner_le_norm _ _).trans ((mul_le_mul short c (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have b2 : ‖⟪onto F v, gives A hA L v⟫_ℂ‖ ≤ √(a * Q / f₀) := (norm_inner_le_norm _ _).trans ((mul_le_mul short (full L) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have b3 : ‖⟪gives A hA L (onto F v), v⟫_ℂ‖ ≤ √(a * Q / f₀) := (norm_inner_le_norm _ _).trans (by rw [one, mul_one]; exact part F L)
    have b4 := norm_add_le ⟪onto F v, gives A hA L v⟫_ℂ ⟪gives A hA L (onto F v), v⟫_ℂ
    refine (norm_add_le _ _).trans ?_
    linarith
  have lim : HasSum (fun q => E * ‖v q‖ ^ 2 - energy f q * ‖v q‖ ^ 2) (E - Q) := by
    have k := ((Cutlight.size_sum v).mul_left E).sub fin.hasSum
    rwa [one, one_pow, mul_one] at k
  exact le_of_tendsto' (Tendsto.abs lim) each

/-- **The light can have as much energy as one wants.** For every number `X` there is a state with one exact energy in which the mean energy of the quanta is at least `X`. At least one wave has to be there. -/
theorem strong_light [Nonempty κ] [FiniteDimensional ℂ W] [Nontrivial W] (self : adjoint h = h) (hA : Summable fun k => ‖A k‖ ^ 2) (pos : ∀ k, 0 < f k) (few_ : ∀ x, {k | f k ≤ x}.Finite) (X : ℝ) :
    ∃ (E : ℝ) (v : Field κ W), ‖v‖ = 1 ∧ Exact f h A E v ∧ (Summable fun q => energy f q * ‖v q‖ ^ 2) ∧ X ≤ ∑' q, energy f q * ‖v q‖ ^ 2 := by
  obtain ⟨f₀, f0, low⟩ := lowest pos few_
  set a := ∑' k, ‖A k‖ ^ 2 with ha
  have a0 : 0 ≤ a := tsum_nonneg fun _ => sq_nonneg _
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  obtain ⟨N, hN⟩ := exists_nat_ge ((4 * |X| + 4 * ‖h‖ + 6 * (a / f₀) + f₀) / f₀)
  obtain ⟨E, v, one, ex, near, fin⟩ := there_is (f := f) (A := A) self hA pos few_ (Finsupp.single k₀ N)
  refine ⟨E, v, one, ex, fin, ?_⟩
  have le := light_energy hA f0 low one ex fin
  rw [← ha] at le near
  set Q := ∑' q, energy f q * ‖v q‖ ^ 2 with hQ
  have Q0 : 0 ≤ Q := tsum_nonneg fun q => mul_nonneg (energy_pos f0 low q) (sq_nonneg _)
  have t : total (Finsupp.single k₀ N) = N := Finsupp.sum_single_index rfl
  rw [energy_one, t] at near
  rw [div_le_iff₀ f0] at hN
  have c0 : 0 ≤ a / f₀ := by positivity
  have g1 : 2 * √(a * Q / f₀) ≤ Q + a / f₀ := by
    have e : a * Q / f₀ = a / f₀ * Q := by ring
    have s := Real.sq_sqrt (by positivity : 0 ≤ a / f₀ * Q)
    rw [e]
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    nlinarith [sq_nonneg (Q - a / f₀)]
  have g2 : 2 * (√a * √((N : ℝ) + 1)) ≤ 2 * (a / f₀) + f₀ * (N + 1) / 2 := by
    have s1 := Real.sq_sqrt a0
    have s2 := Real.sq_sqrt (by positivity : 0 ≤ (N : ℝ) + 1)
    have e : a = a / f₀ * f₀ := by field_simp
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (2 * (√a * √((N : ℝ) + 1))) ^ 2 = 4 * (a / f₀ * f₀) * (N + 1) := by rw [← e, mul_pow, mul_pow, s1, s2]; ring
    rw [this]
    nlinarith [sq_nonneg (2 * (a / f₀) - f₀ * (N + 1) / 2)]
  have n1 := (abs_le.mp near).1
  have l1 := (abs_le.mp le).2
  have fk := mul_le_mul_of_nonneg_left (low k₀) (Nat.cast_nonneg (α := ℝ) N)
  have x := le_abs_self X
  have h0 := norm_nonneg h
  linarith

/-- **These states fulfil the conditions of the theorems on time in a field** (`Opentime.field_time`). `R` is the law of the matter with the energy `h`. The mean number of all quanta is finite. -/
theorem exact_still {R : ℝ → W ≃ₗᵢ[ℂ] W} (hR : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) {v : Field κ W} (one : ‖v‖ = 1) (ex : Exact f h A E v) : Openclock.Still f R A E v where
  one := by
    have := Cutlight.size_sum v
    rwa [one, one_pow] at this
  rule n s := by
    refine ((Anyroom.turn_moves (energy f n - E) s).smul (hR (v n) s)).congr_deriv ?_
    have k : acts A v n = (E : ℂ) • v n - (energy f n : ℂ) • v n - h (v n) := by rw [← ex n]; abel
    rw [k, map_sub, map_sub, map_smul, map_smul]
    push_cast
    module

/-- **There are such states for every kind of action between light and matter.** The energies `E` lie near the energy of every pattern `q₀`. -/
theorem still_states [FiniteDimensional ℂ W] [Nontrivial W] (self : adjoint h = h) (hA : Summable fun k => ‖A k‖ ^ 2) (pos : ∀ k, 0 < f k) (few_ : ∀ x, {k | f k ≤ x}.Finite) :
    ∃ R : ℝ → W ≃ₗᵢ[ℂ] W, Goes R ∧ (∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) ∧ ∀ q₀ : κ →₀ ℕ, ∃ (E : ℝ) (Φ : (κ →₀ ℕ) → W), |E - energy f q₀| ≤ ‖h‖ + 2 * (√(∑' k, ‖A k‖ ^ 2) * √((total q₀ : ℝ) + 1)) ∧ Openclock.Still f R A E Φ ∧ Summable fun n => (total n : ℝ) * ‖Φ n‖ ^ 2 := by
  obtain ⟨R, cont, group, hR⟩ := Atomintime.has_law self
  obtain ⟨f₀, f0, low⟩ := lowest pos few_
  refine ⟨R, ⟨fun w => (R 0).injective (by rw [← group, add_zero]), group, cont⟩, hR, fun q₀ => ?_⟩
  obtain ⟨E, v, one, ex, near, fin⟩ := there_is (f := f) (A := A) self hA pos few_ q₀
  refine ⟨E, v, near, exact_still hR one ex, (fin.div_const f₀).of_nonneg_of_le (fun n => by positivity) fun n => ?_⟩
  have d : (total n : ℝ) ≤ energy f n / f₀ := (le_div_iff₀' f0).mpr (total_energy low n)
  calc _ ≤ energy f n / f₀ * ‖v n‖ ^ 2 := mul_le_mul_of_nonneg_right d (sq_nonneg _)
    _ = _ := by ring

#print axioms acts_lim
#print axioms there_is
#print axioms light_energy
#print axioms strong_light
#print axioms exact_still
#print axioms still_states
end Fieldstates
