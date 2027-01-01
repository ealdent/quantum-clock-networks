import Covariant
import Untimed

/- **A state without change, and the time in it.** The geometry and the clocks together are a closed system. This file writes down its law: one unitary step for the whole, the same step again and again, so that nothing in the law depends on a time. Then it builds a state of the whole that this law leaves unchanged, up to an error that is as small as one likes. In this state nothing ever happens as seen from outside. But the clocks in it have joint readings, and these lie on the curve of the proper times of a spacetime that solves Einstein's equations. So the time is in the relations between the clocks, and it is nowhere else. -/
namespace Stationary
open Swaps hiding turn
open Mirror Weave Entries Glide Faithful Regained Adjoined Paced Applied Clocks Proper Definite Readings Superposed Chosen Dials Untimed Covariant
open Filter Topology Asymptotics
open scoped InnerProductSpace

section law
variable {m : ℕ} {b : ℝ} (hb : 1 / 2 < b) (N : ℕ) (Λ : ℝ) (ρ : Fin m → ℝ) (h : ℝ) (c : ℝ)

theorem run_add {ι : Type*} (R : ι → ℝ → Space →L[ℂ] Space) (θ : ι → ℝ) (l : List ι) (v w : Space) : run R θ l c (v + w) = run R θ l c v + run R θ l c w := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg _ ih).trans (map_add _ _ _)

theorem run_smul {ι : Type*} (R : ι → ℝ → Space →L[ℂ] Space) (θ : ι → ℝ) (l : List ι) (k : ℂ) (v : Space) : run R θ l c (k • v) = k • run R θ l c v := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg _ ih).trans (map_smul _ _ _)

/-- **One step of the closed system**, for one value `ε j` of the energy of each clock. Each clock moves by `h` times its energy times the rate at its place, and then the waves go on by `h`. The operators are always the ones at the instant zero. -/
noncomputable def step (ε : Fin m → ℝ) (v : Space) : Space := time (c * h) (run (fun j => Clocks.rate hb N Λ (ρ j, 0)) (fun j => h * ε j) (List.finRange m) c v)

variable {L : Type*} [Fintype L]

/-- **The law of the whole**: one step for the geometry and all clocks. -/
noncomputable def law (ε : L → Fin m → ℝ) : World L →ₗ[ℂ] World L where
  toFun Ψ := WithLp.toLp 2 fun l => step hb N Λ ρ h c (ε l) (Ψ l)
  map_add' Ψ Φ := by
    ext l
    show step hb N Λ ρ h c (ε l) (Ψ l + Φ l) = step hb N Λ ρ h c (ε l) (Ψ l) + step hb N Λ ρ h c (ε l) (Φ l)
    rw [step, run_add, map_add, step, step]
  map_smul' k Ψ := by
    ext l
    show step hb N Λ ρ h c (ε l) (k • Ψ l) = k • step hb N Λ ρ h c (ε l) (Ψ l)
    rw [step, run_smul, map_smul, step]

/-- The law keeps the length of every state. -/
theorem law_keeps (ε : L → Fin m → ℝ) (Ψ : World L) : ‖law hb N Λ ρ h c ε Ψ‖ = ‖Ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun l _ => congrArg (· ^ 2) (((time _).norm_map _).trans (run_keeps (R := fun j => Clocks.rate hb N Λ (ρ j, 0)) _ (fun j => rate_self hb N Λ _ c) (Ψ l)))

theorem powers_keep {D : World L →ₗ[ℂ] World L} (hD : ∀ Ψ, ‖D Ψ‖ = ‖Ψ‖) (k : ℕ) (Ψ : World L) : ‖(D ^ k) Ψ‖ = ‖Ψ‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, hD, ih]

/-- The first `k` steps of a journey with the length `h` of the steps. -/
noncomputable def walk (ε : Fin m → ℝ) (k : ℕ) (v : Space) : Space := run (fun i : ℕ × Fin m => Clocks.rate hb N Λ (ρ i.2, h * i.1)) (fun i => h * ε i.2) (order k m) c v

theorem walk_succ (ε : Fin m → ℝ) (k : ℕ) (v : Space) : walk hb N Λ ρ h c ε (k + 1) v = run (fun j => Clocks.rate hb N Λ (ρ j, h * k)) (fun j => h * ε j) (List.finRange m) c (walk hb N Λ ρ h c ε k v) := by
  have e : order (k + 1) m = (List.finRange m).map (fun j => (k, j)) ++ order k m := by
    rw [order, order, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.product_cons]
  rw [walk, walk, run, e, List.foldr_append, List.foldr_map]
  rfl

/-- **The same step again and again is the motion of the clocks in the moving geometry**, seen from the other side: there the waves stand still and the observables go on with time. -/
theorem steps_walk {Λ : ℝ} (Λ1 : 1 ≤ Λ) (ε : Fin m → ℝ) (k : ℕ) (v : Space) : (step hb N Λ ρ h c ε)^[k] v = time (c * (h * k)) (walk hb N Λ ρ h c ε k v) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, mul_zero, mul_zero, time_zero]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, walk_succ, step]
    have go : ∀ (l : List (Fin m)) (w : Space), run (fun j => Clocks.rate hb N Λ (ρ j, 0)) (fun j => h * ε j) l c (time (c * (h * k)) w) = time (c * (h * k)) (run (fun j => Clocks.rate hb N Λ (ρ j, h * k)) (fun j => h * ε j) l c w) := fun l w => by
      induction l with
      | nil => rfl
      | cons j l il => exact (congrArg _ il).trans (drive_carried hb N Λ1 _ (ρ j) (h * k) c _)
    rw [go, ← time_add]
    congr 1
    push_cast
    ring_nf

/-- The geometry goes on by `t`, and the clocks stay. -/
noncomputable def onward (t : ℝ) (Ψ : World L) : World L := WithLp.toLp 2 fun l => time t (Ψ l)

theorem onward_norm (t : ℝ) (Ψ : World L) : ‖onward t Ψ‖ = ‖Ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun l _ => congrArg (· ^ 2) ((time t).norm_map _)

theorem onward_sub (t : ℝ) (Ψ Φ : World L) : onward t Ψ - onward t Φ = onward t (Ψ - Φ) := by
  ext l
  exact (map_sub (time t) (Ψ l) (Φ l)).symm

theorem onward_hands {K : ℕ} (t : ℝ) (s : Fin m → ℝ) (v : Space) : onward t (hands K s v) = hands K s (time t v) := by
  ext l
  exact map_smul (time t) _ v

/-- After `k` steps the whole is where the motion with the time `T = h k` brings it, and the waves have gone on by this time. -/
theorem law_evolve {Λ : ℝ} (Λ1 : 1 ≤ Λ) (ε : L → Fin m → ℝ) {k : ℕ} (k0 : 0 < k) (T : ℝ) (Ψ : World L) : (law hb N Λ ρ (T / k) c ε ^ k) Ψ = onward (c * T) (evolve hb N Λ ρ T k ε c Ψ) := by
  have k1 : (k : ℝ) ≠ 0 := by positivity
  have at' : ∀ (i : ℕ) (l : L), (law hb N Λ ρ (T / k) c ε ^ i) Ψ l = (step hb N Λ ρ (T / k) c (ε l))^[i] (Ψ l) := fun i l => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]
      rfl
  ext l
  rw [at', steps_walk hb N ρ _ c Λ1, div_mul_cancel₀ _ k1]
  show time (c * T) (walk hb N Λ ρ (T / k) c (ε l) k (Ψ l)) = time (c * T) (journey hb N Λ ρ T k (ε l) c (Ψ l))
  rw [walk, journey]
  simp only [div_mul_eq_mul_div]
end law

section still
variable {L : Type*} [Fintype L]

/-- **The superposition of the moments** `0, 1, …, q` of the motion `D`, all with the same amplitude. -/
noncomputable def still (D : World L →ₗ[ℂ] World L) (q : ℕ) (Ψ : World L) : World L := ∑ i : Fin (q + 1), (((√(q + 1))⁻¹ : ℝ) : ℂ) • (D ^ (i : ℕ)) Ψ

/-- **It does not change**, up to an error from its two ends. -/
theorem still_stays {D : World L →ₗ[ℂ] World L} (hD : ∀ Ψ, ‖D Ψ‖ = ‖Ψ‖) (q : ℕ) (Ψ : World L) : ‖D (still D q Ψ) - still D q Ψ‖ ≤ 2 / √(q + 1) * ‖Ψ‖ := by
  have e : D (still D q Ψ) - still D q Ψ = (((√(q + 1))⁻¹ : ℝ) : ℂ) • ((D ^ (q + 1)) Ψ - Ψ) := by
    rw [still, ← Finset.smul_sum, map_smul, ← smul_sub, map_sum, ← Finset.sum_sub_distrib]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => D ((D ^ i) Ψ) - (D ^ i) Ψ) (q + 1)]
    have t := Finset.sum_range_sub (fun i => (D ^ i) Ψ) (q + 1)
    rw [pow_zero, Module.End.one_apply] at t
    rw [← t]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ', Module.End.mul_apply]
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have n := (norm_sub_le ((D ^ (q + 1)) Ψ) Ψ).trans_eq (by rw [powers_keep hD])
  calc (√(q + 1))⁻¹ * ‖(D ^ (q + 1)) Ψ - Ψ‖ ≤ (√(q + 1))⁻¹ * (‖Ψ‖ + ‖Ψ‖) := mul_le_mul_of_nonneg_left n (by positivity)
    _ = _ := by ring

theorem even_total (q : ℕ) : ∑ _i : Fin (q + 1), ‖(((√(q + 1))⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 := by
  have p : (0 : ℝ) < q + 1 := by positivity
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt p.le]
  push_cast
  exact mul_inv_cancel₀ p.ne'
end still

section state
variable {S : Type*} [Fintype S] {u : S → ℝ → Waves} {M : S → Bool → Bool → ℝ → ℂ} {E : S → ℝ} {H γ : S → ℝ → ℝ → ℝ} (g : ∀ k, Known (u k) (M k) (E k) (H k) (γ k)) {m : ℕ} {b : ℝ} (hb : 1 / 2 < b) {ρ : Fin m → ℝ} (ρ0 : ∀ j, 0 < ρ j) {h : ℝ} (h0 : 0 < h)

/-- The motion of the whole by the time `h`, in `n` steps. The clocks have dials with `K` marks. -/
noncomputable def motion (K : ℕ) (P : ℝ) (N : ℕ) (Λ : ℝ) (ρ : Fin m → ℝ) (h : ℝ) (n : ℕ) (c : ℝ) : World (Fin m → Fin K) →ₗ[ℂ] World (Fin m → Fin K) := law hb N Λ ρ (h / n) c (ladder K P) ^ n

theorem motion_keeps (K : ℕ) (P : ℝ) (N : ℕ) (Λ : ℝ) (ρ : Fin m → ℝ) (h : ℝ) (n : ℕ) (c : ℝ) (Ψ : World (Fin m → Fin K)) : ‖motion hb K P N Λ ρ h n c Ψ‖ = ‖Ψ‖ := powers_keep (law_keeps hb N Λ ρ _ c _) n Ψ

include g ρ0 h0

/-- After `i` motions the hands are where the proper times put them, and the waves have gone on. -/
theorem motion_near (K : ℕ) (P : ℝ) (q : ℕ) {η : ℝ} (η0 : 0 < η) : ∀ᶠ n in atTop, ∀ᶠ N in atTop, ∀ᶠ Λ in atTop, ∀ᶠ c in atTop, ∀ x : S × Fin (q + 1),
    ‖(motion hb K P N Λ ρ h n c ^ (x.2 : ℕ)) (beside (ready K) (unit (u x.1) c)) - hands K (fun j => 1 / 4 + proper (H x.1) (γ x.1) (ρ j) (h * (x.2 : ℕ)) / P) (time (c * (h * (x.2 : ℕ))) (unit (u x.1) c))‖ ≤ η := by
  have one : ∀ x : S × Fin (q + 1), ∀ᶠ n in atTop, ∀ᶠ N in atTop, ∀ᶠ Λ in atTop, ∀ᶠ c in atTop,
      ‖(motion hb K P N Λ ρ h n c ^ (x.2 : ℕ)) (beside (ready K) (unit (u x.1) c)) - hands K (fun j => 1 / 4 + proper (H x.1) (γ x.1) (ρ j) (h * (x.2 : ℕ)) / P) (time (c * (h * (x.2 : ℕ))) (unit (u x.1) c))‖ ≤ η := fun ⟨k, i, _⟩ => by
    show ∀ᶠ n in atTop, ∀ᶠ N in atTop, ∀ᶠ Λ in atTop, ∀ᶠ c in atTop, ‖(motion hb K P N Λ ρ h n c ^ i) (beside (ready K) (unit (u k) c)) - hands K (fun j => 1 / 4 + proper (H k) (γ k) (ρ j) (h * i) / P) (time (c * (h * i)) (unit (u k) c))‖ ≤ η
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · refine Eventually.of_forall fun n => Eventually.of_forall fun N => Eventually.of_forall fun Λ => Eventually.of_forall fun c => ?_
      have e : after (ladder K P) (fun _ : Fin m => 0) (ready K) = ready K := funext fun l => by simp [after]
      have r := moved K P (fun _ : Fin m => 0) (unit (u k) c)
      rw [e] at r
      simp only [Nat.cast_zero, mul_zero, proper_start, time_zero, pow_zero, Module.End.one_apply]
      rw [r, sub_self, norm_zero]
      exact η0.le
    · have i1 : (i : ℝ) ≠ 0 := by positivity
      have far : Tendsto (fun n : ℕ => n * i) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n i0) tendsto_id
      filter_upwards [far.eventually (snapshots (g k) hb ρ0 (T := fun _ : Unit => h * i) (fun _ => by positivity) K P η0), eventually_gt_atTop 0] with n hn n0
      have n1 : (n : ℝ) ≠ 0 := by positivity
      filter_upwards [hn] with N hN
      filter_upwards [hN, eventually_ge_atTop 1] with Λ hΛ Λ1
      filter_upwards [hΛ] with c hc
      have e : h / n = h * i / ((n * i : ℕ) : ℝ) := by push_cast; field_simp
      rw [motion, ← pow_mul, e, law_evolve hb N ρ c Λ1 _ (Nat.mul_pos n0 i0), ← onward_hands, onward_sub, onward_norm]
      exact hc ()
  filter_upwards [eventually_all.mpr one] with n h
  filter_upwards [eventually_all.mpr h] with N h
  filter_upwards [eventually_all.mpr h] with Λ h
  exact eventually_all.mpr h

/-- **A state without change whose clocks show the time of general relativity.** Take any finite number of states with definite geometries, clocks at any places away from the axis, any time `h`, and any number `q` of moments. Let the dials have enough marks. For each scale `c` of the waves there is one unitary motion `D` of the whole, the same for all the geometries, which is a power of one step that does not depend on time. The state `Ψ = still D q …` has length almost one, and `D` changes it by not more than `2 / √(q + 1)`. In `Ψ` the joint readings of the clocks lie on the curve of the proper times. Each of the `q + 1` moments is there with the probability `1 / (q + 1)`, and other readings almost never occur. -/
theorem timeless (j : Fin m) (q : ℕ) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ P, 0 < P ∧ ∀ η : ℝ, 0 < η → ∀ᶠ K : ℕ in atTop, ∃ (n N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧ ∀ᶠ c in atTop, ∀ k,
      let D := motion hb K P (N c) (Λ c) ρ h (n c) c
      let Ψ := still D q (beside (ready K) (unit (u k) c))
      ‖D Ψ - Ψ‖ ≤ 2 / √(q + 1) ∧ Shows P (fun (i : Fin (q + 1)) j => proper (H k) (γ k) (ρ j) (h * (i : ℕ))) (fun _ => (((√(q + 1))⁻¹ : ℝ) : ℂ)) δ η Ψ ∧
        1 - η ≤ chance (along K P (fun T j => proper (H k) (γ k) (ρ j) T) δ) Ψ := by
  have T0 : ∀ i : Fin (q + 1), 0 ≤ h * (i : ℕ) := fun i => by positivity
  have s0 : ∀ k (i : Fin (q + 1)) j, 0 ≤ proper (H k) (γ k) (ρ j) (h * (i : ℕ)) := fun k i j => proper_nonneg ((g k).smooth (ρ0 j)) (T0 i)
  let P := 4 * δ + ∑ x : S × Fin (q + 1) × Fin m, 2 * proper (H x.1) (γ x.1) (ρ x.2.2) (h * (x.2.1 : ℕ))
  have sum0 : 0 ≤ ∑ x : S × Fin (q + 1) × Fin m, 2 * proper (H x.1) (γ x.1) (ρ x.2.2) (h * (x.2.1 : ℕ)) := Finset.sum_nonneg fun x _ => by linarith [s0 x.1 x.2.1 x.2.2]
  have sP : ∀ k (i : Fin (q + 1)) j, 2 * proper (H k) (γ k) (ρ j) (h * (i : ℕ)) ≤ P := fun k i j => by
    have a := Finset.single_le_sum (f := fun x : S × Fin (q + 1) × Fin m => 2 * proper (H x.1) (γ x.1) (ρ x.2.2) (h * (x.2.1 : ℕ))) (fun x _ => by linarith [s0 x.1 x.2.1 x.2.2]) (Finset.mem_univ (k, i, j))
    show _ ≤ 4 * δ + _
    linarith
  have δP : 4 * δ ≤ P := le_add_of_nonneg_right sum0
  refine ⟨P, by linarith, fun η η0 => ?_⟩
  have all := eventually_all.mpr fun k => read (w := fun _ : Fin (q + 1) => (((√(q + 1))⁻¹ : ℝ) : ℂ)) (s0 k) (fun i i' d => ⟨j, fun e => d (Fin.ext (by exact_mod_cast mul_left_cancel₀ h0.ne' ((proper_up ((g k).smooth (ρ0 j))).injective e)))⟩) (even_total q) δ0 δP (sP k) η0
  filter_upwards [all, eventually_gt_atTop 0] with K all K0
  choose e e0 all using all
  obtain ⟨n, N, Λ, x, y, z, near⟩ := path (f := fun n N Λ c => ‖fun x : S × Fin (q + 1) => (motion hb K P N Λ ρ h n c ^ (x.2 : ℕ)) (beside (ready K) (unit (u x.1) c)) - hands K (fun j => 1 / 4 + proper (H x.1) (γ x.1) (ρ j) (h * (x.2 : ℕ)) / P) (time (c * (h * (x.2 : ℕ))) (unit (u x.1) c))‖) (g := fun _ => 1) (fun c => zero_le_one) fun η η0 => by
    filter_upwards [motion_near g hb ρ0 h0 K P q η0] with n h
    filter_upwards [h] with N h
    filter_upwards [h] with Λ h
    filter_upwards [h] with c h
    rw [mul_one]
    exact (pi_norm_le_iff_of_nonneg η0.le).mpr h
  refine ⟨n, N, Λ, x, y, z, ?_⟩
  filter_upwards [eventually_all.mpr fun k => near (e k) (e0 k), eventually_all.mpr fun k => unit_norm (g k).there] with c near one k
  have sh := all k (fun i => time (c * (h * (i : ℕ))) (unit (u k) c)) (fun i => ((time _).norm_map _).trans (one k)) (fun i => (motion hb K P (N c) (Λ c) ρ h (n c) c ^ (i : ℕ)) (beside (ready K) (unit (u k) c))) fun i => by
    have := near k
    rw [mul_one] at this
    exact (pi_norm_le_iff_of_nonneg (e0 k).le).mp this (k, i)
  refine ⟨?_, sh, sh.all _ fun i d hd => ⟨h * (i : ℕ), T0 i, hd⟩⟩
  have l : ‖beside (ready (m := m) K) (unit (u k) c)‖ = 1 := by
    have e : after (ladder K P) (fun _ : Fin m => 0) (ready K) = ready K := funext fun l => by simp [after]
    have r := moved K P (fun _ : Fin m => 0) (unit (u k) c)
    rw [e] at r
    rw [r, hands_norm K0, one k]
  have st := still_stays (motion_keeps hb K P (N c) (Λ c) ρ h (n c) c) q (beside (ready K) (unit (u k) c))
  rwa [l, mul_one] at st
end state

/-- **The unchanging state with both polarizations.** The curve on which the readings lie comes from the integrals of `√(-g₀₀)` for the metric that solves Einstein's equations. -/
theorem timeless_turned {α ν : ℝ} (α0 : 0 < α) (ν0 : 0 < ν) {m : ℕ} (j : Fin m) {b : ℝ} (hb : 1 / 2 < b) {ρ : Fin m → ℝ} (ρ0 : ∀ j, 0 < ρ j) {h : ℝ} (h0 : 0 < h) (q : ℕ) {δ : ℝ} (δ0 : 0 < δ) :
    (∀ j k x, 0 < x 1 → Curvature.ricci (Entire.spacetime α ν) j k x = 0) ∧ ∃ P, 0 < P ∧ ∀ η : ℝ, 0 < η → ∀ᶠ K : ℕ in atTop, ∃ (n N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧ ∀ᶠ c in atTop,
      let D := motion hb K P (N c) (Λ c) ρ h (n c) c
      let Ψ := still D q (beside (ready K) (unit (states α ν) c))
      ‖D Ψ - Ψ‖ ≤ 2 / √(q + 1) ∧ |‖Ψ‖ ^ 2 - 1| ≤ η ∧ 1 - η ≤ chance (along K P (fun T j => ∫ t in (0 : ℝ)..T, √(-Entire.spacetime α ν ![t, ρ j, 0, 0] 0 0)) δ) Ψ := by
  refine ⟨fun j k x hx => Entire.vacuum α0 ν0 j k x hx, ?_⟩
  obtain ⟨P, P0, r⟩ := timeless (S := Unit) (fun _ => turned_known α0 ν0) hb ρ0 h0 j q δ0
  simp only [← turned_proper]
  refine ⟨P, P0, fun η η0 => (r η η0).mono fun K r => ?_⟩
  obtain ⟨n, N, Λ, x, y, z, r⟩ := r
  exact ⟨n, N, Λ, x, y, z, r.mono fun c r => ⟨(r ()).1, (r ()).2.1.size, (r ()).2.2⟩⟩

/-- **The unchanging state with any number of pulses.** -/
theorem timeless_pulses {Q : List (ℂ × ℝ)} {ξ : ℝ} (ξ0 : 0 < ξ) (hQ : ∀ p ∈ Q, ξ ≤ p.1.re ∧ 0 ≤ p.2) {m : ℕ} (j : Fin m) {b : ℝ} (hb : 1 / 2 < b) {ρ : Fin m → ℝ} (ρ0 : ∀ j, 0 < ρ j) {h : ℝ} (h0 : 0 < h) (q : ℕ) {δ : ℝ} (δ0 : 0 < δ) :
    (∀ j k x, 0 < x 1 → Curvature.ricci (Curvature.metric (tall Q) (quick Q)) j k x = 0) ∧ ∃ P, 0 < P ∧ ∀ η : ℝ, 0 < η → ∀ᶠ K : ℕ in atTop, ∃ (n N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧ ∀ᶠ c in atTop,
      let D := motion hb K P (N c) (Λ c) ρ h (n c) c
      let Ψ := still D q (beside (ready K) (unit (train Q) c))
      ‖D Ψ - Ψ‖ ≤ 2 / √(q + 1) ∧ |‖Ψ‖ ^ 2 - 1| ≤ η ∧ 1 - η ≤ chance (along K P (fun T j => ∫ t in (0 : ℝ)..T, √(-Curvature.metric (tall Q) (quick Q) ![t, ρ j, 0, 0] 0 0)) δ) Ψ := by
  refine ⟨fun j k x hx => Curvature.pulse_empty (positive ξ0 hQ) j k x hx, ?_⟩
  obtain ⟨P, P0, r⟩ := timeless (S := Unit) (fun _ => train_known ξ0 hQ) hb ρ0 h0 j q δ0
  simp only [← train_proper]
  refine ⟨P, P0, fun η η0 => (r η η0).mono fun K r => ?_⟩
  obtain ⟨n, N, Λ, x, y, z, r⟩ := r
  exact ⟨n, N, Λ, x, y, z, r.mono fun c r => ⟨(r ()).1, (r ()).2.1.size, (r ()).2.2⟩⟩

/-- **Two unchanging states of one law, and the clocks tell them apart.** There are two clocks and a moment `T₁` such that this holds. Divide `T₁` into any number `r` of parts, and take any number `q ≥ r` of moments. One motion `D` leaves both states unchanged, up to `2 / √(q + 1)`. A certain joint reading of the two clocks has the probability `1 / (q + 1)` in the first state, as each moment has, and it goes to zero in the second one. -/
def Differ {b : ℝ} (hb : 1 / 2 < b) (u : Bool → ℝ → Waves) (H γ : ℝ → ℝ → ℝ) : Prop :=
  ∃ ρ : Fin 2 → ℝ, (∀ j, 0 < ρ j) ∧ ∃ T₁, 0 < T₁ ∧ ∀ r q : ℕ, 0 < r → r ≤ q → ∃ δ P, 0 < δ ∧ 0 < P ∧ ∀ η : ℝ, 0 < η → ∀ᶠ K : ℕ in atTop, ∃ (n N : ℝ → ℕ) (Λ : ℝ → ℝ), Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧ Tendsto Λ atTop atTop ∧ ∀ᶠ c in atTop,
    let D := motion hb K P (N c) (Λ c) ρ (T₁ / r) (n c) c
    let Ψ := fun k => still D q (beside (ready K) (unit (u k) c))
    (∀ k, ‖D (Ψ k) - Ψ k‖ ≤ 2 / √(q + 1) ∧ |‖Ψ k‖ ^ 2 - 1| ≤ η) ∧ |chance (near K P (fun j => proper H γ (ρ j) T₁) δ) (Ψ true) - 1 / (q + 1)| ≤ η ∧ chance (near K P (fun j => proper H γ (ρ j) T₁) δ) (Ψ false) ≤ η

theorem still_differ {u : Bool → ℝ → Waves} {M : Bool → Bool → Bool → ℝ → ℂ} {E : Bool → ℝ} {H γ : Bool → ℝ → ℝ → ℝ} (g : ∀ k, Known (u k) (M k) (E k) (H k) (γ k)) (no : ¬ ∃ θ : ℝ → ℝ, ∀ ρ, 0 < ρ → ∀ T, 0 ≤ T → proper (H false) (γ false) ρ (θ T) = proper (H true) (γ true) ρ T) {b : ℝ} (hb : 1 / 2 < b) :
    Differ hb u (H true) (γ true) := by
  obtain ⟨ρ, ρ0, T₁, t₁, δ, δ0, apart⟩ := two_clocks (g true).smooth (g false).smooth no
  have T0 : 0 < T₁ := t₁.lt_of_ne fun e => by
    obtain ⟨j, hj⟩ := apart 0 le_rfl
    rw [← e, proper_start, proper_start, sub_zero, abs_zero] at hj
    linarith
  refine ⟨ρ, ρ0, T₁, T0, fun r q r0 rq => ?_⟩
  have r1 : (r : ℝ) ≠ 0 := by positivity
  have h0 : 0 < T₁ / r := by positivity
  let d := fun i : Fin (q + 1) => if (i : ℕ) = r then δ else |proper (H true) (γ true) (ρ 0) T₁ - proper (H true) (γ true) (ρ 0) (T₁ / r * (i : ℕ))| / 3
  have d0 : ∀ i, 0 < d i := fun i => by
    show 0 < ite _ _ _
    split_ifs with e
    · exact δ0
    · refine div_pos (abs_pos.mpr (sub_ne_zero.mpr fun h => e ?_)) (by norm_num)
      have a := (proper_up ((g true).smooth (ρ0 0))).injective h
      have a' : (r : ℝ) = (i : ℕ) := by
        rw [div_mul_eq_mul_div, eq_div_iff r1] at a
        exact mul_left_cancel₀ T0.ne' a
      exact_mod_cast a'.symm
  obtain ⟨δ', p, le⟩ : ∃ δ', 0 < δ' ∧ ∀ i, δ' ≤ d i := ⟨Finset.univ.inf' Finset.univ_nonempty d, (Finset.lt_inf'_iff _).mpr fun i _ => d0 i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  have small : δ' ≤ δ := by
    have := le ⟨r, by omega⟩
    simpa [d] using this
  obtain ⟨P, P0, main⟩ := timeless g hb ρ0 h0 0 q p
  refine ⟨δ', P, p, P0, fun η η0 => (main η η0).mono fun K main => ?_⟩
  obtain ⟨n, N, Λ, x, y, z, main⟩ := main
  refine ⟨n, N, Λ, x, y, z, main.mono fun c main => ⟨fun k => ⟨(main k).1, (main k).2.1.size⟩, ?_, ?_⟩⟩
  · have there := (main true).2.1.each ⟨r, by omega⟩ fun i hi => ⟨0, ?_⟩
    · have v : ‖(((√(q + 1))⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / (q + 1) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by positivity), one_div]
      rw [v] at there
      simpa only [div_mul_cancel₀ T₁ r1] using there
    · have ne : (i : ℕ) ≠ r := fun e => hi (Fin.ext e)
      have := le i
      simp only [d, if_neg ne] at this
      have pos := d0 i
      simp only [d, if_neg ne] at pos
      show 2 * δ' < |proper (H true) (γ true) (ρ 0) (T₁ / r * r) - _|
      rw [div_mul_cancel₀ T₁ r1]
      linarith
  · refine (main false).2.1.never _ fun i => ?_
    obtain ⟨j, hj⟩ := apart (T₁ / r * (i : ℕ)) (by positivity)
    exact ⟨j, by linarith⟩

/-- **Two different spacetimes with both polarizations**: the same law, two unchanging states, different relations between the clocks. -/
theorem differ_turned {α ν α' ν' : ℝ} (α0 : 0 < α) (ν0 : 0 < ν) (α0' : 0 < α') (ν0' : 0 < ν') (ne : (α, ν) ≠ (α', ν')) {b : ℝ} (hb : 1 / 2 < b) : Differ hb (fun k => if k then states α ν else states α' ν') (Entire.height α ν) fun τ ρ => Tempo.tempo α ν ρ τ :=
  still_differ (M := fun k => if k then Rated.axial α ν else Rated.axial α' ν') (E := fun k => if k then Priced.worth α ν else Priced.worth α' ν')
    (H := fun k => if k then Entire.height α ν else Entire.height α' ν') (γ := fun k => if k then fun τ ρ => Tempo.tempo α ν ρ τ else fun τ ρ => Tempo.tempo α' ν' ρ τ)
    (fun k => by cases k; exacts [turned_known α0' ν0', turned_known α0 ν0]) (fun ⟨θ, h⟩ => ne (by obtain ⟨a, b, -⟩ := relations_fix α0 ν0 α0' ν0' h; rw [a, b])) hb

/-- **Two different spacetimes with any numbers of pulses**: the same law, two unchanging states, different relations between the clocks. -/
theorem differ_pulses {Q Q' : List (ℂ × ℝ)} {ξ ξ' : ℝ} (ξ0 : 0 < ξ) (hQ : ∀ p ∈ Q, ξ ≤ p.1.re ∧ 0 ≤ p.2) (ξ0' : 0 < ξ') (hQ' : ∀ p ∈ Q', ξ' ≤ p.1.re ∧ 0 ≤ p.2) (ne : Curvature.metric (tall Q) (quick Q) ≠ Curvature.metric (tall Q') (quick Q')) {b : ℝ} (hb : 1 / 2 < b) : Differ hb (fun k => if k then train Q else train Q') (tall Q) (quick Q) :=
  still_differ (M := fun k => if k then Firm.shaped (Fleet.tones Q) else Firm.shaped (Fleet.tones Q')) (E := fun k => if k then Fleet.energy Q else Fleet.energy Q')
    (H := fun k => if k then tall Q else tall Q') (γ := fun k => if k then quick Q else quick Q')
    (fun k => by cases k; exacts [train_known ξ0' hQ', train_known ξ0 hQ]) (fun ⟨_, h⟩ => ne (pulses_fix (positive ξ0 hQ) (positive ξ0' hQ') h).1.symm) hb

#print axioms run_add
#print axioms run_smul
#print axioms law_keeps
#print axioms powers_keep
#print axioms walk_succ
#print axioms steps_walk
#print axioms onward_norm
#print axioms onward_sub
#print axioms onward_hands
#print axioms law_evolve
#print axioms still_stays
#print axioms even_total
#print axioms motion_keeps
#print axioms motion_near
#print axioms timeless
#print axioms timeless_turned
#print axioms timeless_pulses
#print axioms still_differ
#print axioms differ_turned
#print axioms differ_pulses
end Stationary
