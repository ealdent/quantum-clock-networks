import Histories
import Whether
import Mathlib.Topology.Instances.AddCircle.Defs

/- **It does not matter whether the universe changes.** Let there be an outside time, and let the universe change in it in any way. Its law may change as well. Its energies may be continuous, and there may be infinitely many. Then there is a universe that does not change at all and gives the same answer to every question inside. The hands of the clocks are still hands in it, with the same agreement. So if the clocks of any universe agree well enough in pairs, the unchanging one is an equal sum of moments, and there is a time in it that needs no outside time. -/
namespace Anyhow
open scoped InnerProductSpace ComplexConjugate
open Overall Histories Accord Instants OneTime ContinuousLinearMap

variable {G : Type*} [AddCommGroup G] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*}

section movement
variable (U : G → V ≃ₗᵢ[ℂ] V)

/-- The law of the universe takes the state at the outside time `s` to the state at the outside time `t`. It may be a different one for each pair of times. -/
noncomputable def law (t s : G) : V →L[ℂ] V := ((U s).symm.trans (U t)).toContinuousLinearEquiv

omit [AddCommGroup G] in
theorem law_apply (t s : G) (v : V) : law U t s v = U t ((U s).symm v) := rfl

theorem law_small (s : G) : ∀ t, ‖law U t (t - s)‖ ≤ 1 := fun t =>
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [law_apply, one_mul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

/-- The movement of the new universe. A history is moved on by `s`, and the law of the old universe takes each of its states along. -/
noncomputable def shift (s : G) : World G V →L[ℂ] World G V := push s fun t => law U t (t - s)

theorem shift_as (s : G) {f : G → V} (hf : Held f) : shift U s (as f) = as fun t => U t ((U (t - s)).symm (f (t - s))) :=
  push_as ⟨1, law_small U s⟩ hf s

theorem shift_held (s : G) {f : G → V} (hf : Held f) : Held fun t => U t ((U (t - s)).symm (f (t - s))) :=
  Held.pushed ⟨1, law_small U s⟩ hf s

theorem shift_add (s r : G) : shift U (s + r) = shift U s * shift U r := agree fun f hf => by
  rw [ContinuousLinearMap.mul_apply, shift_as U r hf, shift_as U s (shift_held U r hf), shift_as U _ hf]
  simp only [LinearIsometryEquiv.symm_apply_apply, sub_sub]

theorem shift_zero : shift U 0 = 1 := agree fun f hf => by
  rw [shift_as U 0 hf]
  simp

theorem shift_norm (s : G) (x : World G V) : ‖shift U s x‖ = ‖x‖ := by
  have le : ∀ (r : G) (y : World G V), ‖shift U r y‖ ≤ ‖y‖ := fun r y => by
    simpa using (shift U r).le_of_opNorm_le (push_small (law_small U r) r) y
  refine le_antisymm (le s x) ?_
  have := le (-s) (shift U s x)
  rwa [← ContinuousLinearMap.mul_apply, ← shift_add, neg_add_cancel, shift_zero, ContinuousLinearMap.one_apply] at this

/-- The movement of the new universe keeps lengths and can be undone. -/
noncomputable def go (s : G) : World G V ≃ₗᵢ[ℂ] World G V where
  toFun := shift U s
  invFun := shift U (-s)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by rw [← ContinuousLinearMap.mul_apply, ← shift_add, neg_add_cancel, shift_zero, ContinuousLinearMap.one_apply]
  right_inv x := by rw [← ContinuousLinearMap.mul_apply, ← shift_add, add_neg_cancel, shift_zero, ContinuousLinearMap.one_apply]
  norm_map' := shift_norm U s

theorem go_as (s : G) {f : G → V} (hf : Held f) : go U s (as f) = as fun t => U t ((U (t - s)).symm (f (t - s))) := shift_as U s hf

/-- To move by `r` and then by `s` is to move by `s + r`. This law is the same at all times, also if the law of the old universe is not. -/
theorem go_add (s r : G) (x : World G V) : go U (s + r) x = go U s (go U r x) := DFunLike.congr_fun (shift_add U s r) x

/-- The universe `V` that is in the state `U t Φ` at the outside time `t`, as one state: its history. -/
noncomputable def still (Φ : V) : World G V := as fun t => U t Φ

omit [AddCommGroup G] in
theorem history_held (Φ : V) : Held fun t => U t Φ := ⟨‖Φ‖, fun _ => (LinearIsometryEquiv.norm_map _ _).le⟩

theorem still_norm (Φ : V) : ‖still U Φ‖ = ‖Φ‖ := as_norm fun _ => LinearIsometryEquiv.norm_map _ _

/-- **The history does not change at all.** -/
theorem go_still (s : G) (Φ : V) : go U s (still U Φ) = still U Φ := by
  rw [still, go_as U s (history_held U Φ)]
  simp only [LinearIsometryEquiv.symm_apply_apply]

end movement

variable {U : G → V ≃ₗᵢ[ℂ] V}

variable [CompleteSpace V]

/-- **What turns in the old universe turns in the new one**, in the same way. -/
theorem go_thing {χ : G → ℂ} (hχ : ∀ s t, χ (s + t) = χ s * χ t) {B : V →L[ℂ] V} (hB : ∀ t v, B (U t v) = χ t • U t (B v)) (s : G) (x : World G V) : thing G B (go U s x) = χ s • go U s (thing G B x) := by
  refine every (p := fun x => thing G B (go U s x) = χ s • go U s (thing G B x)) (isClosed_eq ((thing G B).continuous.comp (go U s).continuous) (((go U s).continuous.comp (thing G B).continuous).const_smul _)) (fun f hf => ?_) x
  have hBf : Held fun t => B (f t) := by simpa using (held_const (G := G) B).pushed hf 0
  have inv : ∀ t v, (U t).symm (B v) = χ t • B ((U t).symm v) := fun t v => by
    have := hB t ((U t).symm v)
    rw [LinearIsometryEquiv.apply_symm_apply] at this
    rw [this, map_smul, LinearIsometryEquiv.symm_apply_apply]
  beta_reduce
  rw [go_as U s hf, thing_as B (shift_held U s hf), thing_as B hf, go_as U s hBf, ← as_smul _ (shift_held U s hBf)]
  refine congrArg as (funext fun t => ?_)
  rw [hB, inv, map_smul, smul_smul, ← hχ, add_sub_cancel]

/-- **What anything shows in the unchanging universe** is the average over the outside times of what it shows in the universe that changes. -/
theorem shows (B : V →L[ℂ] V) (Φ : V) : ⟪still U Φ, thing G B (still U Φ)⟫_ℂ = overall fun t => ⟪U t Φ, B (U t Φ)⟫_ℂ :=
  thing_shows B (history_held U Φ) (history_held U Φ)

/-- A question that can be asked inside. It makes no difference whether it is asked before or after the universe has moved on. -/
def Inside (U : G → V ≃ₗᵢ[ℂ] V) (X : V →L[ℂ] V) : Prop := ∀ t v, X (U t v) = U t (X v)

omit [AddCommGroup G] [CompleteSpace V] in
theorem Inside.fixed {X : V →L[ℂ] V} (h : Inside U X) (t : G) (Φ : V) : ⟪U t Φ, X (U t Φ)⟫_ℂ = ⟪Φ, X Φ⟫_ℂ := by
  rw [h, LinearIsometryEquiv.inner_map_map]

/-- **Every question inside has the same answer**, whatever the outside time is. -/
theorem same {X : V →L[ℂ] V} (h : Inside U X) (Φ : V) (t : G) : ⟪still U Φ, thing G X (still U Φ)⟫_ℂ = ⟪U t Φ, X (U t Φ)⟫_ℂ := by
  rw [shows, h.fixed]
  simp only [h.fixed, overall_const]

/-- **And only questions inside.** Suppose that the unchanging universe always gives the answer that the changing one gives, for every state and every outside time. Then the question can be asked inside. (The outside time is counted from a time `0` at which nothing has happened yet.) -/
theorem exactly (zero : ∀ v, U 0 v = v) (X : V →L[ℂ] V) : (∀ Φ t, ⟪still U Φ, thing G X (still U Φ)⟫_ℂ = ⟪U t Φ, X (U t Φ)⟫_ℂ) ↔ Inside U X := by
  refine ⟨fun h t v => ?_, fun h Φ t => same h Φ t⟩
  have e : ∀ Φ, ⟪((U t).symm.toContinuousLinearEquiv : V →L[ℂ] V).comp (X.comp ((U t).toContinuousLinearEquiv : V →L[ℂ] V)) Φ, Φ⟫_ℂ = ⟪X Φ, Φ⟫_ℂ := fun Φ => by
    have := (h Φ t).symm.trans (h Φ 0)
    rw [zero, ← inner_conj_symm, ← inner_conj_symm Φ] at this
    have := (starRingEnd ℂ).injective this
    rw [← this]
    calc _ = ⟪(U t) ((U t).symm (X (U t Φ))), U t Φ⟫_ℂ := (LinearIsometryEquiv.inner_map_map (U t) _ _).symm
      _ = _ := by rw [LinearIsometryEquiv.apply_symm_apply]
  have := congrArg (U t) (DFunLike.congr_fun (ext_inner_map _ _ |>.mp e) v)
  simpa using this

/-- **What does turn in the outside time shows nothing in the unchanging universe.** This is all that is lost: where a single hand points, compared with nothing else. -/
theorem lost {χ : G → ℂ} (hχ : ∀ s t, χ (s + t) = χ s * χ t) {s : G} (hs : χ s ≠ 1) {B : V →L[ℂ] V} (hB : ∀ t v, B (U t v) = χ t • U t (B v)) (Φ : V) :
    ⟪still U Φ, thing G B (still U Φ)⟫_ℂ = 0 ∧ ∀ t, ⟪U t Φ, B (U t Φ)⟫_ℂ = χ t * ⟪Φ, B Φ⟫_ℂ := by
  have e : ∀ t, ⟪U t Φ, B (U t Φ)⟫_ℂ = χ t * ⟪Φ, B Φ⟫_ℂ := fun t => by rw [hB, inner_smul_right, LinearIsometryEquiv.inner_map_map]
  refine ⟨?_, e⟩
  rw [shows]
  refine overall_turning (s := s) ((history_held U Φ).inner ?_) hs fun t => ?_
  · simpa using (held_const (G := G) B).pushed (history_held U Φ) 0
  · rw [e, e, add_comm, hχ, mul_assoc]

section clocks
variable [Fintype ι] {a : ι → V →L[ℂ] V} {χ : G → ℂ} {ω : ℝ} {Φ : V}

/-- Clocks in a universe that may change. Nothing is said about its energies or about its law, except that the hands turn by `χ t` up to the outside time `t`. -/
structure Clocks (U : G → V ≃ₗᵢ[ℂ] V) (a : ι → V →L[ℂ] V) (χ : G → ℂ) (Φ : V) : Prop where
  one : ‖Φ‖ = 1
  small : ∀ i, ‖a i‖ ≤ 1
  separate : Separate a
  ticks : ∀ t i v, a i (U t v) = χ t • U t (a i v)

theorem mean_thing (a : ι → V →L[ℂ] V) : mean (fun i => thing G (a i)) = thing G (mean a) := by
  rw [mean, mean, map_smul, map_sum]

/-- **The clocks agree as well as before**, at whatever outside time. -/
theorem accord_same (size : ∀ t, ‖χ t‖ = 1) (ticks : ∀ t i v, a i (U t v) = χ t • U t (a i v)) (t : G) : accord (fun i => thing G (a i)) (still U Φ) = accord a Φ ∧ accord a (U t Φ) = accord a Φ := by
  have e : ∀ t, ‖mean a (U t Φ)‖ = ‖mean a Φ‖ := fun t => by
    have : mean a (U t Φ) = χ t • U t (mean a Φ) := by
      simp only [mean_apply, ticks, map_smul, map_sum, ← Finset.smul_sum]
      rw [smul_comm]
    rw [this, norm_smul, size, one_mul, LinearIsometryEquiv.norm_map]
  rw [← mean_sq, ← mean_sq, ← mean_sq, mean_thing, still, thing_as _ (history_held U Φ), as_norm e, e]
  exact ⟨rfl, rfl⟩

omit [Fintype ι] in
/-- **The history is a universe without change**, and the clocks are clocks in it. -/
theorem Clocks.timeless (h : Clocks U a χ Φ) (add : ∀ s t, χ (s + t) = χ s * χ t) (φ : ℝ →+ G) (rate : ∀ t, χ (φ t) = turn (ω * t)) (runs : ω ≠ 0) :
    Timeless (fun t => (go U (φ t)).toLinearIsometry) (fun i => thing G (a i)) ω (still U Φ) where
  one := (still_norm U Φ).trans h.one
  rest t := ⟨1, by rw [one_smul]; exact go_still U (φ t) Φ⟩
  small i := (thing_norm (a i)).trans_le (h.small i)
  separate i j hij := by
    have := congrArg (thing G) (h.separate i j hij)
    rwa [map_mul, map_mul, ← ContinuousLinearMap.star_eq_adjoint, map_star] at this
  ticks t i v := (go_thing add (fun s v => h.ticks s i v) (φ t) v).trans (by rw [rate]; rfl)
  runs := runs

theorem thing_pow (M : V →L[ℂ] V) (l : ℕ) {f : G → V} (hf : Held f) : (thing G M ^ l) (as f) = as fun t => (M ^ l) (f t) := by
  rw [← map_pow, thing_as _ hf]

omit [Fintype ι] in
/-- A moment of the history is the history of the moments. -/
theorem instant_as (M : V →L[ℂ] V) {f : G → V} (hf : Held f) {c : ℕ → ℝ} (hc : ∀ l t, ‖(M ^ l) (f t)‖ = c l) (K : ℕ) (z : ℂ) : instant (thing G M) (as f) K z = as fun t => instant M (f t) K z := by
  have held : ∀ l, Held fun t => (M ^ l) (f t) := fun l => ⟨c l, fun t => (hc l t).le⟩
  have r : ∀ l, rung (thing G M) (as f) l = as fun t => rung M (f t) l := fun l => by
    simp only [rung]
    rw [thing_pow M l hf, as_norm (hc l), ← as_smul _ (held l)]
    simp only [hc]
  have hr : ∀ l, Held fun t => rung M (f t) l := fun l => by
    simp only [rung, hc]
    exact (held l).smul _
  have hr' : ∀ l, Held fun t => conj z ^ l • rung M (f t) l := fun l => (hr l).smul _
  have hs : Held fun t => ∑ l ∈ Finset.range K, conj z ^ l • rung M (f t) l := by
    choose C hC using hr'
    exact ⟨∑ l ∈ Finset.range K, C l, fun t => norm_sum_le_of_le _ fun l _ => hC l t⟩
  simp only [instant]
  rw [as_smul _ hs, as_sum _ hr']
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [r, as_smul _ (hr l)]

/-- **What the moments are.** The moment `θ` of the unchanging universe is the history of that part of the changing universe in which the clocks show `θ`. -/
theorem moment_as (size : ∀ t, ‖χ t‖ = 1) (ticks : ∀ t i v, a i (U t v) = χ t • U t (a i v)) (K : ℕ) (θ : ℝ) : moment (fun i => thing G (a i)) (still U Φ) K θ = as fun t => moment a (U t Φ) K θ := by
  have m : ∀ t v, mean a (U t v) = χ t • U t (mean a v) := fun t v => by
    simp only [mean_apply, ticks, map_smul, map_sum, ← Finset.smul_sum]
    rw [smul_comm]
  have p : ∀ (l : ℕ) t v, (mean a ^ l) (U t v) = χ t ^ l • U t ((mean a ^ l) v) := fun l t => by
    induction l with
    | zero => simp
    | succ l ih => exact fun v => by rw [pow_succ, ContinuousLinearMap.mul_apply, m, map_smul, ih, smul_smul, ← pow_succ', ContinuousLinearMap.mul_apply]
  rw [moment, mean_thing]
  exact instant_as (mean a) (history_held U Φ) (c := fun l => ‖(mean a ^ l) Φ‖) (fun l t => by rw [p, norm_smul, norm_pow, size, one_pow, one_mul, LinearIsometryEquiv.norm_map]) K (turn θ)

/-- **What is shown when the clocks show `θ`.** At the moment `θ` of the unchanging universe, a thing `B` shows the average, over the outside times, of what it shows in the changing universe in the part in which the clocks show `θ`. -/
theorem moment_shows (size : ∀ t, ‖χ t‖ = 1) (ticks : ∀ t i v, a i (U t v) = χ t • U t (a i v)) (K : ℕ) (θ : ℝ) (B : V →L[ℂ] V) :
    ⟪moment (fun i => thing G (a i)) (still U Φ) K θ, thing G B (moment (fun i => thing G (a i)) (still U Φ) K θ)⟫_ℂ = overall fun t => ⟪moment a (U t Φ) K θ, B (moment a (U t Φ) K θ)⟫_ℂ := by
  have m : ∀ t v, mean a (U t v) = χ t • U t (mean a v) := fun t v => by
    simp only [mean_apply, ticks, map_smul, map_sum, ← Finset.smul_sum]
    rw [smul_comm]
  have held : Held fun t => moment a (U t Φ) K θ := by
    have e : ∀ t (l : ℕ), ‖rung (mean a) (U t Φ) l‖ ≤ 1 := fun t l => by
      rw [rung, norm_smul, Complex.norm_real, norm_inv, norm_norm]
      exact inv_mul_le_one
    refine ⟨‖(((√K)⁻¹ : ℝ) : ℂ)‖ * ∑ l ∈ Finset.range K, 1, fun t => ?_⟩
    change ‖instant (mean a) (U t Φ) K (turn θ)‖ ≤ _
    rw [instant, norm_smul]
    refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun l _ => ?_) (norm_nonneg _)
    rw [norm_smul, norm_pow, Complex.norm_conj, turn_norm, one_pow, one_mul]
    exact e t l
  rw [moment_as size ticks]
  exact thing_shows B held held

/-- **The general theorem.** Take a universe with an outside time, and let it change in it in any way. The outside times can be all numbers, or a circle, or have several directions. The clocks agree in pairs with `c`, and `c` is more than `(K - 1) / N` for `N` clocks. Then its history `still U Φ` is a state of a universe with these properties.

* It does not change at all.
* Every question inside has the same answer as in the changing universe, at whatever outside time it is asked there.
* It is exactly an equal sum of `K` moments that can be told apart perfectly.
* Its own movement takes each moment to the next, and at the moment `θ` the clocks point at `θ`.
* The moment `θ` is the history of the part of the changing universe in which the clocks show `θ`. -/
theorem Clocks.emerges (h : Clocks U a χ Φ) (add : ∀ s t, χ (s + t) = χ s * χ t) (size : ∀ t, ‖χ t‖ = 1) (φ : ℝ →+ G) (rate : ∀ t, χ (φ t) = turn (ω * t)) (runs : ω ≠ 0) {K : ℕ} (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Φ) :
    (∀ s, go U s (still U Φ) = still U Φ) ∧
      (∀ X, Inside U X → ∀ t, ⟪still U Φ, thing G X (still U Φ)⟫_ℂ = ⟪U t Φ, X (U t Φ)⟫_ℂ) ∧
      Orthonormal ℂ (fun k : Fin K => moment (fun i => thing G (a i)) (still U Φ) K (2 * Real.pi * (k : ℕ) / K)) ∧
      still U Φ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment (fun i => thing G (a i)) (still U Φ) K (2 * Real.pi * (k : ℕ) / K) ∧
      (∀ t θ, go U (φ t) (moment (fun i => thing G (a i)) (still U Φ) K θ) = moment (fun i => thing G (a i)) (still U Φ) K (θ + ω * t)) ∧
      (∃ s : ℝ, (1 - 1 / K) * √(accord a Φ - (K - 1) / Fintype.card ι) ≤ s ∧ ∀ θ, ⟪moment (fun i => thing G (a i)) (still U Φ) K θ, mean (fun i => thing G (a i)) (moment (fun i => thing G (a i)) (still U Φ) K θ)⟫_ℂ = s * turn θ) ∧
      ∀ θ, moment (fun i => thing G (a i)) (still U Φ) K θ = as fun t => moment a (U t Φ) K θ := by
  have c : accord (fun i => thing G (a i)) (still U Φ) = accord a Φ := (accord_same size h.ticks 0).1
  have T := h.timeless add φ rate runs
  obtain ⟨e1, e2, -, e4⟩ := T.emerges hK (by rwa [c])
  rw [c] at e4
  refine ⟨fun s => go_still U s Φ, fun X hX t => same hX Φ t, e1, e2, fun t θ => ?_, e4, moment_as size h.ticks K⟩
  have := follows (U := ((go U (φ t)).toLinearIsometry).toContinuousLinearMap) (p := 1) (turn_norm (ω * t)) (fun v => T.mean_ticks t v) (by rw [one_smul]; exact go_still U (φ t) Φ) K (turn θ)
  rw [one_smul] at this
  rwa [← turn_add] at this

end clocks

section real
variable [Fintype ι] {a : ι → V →L[ℂ] V} {ω : ℝ} {Φ : V}

theorem turn_split (ω s t : ℝ) : turn (ω * (s + t)) = turn (ω * s) * turn (ω * t) := by
  rw [mul_add, turn_add, mul_comm]

/-- **Any universe, changing or not.** `U t` takes the state `Φ` to the state at the outside time `t`. The law may be another one at each time, and nothing is said about the energies. The hands of the clocks turn at the rate `ω`. If the pairs of clocks agree with more than `(K - 1) / N` in this universe, then its history is a state of a universe that does not change at all, that gives the same answer to every question inside, and that is an equal sum of `K` moments with a movement from each to the next. -/
theorem always {U : ℝ → V ≃ₗᵢ[ℂ] V} (h : Clocks U a (fun t => turn (ω * t)) Φ) (runs : ω ≠ 0) {K : ℕ} (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Φ) :
    (∀ s, go U s (still U Φ) = still U Φ) ∧
      (∀ X, Inside U X → ∀ t, ⟪still U Φ, thing ℝ X (still U Φ)⟫_ℂ = ⟪U t Φ, X (U t Φ)⟫_ℂ) ∧
      Orthonormal ℂ (fun k : Fin K => moment (fun i => thing ℝ (a i)) (still U Φ) K (2 * Real.pi * (k : ℕ) / K)) ∧
      still U Φ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment (fun i => thing ℝ (a i)) (still U Φ) K (2 * Real.pi * (k : ℕ) / K) ∧
      (∀ t θ, go U t (moment (fun i => thing ℝ (a i)) (still U Φ) K θ) = moment (fun i => thing ℝ (a i)) (still U Φ) K (θ + ω * t)) ∧
      (∃ s : ℝ, (1 - 1 / K) * √(accord a Φ - (K - 1) / Fintype.card ι) ≤ s ∧ ∀ θ, ⟪moment (fun i => thing ℝ (a i)) (still U Φ) K θ, mean (fun i => thing ℝ (a i)) (moment (fun i => thing ℝ (a i)) (still U Φ) K θ)⟫_ℂ = s * turn θ) ∧
      ∀ θ, moment (fun i => thing ℝ (a i)) (still U Φ) K θ = as fun t => moment a (U t Φ) K θ :=
  h.emerges (turn_split ω) (fun _ => turn_norm _) (AddMonoidHom.id ℝ) (fun _ => rfl) runs hK hc

/-! ### Only what has been seen -/

variable {T : ℝ} [Fact (0 < T)]

/-- The time in the stretch from `0` to `T` that belongs to a place on the circle of length `T`. -/
noncomputable def when (g : AddCircle T) : ℝ := (AddCircle.equivIco T 0 g : ℝ)

theorem when_coe (g : AddCircle T) : ((when g : ℝ) : AddCircle T) = g := (AddCircle.equivIco T 0).symm_apply_apply g

theorem when_mem (g : AddCircle T) : 0 ≤ when g ∧ when g < T := by
  have := (AddCircle.equivIco T 0 g).2
  exact ⟨this.1, this.2.trans_eq (zero_add T)⟩

theorem when_of {t : ℝ} (h0 : 0 ≤ t) (hT : t < T) : when (t : AddCircle T) = t := by
  have := (AddCircle.equivIco T 0).apply_symm_apply ⟨t, h0, by rwa [zero_add]⟩
  exact congrArg Subtype.val this

omit [Fact (0 < T)] in
theorem wrap {n : ℤ} (hn : ω * T = 2 * Real.pi * n) {x y : ℝ} (h : (x : AddCircle T) = y) : turn (ω * x) = turn (ω * y) := by
  have : ((x - y : ℝ) : AddCircle T) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff T).mp this
  have e : ω * x = ω * y + (m * n : ℤ) * (2 * Real.pi) := by
    have : x = y + m * T := by rw [← zsmul_eq_mul, hm]; ring
    rw [this]
    push_cast
    linear_combination (m : ℝ) * hn
  rw [e, turn_add]
  have : turn ((m * n : ℤ) * (2 * Real.pi)) = 1 := by
    rw [turn, Complex.exp_eq_one_iff]
    exact ⟨m * n, by push_cast; ring⟩
  rw [this, one_mul]

/-- **Only a stretch of the history is needed.** The clocks have been seen from the outside time `0` to the outside time `T`, during which the hands went round a whole number of times. Nothing is said about what was before or what comes after. The universe may have begun at `0`, and it may end at `T`. The law may change during the stretch. Then this stretch is a state of a universe that does not change at all, and in which the clocks agree as well. Every question that was one inside during the stretch has the same answer. If the clocks agreed with more than `(K - 1) / N`, it is an equal sum of `K` moments with a movement from each to the next. -/
theorem seen {U : ℝ → V ≃ₗᵢ[ℂ] V} (one : ‖Φ‖ = 1) (small : ∀ i, ‖a i‖ ≤ 1) (separate : Separate a) (ticks : ∀ t, 0 ≤ t → t < T → ∀ i v, a i (U t v) = turn (ω * t) • U t (a i v)) (runs : ω ≠ 0) {n : ℤ} (hn : ω * T = 2 * Real.pi * n)
    {K : ℕ} (hK : K ≠ 0) (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Φ) :
    ∃ (Ψ : World (AddCircle T) V) (move : ℝ → World (AddCircle T) V →ₗᵢ[ℂ] World (AddCircle T) V),
      Ψ = as (fun g => U (when g) Φ) ∧ Timeless move (fun i => thing (AddCircle T) (a i)) ω Ψ ∧ (∀ t, move t Ψ = Ψ) ∧ accord (fun i => thing (AddCircle T) (a i)) Ψ = accord a Φ ∧
      (∀ X, (∀ t, 0 ≤ t → t < T → ∀ v, X (U t v) = U t (X v)) → ∀ t, 0 ≤ t → t < T → ⟪Ψ, thing (AddCircle T) X Ψ⟫_ℂ = ⟪U t Φ, X (U t Φ)⟫_ℂ) ∧
      Orthonormal ℂ (fun k : Fin K => moment (fun i => thing (AddCircle T) (a i)) Ψ K (2 * Real.pi * (k : ℕ) / K)) ∧
      Ψ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment (fun i => thing (AddCircle T) (a i)) Ψ K (2 * Real.pi * (k : ℕ) / K) ∧
      (∀ t θ, move t (moment (fun i => thing (AddCircle T) (a i)) Ψ K θ) = moment (fun i => thing (AddCircle T) (a i)) Ψ K (θ + ω * t)) ∧
      (∃ s : ℝ, (1 - 1 / K) * √(accord a Φ - (K - 1) / Fintype.card ι) ≤ s ∧ ∀ θ, ⟪moment (fun i => thing (AddCircle T) (a i)) Ψ K θ, mean (fun i => thing (AddCircle T) (a i)) (moment (fun i => thing (AddCircle T) (a i)) Ψ K θ)⟫_ℂ = s * turn θ) ∧
      ∀ θ, moment (fun i => thing (AddCircle T) (a i)) Ψ K θ = as fun g => moment a (U (when g) Φ) K θ := by
  set U' : AddCircle T → V ≃ₗᵢ[ℂ] V := fun g => U (when g) with hU
  set χ : AddCircle T → ℂ := fun g => turn (ω * when g) with hχ
  have h : Clocks U' a χ Φ := ⟨one, small, separate, fun g i v => ticks _ (when_mem g).1 (when_mem g).2 i v⟩
  have add : ∀ s t, χ (s + t) = χ s * χ t := fun s t => by
    simp only [hχ]
    rw [← turn_split]
    exact wrap hn (by rw [when_coe, AddCircle.coe_add, when_coe, when_coe])
  have rate : ∀ t, χ (QuotientAddGroup.mk' _ t) = turn (ω * t) := fun t => wrap hn (when_coe _)
  have size : ∀ g, ‖χ g‖ = 1 := fun _ => turn_norm _
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h.emerges add size (QuotientAddGroup.mk' _) rate runs hK hc
  refine ⟨still U' Φ, _, rfl, h.timeless add (QuotientAddGroup.mk' _) rate runs, fun t => e1 _, (accord_same size h.ticks 0).1, fun X hX t t0 tT => ?_, e3, e4, e5, e6, e7⟩
  have := e2 X (fun g v => hX _ (when_mem g).1 (when_mem g).2 v) t
  rwa [show U' (t : AddCircle T) = U t by rw [hU]; exact congrArg U (when_of t0 tT)] at this

end real

#print axioms law_apply
#print axioms law_small
#print axioms shift_as
#print axioms shift_held
#print axioms shift_add
#print axioms shift_zero
#print axioms shift_norm
#print axioms go_as
#print axioms go_add
#print axioms history_held
#print axioms still_norm
#print axioms go_still
#print axioms go_thing
#print axioms shows
#print axioms Inside.fixed
#print axioms same
#print axioms exactly
#print axioms lost
#print axioms mean_thing
#print axioms accord_same
#print axioms Clocks.timeless
#print axioms thing_pow
#print axioms instant_as
#print axioms moment_as
#print axioms moment_shows
#print axioms Clocks.emerges
#print axioms turn_split
#print axioms always
#print axioms when_coe
#print axioms when_mem
#print axioms when_of
#print axioms wrap
#print axioms seen
end Anyhow
