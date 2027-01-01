import Torn

/- **No operator has the mean values of a sharply cut average.** This holds for closed operators and for all linear maps, however few states one asks about. -/
namespace Unowned
open Glide Evolve Faithful Metric Torn
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

variable {f : ℝ → ℝ}

/-- **No closed operator.** Suppose the squares of the lengths of `B u` are the mean values of the average over `f`. Then there are states `ψ n` that go to zero while `B (ψ n)` goes to something else. So `B` cannot be continued to a closed operator, and there is no square root of the averaged geometry. -/
theorem no_closed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (fi : Integrable f) (f0 : ∀ t, 0 ≤ f t) {p q : ℝ} (pq : p < q) (fz : ∀ t ∈ Ioo p q, f t = 0) (some : 0 < ∫ t, f t) (a : Bool) (R : ℝ)
    (B : Deep (1 / 2) →ₗ[ℂ] H) (h : ∀ u : Deep (1 / 2), u.1 ∈ Deep R → ‖B u‖ ^ 2 = share f a u) :
    ∃ ψ : ℕ → Deep (1 / 2), (∀ n, (ψ n).1 ∈ Deep R) ∧ Tendsto (fun n => ‖(ψ n).1‖) atTop (𝓝 0) ∧ ∃ y ≠ 0, Tendsto (fun n => B (ψ n)) atTop (𝓝 y) := by
  obtain ⟨ψ, deep, small, settle, lim⟩ := torn fi f0 pq fz some a R
  have cau : CauchySeq fun n => B (ψ n) := by
    refine Metric.cauchySeq_iff.mpr fun ε e0 => ?_
    obtain ⟨N, hN⟩ := settle (ε ^ 2) (by positivity)
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    refine lt_of_pow_lt_pow_left₀ 2 e0.le ?_
    rw [h _ ((Deep R).sub_mem (deep n) (deep m))]
    exact hN n hn m hm
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete cau
  refine ⟨ψ, deep, small, y, fun y0 => ?_, hy⟩
  have t := (hy.norm.pow 2)
  simp only [h _ (deep _)] at t
  have e := tendsto_nhds_unique t lim
  rw [y0, norm_zero] at e
  have : 0 < 8 / 3 * ∫ t, f t := by positivity
  rw [← e] at this
  norm_num at this

/-- **No operator.** There is no linear map `T` from states to the Hilbert space whose mean values are those of the average over `f`, not even if one asks only about states whose high energies are damped as much as one likes. -/
theorem no_operator (fi : Integrable f) (f0 : ∀ t, 0 ≤ f t) {p q : ℝ} (pq : p < q) (fz : ∀ t ∈ Ioo p q, f t = 0) (some : 0 < ∫ t, f t) (a : Bool) (R : ℝ)
    (T : Deep (1 / 2) →ₗ[ℂ] Space) : ¬∀ u : Deep (1 / 2), u.1 ∈ Deep R → ⟪into u.1, T u⟫_ℂ = share f a u := fun h => by
  let b : Deep (1 / 2) → Deep (1 / 2) → ℂ := fun u v => ⟪into u.1, T v⟫_ℂ
  have add1 : ∀ u u' v, b (u + u') v = b u v + b u' v := fun u u' v => by
    show ⟪into (u.1 + u'.1), T v⟫_ℂ = _
    rw [map_add, inner_add_left]
  have add2 : ∀ u v v', b u (v + v') = b u v + b u v' := fun u v v' => by
    show ⟪into u.1, T (v + v')⟫_ℂ = _
    rw [map_add, inner_add_right]
  have mul1 : ∀ (k : ℂ) u v, b (k • u) v = conj k * b u v := fun k u v => by
    show ⟪into (k • u.1), T v⟫_ℂ = _
    rw [map_smul, inner_smul_left]
  have mul2 : ∀ (k : ℂ) u v, b u (k • v) = k * b u v := fun k u v => by
    show ⟪into u.1, T (k • v)⟫_ℂ = _
    rw [map_smul, inner_smul_right]
  have real : ∀ u : Deep (1 / 2), u.1 ∈ Deep R → (b u u).im = 0 ∧ (b u u).re = share f a u := fun u hu => by
    show (⟪into u.1, T u⟫_ℂ).im = 0 ∧ (⟪into u.1, T u⟫_ℂ).re = _
    rw [h u hu]
    exact ⟨Complex.ofReal_im _, Complex.ofReal_re _⟩
  have sym : ∀ u v : Deep (1 / 2), u.1 ∈ Deep R → v.1 ∈ Deep R → (b u v).re = (b v u).re := fun u v hu hv => by
    have r := (real (u + Complex.I • v) ((Deep R).add_mem hu ((Deep R).smul_mem _ hv))).1
    rw [add1, add2, add2, mul1, mul1, mul2, mul2] at r
    have r1 := (real u hu).1
    have r2 := (real v hv).1
    simp at r
    linarith
  obtain ⟨ψ, deep, small, settle, lim⟩ := torn fi f0 pq fz some a R
  have pos : 0 < 8 / 3 * ∫ t, f t := by positivity
  obtain ⟨N, hN⟩ := settle (4 / 3 * ∫ t, f t) (by positivity)
  have cross : Tendsto (fun m => (b (ψ m) (ψ N)).re) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m => ‖(ψ m).1‖ * ‖T (ψ N)‖) (fun m => ?_) (by simpa using small.mul_const ‖T (ψ N)‖)
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [into.norm_map]
  have open' : ∀ m, share f a (ψ N - ψ m) = share f a (ψ N) - 2 * (b (ψ m) (ψ N)).re + share f a (ψ m) := fun m => by
    have s : ψ N - ψ m = ψ N + (-1 : ℂ) • ψ m := by rw [neg_one_smul, sub_eq_add_neg]
    rw [← (real _ ((Deep R).sub_mem (deep N) (deep m))).2, ← (real _ (deep N)).2, ← (real _ (deep m)).2, s, add1, add2, add2, mul1, mul1, mul2, mul2]
    have := sym _ _ (deep N) (deep m)
    simp
    linarith
  have t := ((cross.const_mul 2).const_sub (share f a (ψ N))).add lim
  rw [mul_zero, sub_zero] at t
  have le : share f a (ψ N) + 8 / 3 * ∫ t, f t ≤ 4 / 3 * ∫ t, f t := by
    refine le_of_tendsto t (eventually_atTop.mpr ⟨N, fun m hm => ?_⟩)
    rw [← open' m]
    exact (hN N le_rfl m hm).le
  linarith [share_nonneg f0 a (ψ N)]

#print axioms no_closed
#print axioms no_operator
end Unowned
