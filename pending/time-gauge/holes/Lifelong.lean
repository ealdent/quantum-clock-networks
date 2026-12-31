import Itself
import Leaving
import Outflow
import Mathlib.Analysis.Real.Pi.Bounds

/- **The hole as a clock for its whole life, in numbers.** `S` is the entropy of the hole at the beginning, `N` the number of quanta, `T` the life. The hand of the hole goes round once. Its error is a constant divided by `√S`, and so the number of moments is a constant times `√S`. -/
namespace Lifelong
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Ourtime Realclocks Emission ContinuousLinearMap

/-- **The emission never gets slower.** A hole starts with the energy `M` and loses `k / E²` in a unit of time, so its life is `T = M³ / (3k)` (`Outflow.falls`, `Outflow.cube`). Let the expected number of quanta outside be `N` times the share of the entropy `4πG E²` that is lost. Then it grows at each time at least at two thirds of the average rate `N / T`. -/
theorem rate {M k N T : ℝ} (hM : 0 < M) (hk : 0 < k) (hN : 0 ≤ N) (life : T = M ^ 3 / (3 * k)) (s t : ℝ) (s0 : 0 ≤ s) (st : s ≤ t) (tT : t < T) :
    2 / 3 * N / T * (t - s) ≤ N * (1 - Outflow.left M k t ^ 2 / M ^ 2) - N * (1 - Outflow.left M k s ^ 2 / M ^ 2) := by
  have T0 : 0 < T := by rw [life]; positivity
  have full : M ^ 3 = 3 * k * T := by rw [life]; field_simp
  have pos : ∀ u, u < T → 0 < M ^ 3 - 3 * k * u := fun u hu => by rw [full]; nlinarith
  have a := Outflow.cube (pos s (st.trans_lt tT))
  have b := Outflow.cube (pos t tT)
  set x := Outflow.left M k s
  set y := Outflow.left M k t
  have x0 : 0 < x := Real.exp_pos _
  have y0 : 0 < y := Real.exp_pos _
  have yx : y ≤ x := by
    refine le_of_pow_le_pow_left₀ three_ne_zero x0.le ?_
    rw [a, b]; nlinarith
  have xM : x ≤ M := by
    refine le_of_pow_le_pow_left₀ three_ne_zero hM.le ?_
    rw [a]; nlinarith [mul_nonneg hk.le s0]
  have key : 2 * (x ^ 3 - y ^ 3) ≤ 3 * M * (x ^ 2 - y ^ 2) := by
    have h1 : 0 ≤ x ^ 2 - y ^ 2 := by nlinarith
    have h2 : 2 * (x ^ 3 - y ^ 3) ≤ 3 * x * (x ^ 2 - y ^ 2) := by
      have : 3 * x * (x ^ 2 - y ^ 2) - 2 * (x ^ 3 - y ^ 3) = (x - y) ^ 2 * (x + 2 * y) := by ring
      nlinarith [mul_nonneg (sq_nonneg (x - y)) (show 0 ≤ x + 2 * y by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr xM) h1]
  have d : x ^ 3 - y ^ 3 = M ^ 3 * ((t - s) / T) := by rw [a, b, full]; field_simp; ring
  have e : 2 / 3 * ((t - s) / T) ≤ (x ^ 2 - y ^ 2) / M ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : M * (2 / 3 * ((t - s) / T) * M ^ 2) ≤ M * (x ^ 2 - y ^ 2) := by
      rw [d] at key
      linarith
    exact le_of_mul_le_mul_left this hM
  calc _ = N * (2 / 3 * ((t - s) / T)) := by ring
    _ ≤ N * ((x ^ 2 - y ^ 2) / M ^ 2) := by gcongr
    _ = _ := by ring

/-- **A reading that grows evenly for the whole life.** Read the cube of the energy that is left instead of the number of quanta. The share of the cube that is lost, times `S`, is exactly `S t / T`. So its rate is `S / T` at all times, up to the end. -/
theorem evenly {M k S T t : ℝ} (hM : 0 < M) (hk : 0 < k) (life : T = M ^ 3 / (3 * k)) (tT : t < T) : S * (1 - Outflow.left M k t ^ 3 / M ^ 3) = S / T * t := by
  have full : M ^ 3 = 3 * k * T := by rw [life]; field_simp
  have T0 : 0 < T := by rw [life]; positivity
  rw [Outflow.cube (by rw [full]; nlinarith), full]
  field_simp
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ν : Type*} [Fintype ν]
variable {P : ℝ → ν → V →L[ℂ] V} {x : ν → ℝ} {Φ : V} {T : ℝ} {m : ℝ → ℝ} {N S α ρ c : ℝ}

/-- The error in numbers. -/
theorem size (hT : 0 < T) (hN : 0 < N) (hρ : 0 < ρ) (hc : 0 ≤ c) (hα : 0 ≤ α) (hS : 0 < S) (many : S ≤ α * N) :
    |2 * Real.pi / T| * √(c * N) / (ρ * N / T) ≤ 2 * Real.pi * √(c * α) / (ρ * √S) := by
  have n0 : 0 < √N := Real.sqrt_pos.mpr hN
  have s0 : 0 < √S := Real.sqrt_pos.mpr hS
  have e : |2 * Real.pi / T| * √(c * N) / (ρ * N / T) = 2 * Real.pi * √c / (ρ * √N) := by
    rw [abs_of_pos (by positivity), Real.sqrt_mul hc]
    field_simp
    rw [Real.sq_sqrt hN.le]
  have q : √S ≤ √α * √N := by rw [← Real.sqrt_mul hα]; exact Real.sqrt_le_sqrt many
  rw [e, Real.sqrt_mul hc, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 2 * Real.pi * √c * ρ * √S ≤ 2 * Real.pi * √c * ρ * (√α * √N) := by gcongr
  linarith

/-- **The error of the hole as a clock.** `T` is the life of the hole and `N` the size of the reading at the end, for instance the number of quanta. What is expected grows at least at the rate `ρ N / T`, and the reading scatters around it by a mean square of at most `c N`. The entropy `S` of the hole at the beginning is at most `α N`; for the number of quanta see `Outflow.records`. Then the hand that goes round once in the life points at the right angle up to `2π √(c α) / (ρ √S)`, at each time. -/
theorem error (h : Steady P x Φ T m (ρ * N / T) (c * N)) (hT : 0 < T) (hN : 0 < N) (hρ : 0 < ρ) (hc : 0 ≤ c) (hα : 0 ≤ α) (hS : 0 < S) (many : S ≤ α * N) {t : ℝ} (t0 : 0 ≤ t) (tT : t < T) :
    ‖dial (P t) x m T (2 * Real.pi / T) Φ - turn (2 * Real.pi / T * t) • Φ‖ ≤ 2 * Real.pi * √(c * α) / (ρ * √S) :=
  (h.shows _ t0 tT).trans (size hT hN hρ hc hα hS many)

/-- The hand that goes round once. -/
theorem once (hT : 0 < T) : 2 * Real.pi / T ≠ 0 ∧ ∃ k : ℤ, 2 * Real.pi / T * T = 2 * Real.pi * k := ⟨by positivity, 1, by push_cast; field_simp⟩

/-- **A black hole with a steady emission is a clock with about `√S` moments.** The emission is as in `error`. Let `K` be any number with `2π (K - 1) √(c α) < ρ √S`. Then there is a universe without outside time, with the state `same Φ`, in which the hand of the hole is one single thing, and there are moments made from this hand alone such that:

* Nothing changes in it.
* It is exactly an equal sum of `K` moments that can be told apart perfectly.
* The movement takes each moment exactly to the next.
* In every moment the hole shows this moment, up to `(4 (K - 1) + 1) 2π √(c α) / (ρ √S) + 2 / √K`.

If `K` is at most `ρ √S / (80π √(c α))`, the last bound is at most `1 / 10 + 2 / √K`. -/
theorem hole [Fact (0 < T)] (h : Steady P x Φ T m (ρ * N / T) (c * N)) (hN : 0 < N) (hρ : 0 < ρ) (hc : 0 ≤ c) (hα : 0 ≤ α) (hS : 0 < S) (many : S ≤ α * N) {K : ℕ} (hK : K ≠ 0) (fits : 2 * Real.pi * (K - 1) * √(c * α) < ρ * √S) :
    ∃ moment : ℝ → World (AddCircle T) V,
      (∀ t, slide t (same (T := T) Φ) = same Φ) ∧
      Orthonormal ℂ (fun k : Fin K => moment (2 * Real.pi * (k : ℕ) / K)) ∧
      same (T := T) Φ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment (2 * Real.pi * (k : ℕ) / K) ∧
      (∀ t θ, slide t (moment θ) = moment (θ + 2 * Real.pi / T * t)) ∧
      (∀ θ, ‖whole (fun t => dial (P t) x m T (2 * Real.pi / T)) (moment θ) - turn θ • moment θ‖ ≤ (4 * (K - 1) + 1) * (2 * Real.pi * √(c * α) / (ρ * √S)) + 2 / √K) ∧
      (80 * Real.pi * K * √(c * α) ≤ ρ * √S → ∀ θ, ‖whole (fun t => dial (P t) x m T (2 * Real.pi / T)) (moment θ) - turn θ • moment θ‖ ≤ 1 / 10 + 2 / √K) := by
  have hT : 0 < T := Fact.out
  have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have s0 : 0 < √S := Real.sqrt_pos.mpr hS
  have err := size hT hN hρ hc hα hS many
  set δ := |2 * Real.pi / T| * √(c * N) / (ρ * N / T) with hδ
  set d := 2 * Real.pi * √(c * α) / (ρ * √S) with hd
  have f : (K - 1) * δ < 1 := by
    refine (mul_le_mul_of_nonneg_left err (sub_nonneg.mpr k1)).trans_lt ?_
    rw [hd, ← mul_div_assoc, div_lt_one (by positivity)]
    linarith
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := Itself.alone h (once hT).1 (once hT).2 hK hδ f
  have b : ∀ θ, ‖whole (fun t => dial (P t) x m T (2 * Real.pi / T)) ((Itself.good h (once hT).1 (once hT).2).moment K θ) - turn θ • (Itself.good h (once hT).1 (once hT).2).moment K θ‖ ≤ (4 * (K - 1) + 1) * d + 2 / √K := fun θ => (a5 θ).trans (by gcongr; linarith)
  refine ⟨_, a1, a2, a3, a4, b, fun g θ => (b θ).trans ?_⟩
  have d0 : 0 ≤ d := by positivity
  have : K * d ≤ 1 / 40 := by
    calc K * d = (80 * Real.pi * K * √(c * α)) / (ρ * √S) / 40 := by rw [hd]; ring
      _ ≤ 1 / 40 := by gcongr; exact (div_le_one (by positivity)).mpr g
  have : (4 * ((K : ℝ) - 1) + 1) * d ≤ 1 / 10 := by nlinarith
  linarith

/-- **All conditions of `hole` can be met, for every number of moments.** Take `N` independent quanta as in `Leaving`, with `N` equal steps and `N` at least `(200 K)²`, and let the entropy be `N`. Then the conditions hold with `ρ = 1`, `c = 1 / 2` and `α = 1`, also the stronger one at the end. -/
theorem enough {N K : ℕ} [NeZero N] (hK : K ≠ 0) (big : (200 * K) ^ 2 ≤ N) {T : ℝ} (hT : 0 < T) :
    Steady (Leaving.seen (ι := Fin N) (n := N) T) (Leaving.worth fun _ => 1) (Leaving.whole (Fin N) N) T (fun t => (N : ℝ) / T * t) (1 * (N : ℝ) / T) (1 / 2 * (N : ℝ)) ∧
    80 * Real.pi * K * √(1 / 2 * 1) ≤ 1 * √(N : ℝ) := by
  have b : (200 * K : ℝ) ^ 2 ≤ N := by exact_mod_cast big
  have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hK
  have N0 : (0 : ℝ) < N := by nlinarith
  refine ⟨?_, ?_⟩
  · have h := Leaving.steady (ι := Fin N) (n := N) hT (fun _ => 1) (G := N) (by simp) N0
    refine ⟨h.one, h.reads, by simpa using h.rate, by simpa using h.grows, fun t t0 tT => (h.scatter t t0 tT).trans ?_⟩
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_self N0.ne']
    nlinarith
  · have a : √(1 / 2 * 1 : ℝ) ≤ 71 / 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have c : (200 * K : ℝ) ≤ √N := Real.le_sqrt_of_sq_le b
    have p := Real.pi_lt_d2
    have : Real.pi * √(1 / 2 * 1 : ℝ) ≤ 2.5 := by nlinarith [Real.pi_pos, Real.sqrt_nonneg (1 / 2 * 1 : ℝ)]
    calc _ = 80 * K * (Real.pi * √(1 / 2 * 1 : ℝ)) := by ring
      _ ≤ 80 * K * 2.5 := by gcongr
      _ ≤ _ := by linarith

/-- **Two holes.** All conditions of `Itself.joins` can be met as well. In the example, let the quanta `i` with `g i = 1` come from one hole and those with `g' i = 1` from another. Then the first hole is a good clock that makes moments, and the emission of the second is steady. -/
theorem holes {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {T G G' : ℝ} (hT : 0 < T) (g g' : ι → ℝ) (hG : ∑ i, g i = G) (G0 : 0 < G) (hG' : ∑ i, g' i = G') (G0' : 0 < G') :
    Good (fun _ : Unit => fun t => dial (Leaving.seen (ι := ι) (n := n) T t) (Leaving.worth g) (fun t => G / T * t) T (2 * Real.pi / T)) (Leaving.whole ι n) T (2 * Real.pi / T) (|2 * Real.pi / T| * √((∑ i, g i ^ 2) / 4 + (G / n) ^ 2) / (G / T)) ∧
    Steady (Leaving.seen (ι := ι) (n := n) T) (Leaving.worth g') (Leaving.whole ι n) T (fun t => G' / T * t) (G' / T) ((∑ i, g' i ^ 2) / 4 + (G' / n) ^ 2) :=
  ⟨Itself.good (Leaving.steady hT g hG G0) (once hT).1 (once hT).2, Leaving.steady hT g' hG' G0'⟩

#print axioms rate
#print axioms evenly
#print axioms size
#print axioms error
#print axioms once
#print axioms hole
#print axioms enough
#print axioms holes
end Lifelong
