import Opencoat
import Onewave

/- **There are states of a field with infinitely many waves and matter in which nothing changes.** The matter has finitely many independent states, and one wave acts on it in any way. The other waves, also infinitely many, act on it with strengths that are the same for all states of the matter. `field_states` gives a state with one exact energy for every small enough strength `l` of the quanta of the one wave. The strength of this wave keeps a common bound. So the conditions of `Opentime.field_time` and `Opentime.weak_quanta` can be met. -/
namespace Openstates
open scoped InnerProductSpace
open ContinuousLinearMap Anyrest Openfield Openclock Opentime Opencoat Waveclocks
open OneTime (turn turn_norm turn_add)
open Nearnumber (away away_one)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The equation without time with a bounded energy `h` of the matter gives the equation with its law. -/
theorem by_law {f E : ℝ} {h A : W →L[ℂ] W} {φ : ℕ → W} (st : Nearnumber.Still f h A E φ) {R : ℝ → W ≃ₗᵢ[ℂ] W} (hR : ∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) : Rests f R A E φ where
  one := st.one
  rule n s := by
    refine ((Anyroom.turn_moves (f * n - E) s).smul (hR (φ n) s)).congr_deriv ?_
    rw [Blockforce.acts, ← st.rule n, map_sub, map_smul]
    push_cast
    module

/-- **The mean number of quanta is finite**, with a bound that depends only on the sizes of the energies. -/
theorem near_mean {f E D G : ℝ} {h A : W →L[ℂ] W} {φ : ℕ → W} (st : Nearnumber.Still f h A E φ) (f0 : 0 < f) (E0 : 0 ≤ E) (hD : ‖h‖ ≤ D) (hG : ‖A‖ * √(E / f + 1) ≤ G) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖φ n‖ ^ 2) ∧ ∑' n : ℕ, ((n : ℝ) + 1) * ‖φ n‖ ^ 2 ≤ (E / f + 1) * (9 * ((D + f + G) / f) ^ 2) := by
  have D0 : 0 ≤ D := (norm_nonneg _).trans hD
  have G0 : 0 ≤ G := le_trans (by positivity) hG
  have N0 : 0 ≤ E / f := by positivity
  set K := (D + f + G) / f with hK
  have K0 : 0 ≤ K := by positivity
  have each : ∀ n, away (E / f) n * ‖φ n‖ ^ 2 ≤ 3 * K ^ 2 * (‖φ n‖ ^ 2 + ‖φ (n - 1)‖ ^ 2 + ‖φ (n + 1)‖ ^ 2) := fun n => by
    have t := st.three f0 E0 hD hG n
    have w1 := away_one (E / f) n
    set w := away (E / f) n
    have r1 : 1 ≤ √w := Real.one_le_sqrt.mpr w1
    have r2 : √w * √w = w := Real.mul_self_sqrt (by linarith)
    set r := √w
    set x := ‖φ n‖
    set y := ‖φ (n - 1)‖
    set z := ‖φ (n + 1)‖
    have x0 : 0 ≤ x := norm_nonneg _
    have y0 : 0 ≤ y := norm_nonneg _
    have z0 : 0 ≤ z := norm_nonneg _
    have a : r * (f * (r * x)) ≤ r * ((D + f + G) * (x + y + z)) := by
      have h1 : (D + f) * x ≤ r * ((D + f) * x) := le_mul_of_one_le_left (by positivity) r1
      have h2 : 0 ≤ r * (G * x) := by positivity
      have h3 : 0 ≤ r * ((D + f) * (y + z)) := by positivity
      calc r * (f * (r * x)) = f * w * x := by rw [← r2]; ring
        _ ≤ _ := t
        _ ≤ _ := by nlinarith
    have b := le_of_mul_le_mul_left a (by linarith : 0 < r)
    have c : r * x ≤ K * (x + y + z) := by
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ f0]
      linarith
    have d := pow_le_pow_left₀ (by positivity) c 2
    have e : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
    calc w * x ^ 2 = (r * x) ^ 2 := by rw [← r2]; ring
      _ ≤ _ := d
      _ = K ^ 2 * (x + y + z) ^ 2 := by ring
      _ ≤ K ^ 2 * (3 * (x ^ 2 + y ^ 2 + z ^ 2)) := mul_le_mul_of_nonneg_left e (sq_nonneg _)
      _ = _ := by ring
  have s1 := st.one
  have s2 : HasSum (fun n => ‖φ (n - 1)‖ ^ 2) (1 + ‖φ 0‖ ^ 2) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using s1
  have s3 : HasSum (fun n => ‖φ (n + 1)‖ ^ 2) (1 - ‖φ 0‖ ^ 2) := by
    have := (hasSum_nat_add_iff' (f := fun n => ‖φ n‖ ^ 2) 1).mpr s1
    simpa using this
  have s := ((s1.add s2).add s3).mul_left (3 * K ^ 2)
  have m : ∀ n : ℕ, ((n : ℝ) + 1) * ‖φ n‖ ^ 2 ≤ (E / f + 1) * (3 * K ^ 2 * (‖φ n‖ ^ 2 + ‖φ (n - 1)‖ ^ 2 + ‖φ (n + 1)‖ ^ 2)) := fun n => by
    have k : (n : ℝ) + 1 ≤ (E / f + 1) * away (E / f) n := by
      have := le_abs_self ((n : ℝ) - E / f)
      have := abs_nonneg ((n : ℝ) - E / f)
      unfold away
      nlinarith
    refine (mul_le_mul_of_nonneg_right k (sq_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (each n) (by positivity)
  have q := s.mul_left (E / f + 1)
  have sm := q.summable.of_nonneg_of_le (fun n => by positivity) m
  refine ⟨sm, (sm.tsum_le_tsum m q.summable).trans (le_of_eq ?_)⟩
  rw [q.tsum_eq]
  ring

omit [CompleteSpace W] in
theorem number_norm (r : ℝ) : ‖(r : ℂ) • (1 : W →L[ℂ] W)‖ ≤ |r| := ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => by
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]

omit [CompleteSpace W] in
/-- The squares of all strengths have a finite sum. -/
theorem strengths {κ : Type*} {f : κ → ℝ} {k₀ : κ} {α : Others k₀ → ℝ} (hf : Summable fun k : Others k₀ => (f k * α k) ^ 2) {A : κ → W →L[ℂ] W} (others : ∀ k : Others k₀, A k = ((-(f k * α k) : ℝ) : ℂ) • 1) : Summable fun k => ‖A k‖ ^ 2 := by
  classical
  have s : Summable fun k : Others k₀ => ‖A k‖ ^ 2 := by
    refine hf.of_nonneg_of_le (fun _ => sq_nonneg _) fun k => ?_
    have n := number_norm (W := W) (-(f k * α k))
    rw [← others k, abs_neg] at n
    have q := pow_le_pow_left₀ (norm_nonneg _) n 2
    rwa [sq_abs] at q
  have t : Summable (Set.indicator {k | k ≠ k₀} fun k => ‖A k‖ ^ 2) := summable_subtype_iff_indicator.mp s
  have u : Summable fun k => if k = k₀ then ‖A k₀‖ ^ 2 else 0 := summable_of_ne_finset_zero (s := {k₀}) fun k hk => if_neg fun e => hk (Finset.mem_singleton.mpr e)
  refine (t.add u).congr fun k => ?_
  by_cases h : k = k₀
  · rw [if_pos h, Set.indicator_of_notMem (show k ∉ {k | k ≠ k₀} from fun n => n h), zero_add, h]
  · rw [if_neg h, Set.indicator_of_mem (show k ∈ {k | k ≠ k₀} from h), add_zero]

/-- **The theorem about time speaks about something.** The matter has finitely many independent states, any energy `h` and any coupling `d` to the wave `k₀`. There are at most countably many other waves, and each one acts on the matter with the strength `f k α k`, which is the same for all states of the matter. So infinitely many waves can act at once, with the true strength. Then for every small enough strength `l` of the quanta of `k₀` there is a state of the whole with one exact energy and a finite mean number of quanta. The strength of the wave `k₀` has a bound `G` that does not depend on `l`. So all that `Opentime.weak_quanta` asks for is there, and its error goes to zero with `l`. -/
theorem field_states [FiniteDimensional ℂ W] [Nontrivial W] {κ : Type*} {h : W →L[ℂ] W} (self : adjoint h = h) (d : W →L[ℂ] W) {f : κ → ℝ} {k₀ : κ} (f0 : 0 < f k₀) {α : Others k₀ → ℝ} (hα : Summable fun k => α k ^ 2) (hf : Summable fun k : Others k₀ => (f k * α k) ^ 2) :
    ∃ R : ℝ → W ≃ₗᵢ[ℂ] W, Goes R ∧ (∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) ∧ ∃ l₀ G : ℝ, 0 < l₀ ∧ 0 < G ∧ ∀ l, 0 < l → l ≤ l₀ →
      ∀ A : κ → W →L[ℂ] W, A k₀ = (l : ℂ) • d → (∀ k : Others k₀, A k = ((-(f k * α k) : ℝ) : ℂ) • 1) →
        (Summable fun k => ‖A k‖ ^ 2) ∧ ∃ (E : ℝ) (Φ : (κ →₀ ℕ) → W), Still f R A E Φ ∧ (Summable fun n => (total n : ℝ) * ‖Φ n‖ ^ 2) ∧ l ^ 2 * meanOf Φ k₀ ≤ G ^ 2 := by
  classical
  obtain ⟨R, cont, group, hR⟩ := Atomintime.has_law self
  have zero : ∀ w, R 0 w = w := fun w => (R 0).injective (by rw [← group, add_zero])
  obtain ⟨a, b, l₀, a0, b0, l00, states⟩ := Onewave.there_are f0 self d
  set B := b + l₀ ^ 2 with hB
  have B0 : 0 < B := by positivity
  set K := 9 * ((‖h‖ + f k₀ + ‖d‖ * √B) / f k₀) ^ 2 with hK
  have K0 : 0 ≤ K := by positivity
  refine ⟨R, ⟨zero, group, cont⟩, hR, l₀, √(B * K + 1), l00, Real.sqrt_pos.mpr (by positivity), fun l l0 le A own others => ?_⟩
  have sA := strengths hf others
  obtain ⟨E, φ, st, low, high⟩ := states l l0 le
  have N0 : 0 < E / f k₀ := pos_of_mul_pos_right (a0.trans_le low) (sq_nonneg l)
  have E0 : 0 ≤ E := by have := mul_pos N0 f0; rw [div_mul_cancel₀ _ f0.ne'] at this; exact this.le
  have lB : l ^ 2 * (E / f k₀ + 1) ≤ B := by
    have := pow_le_pow_left₀ l0.le le 2
    rw [mul_add, mul_one]
    linarith
  have hG : ‖(l : ℂ) • d‖ * √(E / f k₀ + 1) ≤ ‖d‖ * √B := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg l0.le]
    have : l * √(E / f k₀ + 1) ≤ √B := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; exact lB)
    have := mul_le_mul_of_nonneg_left this (norm_nonneg d)
    linarith
  obtain ⟨ms, mb⟩ := near_mean st f0 E0 le_rfl hG
  have r : Rests (f k₀) R (A k₀) E φ := by rw [own]; exact by_law st hR
  have sn : Summable fun n : ℕ => (n : ℝ) * ‖φ n‖ ^ 2 := ms.of_nonneg_of_le (fun n => by positivity) fun n => by nlinarith [sq_nonneg ‖φ n‖]
  refine ⟨sA, _, coat α φ, dressed sA hα hf others r, coat_quanta hα st.one.summable sn, ?_⟩
  have e : meanOf (coat α φ) k₀ = ∑' n : ℕ, ((n : ℝ) + 1) * ‖φ n‖ ^ 2 := (coat_sum hα (c := fun n => (n : ℝ) + 1) (fun n => by positivity) ms.hasSum).tsum_eq
  rw [e, Real.sq_sqrt (by positivity)]
  calc l ^ 2 * ∑' n : ℕ, ((n : ℝ) + 1) * ‖φ n‖ ^ 2 ≤ l ^ 2 * ((E / f k₀ + 1) * K) := mul_le_mul_of_nonneg_left mb (sq_nonneg _)
    _ = l ^ 2 * (E / f k₀ + 1) * K := by ring
    _ ≤ B * K := mul_le_mul_of_nonneg_right lB K0
    _ ≤ _ := by linarith

#print axioms by_law
#print axioms near_mean
#print axioms number_norm
#print axioms strengths
#print axioms field_states
end Openstates
