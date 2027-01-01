import Everystate

/- **Matter that answers to its light.** `D` is the set of the forces that light can have on the matter, for example all sums of the three parts of its dipole with real numbers. `h` is the energy of the matter without the light. No waves and no frequencies are in these conditions. `Stirs` asks that a state that both `h` and a force of `D` leave alone is not moved by this force at all. This holds if no state of a fixed energy has a mean force (`no_mean_stirs`), for example if each level of the matter is even or odd under the reflection of space (`parity_stirs`). `Stirsall` asks for more: then the force is zero. Matter with finitely many levels then answers to every force of `D` at least with a fixed amount (`answers`, `answers_all`). -/
namespace Stirring
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Pushed

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

/-- **No force of `D` is hidden by a state.** If the energy `h` and the force `X` turn the state `q` only into multiples of `q`, then `X` does nothing to `q`. -/
def Stirs (h : Q →L[ℂ] Q) (D : Submodule ℝ (Q →L[ℂ] Q)) : Prop := ∀ q : Q, ‖q‖ = 1 → ∀ X ∈ D, (∃ c : ℂ, h q = c • q) → (∃ c : ℂ, X q = c • q) → X q = 0

/-- **No state is left alone by the energy and a force of `D`**, unless the force is zero. -/
def Stirsall (h : Q →L[ℂ] Q) (D : Submodule ℝ (Q →L[ℂ] Q)) : Prop := ∀ q : Q, ‖q‖ = 1 → ∀ X ∈ D, (∃ c : ℂ, h q = c • q) → (∃ c : ℂ, X q = c • q) → X = 0

/-- **The matter answers with a fixed amount.** For every state `q` and every force `X` of `D` up to the size `r`, the energy and the force together do at least `c (‖X q‖ ^ 2 - e)` to the state. Here `‖X q‖ ^ 2` says how strongly the force acts on the state. -/
def Answer (h : Q →L[ℂ] Q) (D : Submodule ℝ (Q →L[ℂ] Q)) (r c e : ℝ) : Prop := ∀ q : Q, ‖q‖ = 1 → ∀ X ∈ D, ‖X‖ ≤ r → c * (‖X q‖ ^ 2 - e) ≤ ‖pushed h q‖ + ‖pushed X q‖

theorem all_stirs {h : Q →L[ℂ] Q} {D : Submodule ℝ (Q →L[ℂ] Q)} (S : Stirsall h D) : Stirs h D := fun q one X hX e1 e2 => by rw [S q one X hX e1 e2, ContinuousLinearMap.zero_apply]

/-- **Matter without a mean force in its states of fixed energy** has the property `Stirs`. -/
theorem no_mean_stirs {h : Q →L[ℂ] Q} {D : Submodule ℝ (Q →L[ℂ] Q)} (none : ∀ q : Q, ‖q‖ = 1 → (∃ c : ℂ, h q = c • q) → ∀ X ∈ D, ⟪q, X q⟫_ℂ = 0) : Stirs h D := fun q one X hX e1 ⟨c, e2⟩ => by
  have z := none q one e1 X hX
  rw [e2, inner_smul_right, inner_self_eq_norm_sq_to_K, one] at z
  have c0 : c = 0 := by simpa using z
  rw [e2, c0, zero_smul]

/-- **Matter whose levels have a parity.** `S` is the reflection of space. Each state of a fixed energy is even or odd under it, and the forces of the light change their sign under it, as a dipole does. Then `Stirs` holds. This is the usual case for atoms without an outside field. It does not hold for states of the hydrogen atom that mix an even and an odd level of the same energy. -/
theorem parity_stirs [CompleteSpace Q] {h S : Q →L[ℂ] Q} {D : Submodule ℝ (Q →L[ℂ] Q)} (sym : adjoint S = S) (each : ∀ q : Q, ‖q‖ = 1 → (∃ c : ℂ, h q = c • q) → S q = q ∨ S q = -q) (odd : ∀ X ∈ D, S * X = -(X * S)) : Stirs h D := no_mean_stirs fun q one e1 X hX => by
  have k : ⟪S q, X q⟫_ℂ = -⟪q, X (S q)⟫_ℂ := by
    rw [← sym, adjoint_inner_left, sym, ← ContinuousLinearMap.mul_apply, odd X hX, ContinuousLinearMap.neg_apply, inner_neg_right, ContinuousLinearMap.mul_apply]
  have zero : ∀ {z : ℂ}, z = -z → z = 0 := fun {z} e => by
    have t : (2 : ℂ) * z = 0 := by linear_combination e
    exact (mul_eq_zero.mp t).resolve_left two_ne_zero
  rcases each q one e1 with e | e
  · rw [e] at k
    exact zero k
  · rw [e, map_neg, inner_neg_left, inner_neg_right, neg_neg] at k
    exact zero k.symm

/-- **One dipole.** The light acts on the matter by real multiples of one quantity `d`. If `d` and the energy have no common state that they only multiply by a number, then `Stirsall` holds. -/
theorem dipole_stirs {h d : Q →L[ℂ] Q} (none : ∀ q : Q, ‖q‖ = 1 → (∃ c : ℂ, h q = c • q) → (∃ c : ℂ, d q = c • q) → False) : Stirsall h (Submodule.span ℝ {d}) := fun q one X hX e1 ⟨c, e2⟩ => by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hX
  by_cases r0 : r = 0
  · rw [r0, zero_smul]
  · refine (none q one e1 ⟨(r : ℂ)⁻¹ * c, ?_⟩).elim
    have rC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r0
    have e : (r : ℂ) • d q = c • q := by rw [← e2, Complex.coe_smul]; rfl
    rw [mul_smul, ← e, smul_smul, inv_mul_cancel₀ rC, one_smul]

/-- The wave `k` may act on this dipole with any strength and any phase `r k`. -/
theorem dipole_real [CompleteSpace Q] {d : Q →L[ℂ] Q} (sym : adjoint d = d) (r z : ℂ) : z • (r • d) + adjoint (z • (r • d)) ∈ Submodule.span ℝ {d} := by
  refine Submodule.mem_span_singleton.mpr ⟨2 * (z * r).re, ?_⟩
  rw [smul_smul, map_smulₛₗ, sym, ← add_smul, ← Complex.coe_smul, Complex.add_conj]

section least
variable [FiniteDimensional ℂ Q]

omit [FiniteDimensional ℂ Q] in
theorem forces_cont : Continuous fun p : Q × (Q →L[ℂ] Q) => p.2 p.1 := continuous_snd.clm_apply continuous_fst

omit [FiniteDimensional ℂ Q] in
theorem pushed_cont (h : Q →L[ℂ] Q) : Continuous fun p : Q × (Q →L[ℂ] Q) => ‖pushed h p.1‖ + ‖pushed p.2 p.1‖ := by
  have push : ∀ F : Q × (Q →L[ℂ] Q) → Q →L[ℂ] Q, Continuous F → Continuous fun p => ‖pushed (F p) p.1‖ := fun F hF => by
    have d : Continuous fun p : Q × (Q →L[ℂ] Q) => F p p.1 := hF.clm_apply continuous_fst
    exact (d.sub ((continuous_fst.inner d).smul continuous_fst)).norm
  exact (push (fun _ => h) continuous_const).add (push _ continuous_snd)

theorem real_fin : FiniteDimensional ℝ (Q →L[ℂ] Q) := FiniteDimensional.trans ℝ ℂ _

/-- All states of size one, with all forces of `D` up to the size `r`. -/
def pairs (D : Submodule ℝ (Q →L[ℂ] Q)) (r : ℝ) : Set (Q × (Q →L[ℂ] Q)) := Metric.sphere 0 1 ×ˢ (Metric.closedBall 0 r ∩ (D : Set (Q →L[ℂ] Q)))

theorem pairs_compact (D : Submodule ℝ (Q →L[ℂ] Q)) (r : ℝ) : IsCompact (pairs D r) := by
  have := FiniteDimensional.proper ℂ Q
  have := FiniteDimensional.proper ℂ (Q →L[ℂ] Q)
  have := real_fin (Q := Q)
  exact (isCompact_sphere _ _).prod ((isCompact_closedBall _ _).inter_right D.closed_of_finiteDimensional)

/-- **Every force that acts at all is answered.** For every `e > 0` there is a `c > 0` that depends only on the energy, on the forces `D`, on their largest size `r`, and on `e`. -/
theorem answers {h : Q →L[ℂ] Q} {D : Submodule ℝ (Q →L[ℂ] Q)} (S : Stirs h D) (r : ℝ) {e : ℝ} (e0 : 0 < e) : ∃ c : ℝ, 0 < c ∧ Answer h D r c e := by
  let K : Set (Q × (Q →L[ℂ] Q)) := pairs D r ∩ {p | e ≤ ‖p.2 p.1‖ ^ 2}
  have compact : IsCompact K := (pairs_compact D r).inter_right (isClosed_le continuous_const (forces_cont.norm.pow 2))
  have floor : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ K, m ≤ ‖pushed h p.1‖ + ‖pushed p.2 p.1‖ := by
    by_cases ne : K.Nonempty
    · obtain ⟨p, hp, min⟩ := compact.exists_isMinOn ne (pushed_cont h).continuousOn
      refine ⟨_, lt_of_le_of_ne (by positivity) fun z => ?_, fun p' hp' => min hp'⟩
      have one : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp.1.1
      have n1 := norm_nonneg (pushed h p.1)
      have n2 := norm_nonneg (pushed p.2 p.1)
      have none := S p.1 one p.2 hp.1.2.2 ((pushed_zero one).mp (norm_eq_zero.mp (by linarith))) ((pushed_zero one).mp (norm_eq_zero.mp (by linarith)))
      have big : e ≤ ‖p.2 p.1‖ ^ 2 := hp.2
      rw [none, norm_zero] at big
      linarith
    · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ ne⟩
  obtain ⟨m, m0, floor⟩ := floor
  refine ⟨m / (r ^ 2 + 1), by positivity, fun q one X hX le => ?_⟩
  by_cases big : e ≤ ‖X q‖ ^ 2
  · refine le_trans ?_ (floor (q, X) ⟨⟨mem_sphere_zero_iff_norm.mpr one, mem_closedBall_zero_iff.mpr le, hX⟩, big⟩)
    have s : ‖X q‖ ≤ r := (X.le_opNorm q).trans (by rw [one, mul_one]; exact le)
    have s2 := pow_le_pow_left₀ (norm_nonneg _) s 2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) m0.le
  · have neg : m / (r ^ 2 + 1) * (‖X q‖ ^ 2 - e) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [not_le.mp big])
    exact neg.trans (by positivity)

omit [FiniteDimensional ℂ Q] in
theorem pushed_real (t : ℝ) (X : Q →L[ℂ] Q) (q : Q) : ‖pushed (t • X) q‖ = |t| * ‖pushed X q‖ := by
  rw [← Complex.coe_smul, pushed_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- **If no state is left alone, the answer is at least a fixed multiple of the strength**, without any `e`. -/
theorem answers_all {h : Q →L[ℂ] Q} {D : Submodule ℝ (Q →L[ℂ] Q)} (S : Stirsall h D) (r : ℝ) : ∃ c : ℝ, 0 < c ∧ Answer h D r c 0 := by
  let K : Set (Q × (Q →L[ℂ] Q)) := pairs D 1 ∩ {p | 1 ≤ ‖p.2‖}
  have compact : IsCompact K := (pairs_compact D 1).inter_right (isClosed_le continuous_const continuous_snd.norm)
  have floor : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ K, m ≤ ‖pushed h p.1‖ + ‖pushed p.2 p.1‖ := by
    by_cases ne : K.Nonempty
    · obtain ⟨p, hp, min⟩ := compact.exists_isMinOn ne (pushed_cont h).continuousOn
      refine ⟨_, lt_of_le_of_ne (by positivity) fun z => ?_, fun p' hp' => min hp'⟩
      have one : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp.1.1
      have n1 := norm_nonneg (pushed h p.1)
      have n2 := norm_nonneg (pushed p.2 p.1)
      have none := S p.1 one p.2 hp.1.2.2 ((pushed_zero one).mp (norm_eq_zero.mp (by linarith))) ((pushed_zero one).mp (norm_eq_zero.mp (by linarith)))
      have big : (1 : ℝ) ≤ ‖p.2‖ := hp.2
      rw [none, norm_zero] at big
      linarith
    · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ ne⟩
  obtain ⟨m, m0, floor⟩ := floor
  have R : 0 < (|r| + 1) ^ 2 := by positivity
  refine ⟨m / (|r| + 1) ^ 2, by positivity, fun q one X hX le => ?_⟩
  have rr := le.trans (le_abs_self r)
  have X0 := norm_nonneg X
  have s := pow_le_pow_left₀ (norm_nonneg _) ((X.le_opNorm q).trans_eq (by rw [one, mul_one])) 2
  rw [sub_zero, div_mul_eq_mul_div, div_le_iff₀ R]
  have goal : m * ‖X‖ ^ 2 ≤ (‖pushed h q‖ + ‖pushed X q‖) * (|r| + 1) ^ 2 := by
    by_cases z0 : ‖X‖ = 0
    · rw [z0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]; positivity
    have pos := lt_of_le_of_ne X0 (Ne.symm z0)
    have k := floor (q, ‖X‖⁻¹ • X) ⟨⟨mem_sphere_zero_iff_norm.mpr one, by rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ z0], D.smul_mem _ hX⟩, by
      show (1 : ℝ) ≤ ‖‖X‖⁻¹ • X‖
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ z0]⟩
    have k' : m ≤ ‖pushed h q‖ + ‖X‖⁻¹ * ‖pushed X q‖ := by
      rw [← abs_of_pos (inv_pos.mpr pos), ← pushed_real]; exact k
    have k2 := mul_le_mul_of_nonneg_left k' X0
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ z0, one_mul] at k2
    have p1 := norm_nonneg (pushed h q)
    have p2 := norm_nonneg (pushed X q)
    have a0 := abs_nonneg r
    have k3 : ‖X‖ * m ≤ (‖pushed h q‖ + ‖pushed X q‖) * (|r| + 1) := by nlinarith
    calc m * ‖X‖ ^ 2 = ‖X‖ * m * ‖X‖ := by ring
      _ ≤ (‖pushed h q‖ + ‖pushed X q‖) * (|r| + 1) * (|r| + 1) := mul_le_mul k3 (by linarith) X0 (by positivity)
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_left s m0.le).trans goal

end least

#print axioms all_stirs
#print axioms no_mean_stirs
#print axioms parity_stirs
#print axioms dipole_stirs
#print axioms dipole_real
#print axioms forces_cont
#print axioms pushed_cont
#print axioms real_fin
#print axioms pairs_compact
#print axioms answers
#print axioms pushed_real
#print axioms answers_all
end Stirring
