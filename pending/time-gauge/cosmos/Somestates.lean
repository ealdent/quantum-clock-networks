import Fieldtime

/- **There are many states without time.**

Theorems about all solutions say nothing if there are no solutions. **What is proved.** If the potential and the energy of the content depend on the size of space alone, every finite sum of waves in the fields, with any contents and any slopes at one size, belongs to a state without time (`many_states`). Sums of states are states (`sum_state`).

What this does not show. For a potential that also depends on the fields, the existence of solutions is a known theorem about wave equations. It is not proved here. -/
namespace Somestates
open Set Topology Function Manyheavy Movingwave Fieldtime

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **States can be added.** The sum of states that obey the equation without time obeys it too. -/
theorem sum_state {ι α : Type*} [Fintype ι] (S : Finset α) {K : ℝ} {η : ι → ℝ} {e : ι → ι → ℝ} {V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} {Ψ : α → (ι → ℝ) → W} {Ψ₁ Ψ₂ : α → ι → (ι → ℝ) → W}
    (so : ∀ a, Timeless K η e V h (Ψ a) (Ψ₁ a) (Ψ₂ a)) : Timeless K η e V h (fun q => ∑ a ∈ S, Ψ a q) (fun i q => ∑ a ∈ S, Ψ₁ a i q) fun i q => ∑ a ∈ S, Ψ₂ a i q where
  cont := continuous_finset_sum _ fun a _ => (so a).cont
  cont₁ i := continuous_finset_sum _ fun a _ => (so a).cont₁ i
  cont₂ i := continuous_finset_sum _ fun a _ => (so a).cont₂ i
  slope i q := HasDerivAt.fun_sum fun a _ => (so a).slope i q
  slope₁ i q := HasDerivAt.fun_sum fun a _ => (so a).slope₁ i q
  no_time q := by
    simp only [Finset.smul_sum, map_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => (so a).no_time q

variable {n : ℕ}

/-- The rates of the fields times the fields. -/
noncomputable def beat (b : Fin n → ℝ) (q : Fin (n + 1) → ℝ) : ℝ := ∑ k, b k * q k.succ

theorem beat_size (b : Fin n → ℝ) (q : Fin (n + 1) → ℝ) (t : ℝ) : beat b (q + t • along 0) = beat b q := by
  simp only [beat, Pi.add_apply, Pi.smul_apply, along_other (Fin.succ_ne_zero _), smul_zero, add_zero]

theorem beat_field (b : Fin n → ℝ) (q : Fin (n + 1) → ℝ) (k : Fin n) (t : ℝ) : beat b (q + t • along k.succ) = beat b q + t * b k := by
  simp only [beat, Pi.add_apply, Pi.smul_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [along_other (fun h => hj (Fin.succ_injective n h)), smul_zero, mul_zero]) fun h => absurd (Finset.mem_univ k) h, along_self, smul_eq_mul]
  ring

/-- **A wave in the fields with any behaviour in the size.** The potential and the energy of the content depend on the size of space alone. Then for every rate `b` of the fields and every start at the size `α` there is a state without time. -/
theorem one_state [CompleteSpace W] (K α : ℝ) {v : ℝ → ℝ} {g : ℝ → W →L[ℂ] W} (cv : Continuous v) (cg : Continuous g) (b : Fin n → ℝ) (x y : W) :
    ∃ (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ Ψ₂ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W), Timeless K (signs n) along (fun q => v (q 0)) (fun q => g (q 0)) Ψ Ψ₁ Ψ₂ ∧
      ∀ q, q 0 = α → Ψ q = Complex.exp (Complex.I * K * beat b q) • x ∧ Ψ₁ 0 q = Complex.exp (Complex.I * K * beat b q) • y := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ → W →L[ℂ] W, m = fun t => -(((K : ℂ) ^ 2 * (((∑ k, b k ^ 2 + v t : ℝ)) : ℂ)) • ContinuousLinearMap.id ℂ W + (2 * (K : ℂ)) • g t) := ⟨_, rfl⟩
  have cm : Continuous m := by rw [hm]; fun_prop
  obtain ⟨z, z0, dz⟩ := Solve.exists_at (X := W × W) (A := fun t => ((ContinuousLinearMap.snd ℂ W W).prod ((m t).comp (ContinuousLinearMap.fst ℂ W W))).restrictScalars ℝ) (fun u => by
    show Continuous fun t => (u.2, m t u.1)
    fun_prop) α (x, y)
  have d₁ : ∀ t, HasDerivAt (fun t => (z t).1) (z t).2 t := fun t => (ContinuousLinearMap.fst ℝ W W).hasFDerivAt.comp_hasDerivAt t (dz t)
  have d₂ : ∀ t, HasDerivAt (fun t => (z t).2) (m t (z t).1) t := fun t => (ContinuousLinearMap.snd ℝ W W).hasFDerivAt.comp_hasDerivAt t (dz t)
  have cz : Continuous z := continuous_iff_continuousAt.mpr fun t => (dz t).continuousAt
  have cb : Continuous fun q : Fin (n + 1) → ℝ => Complex.exp (Complex.I * K * beat b q) := by unfold beat; fun_prop
  have size : ∀ (q : Fin (n + 1) → ℝ), HasDerivAt (fun t : ℝ => (q + t • along (0 : Fin (n + 1))) 0) 1 0 := fun q => by
    have := step q 0 (0 : Fin (n + 1)) 0
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, along_self] using this
  have at0 : ∀ q : Fin (n + 1) → ℝ, (q + (0 : ℝ) • along (0 : Fin (n + 1))) 0 = q 0 := fun q => by rw [zero_smul, add_zero]
  have same : ∀ (k : Fin n) (q : Fin (n + 1) → ℝ) (t : ℝ), (q + t • along k.succ) 0 = q 0 := fun k q t => by rw [Pi.add_apply, Pi.smul_apply, along_other (Fin.succ_ne_zero k).symm, smul_zero, add_zero]
  have turn : ∀ (k : Fin n) (q : Fin (n + 1) → ℝ) (w : W), HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * K * beat b (q + t • along k.succ)) • w) ((Complex.I * K * b k * Complex.exp (Complex.I * K * beat b q)) • w) 0 := fun k q w => by
    have a : HasDerivAt (fun t : ℝ => Complex.I * K * ((beat b (q + t • along k.succ) : ℝ) : ℂ)) (Complex.I * K * b k) 0 := by
      have : HasDerivAt (fun t : ℝ => beat b (q + t • along k.succ)) (b k) 0 := by
        simp only [beat_field]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b k)).const_add (beat b q)
      exact this.ofReal_comp.const_mul _
    have e := a.cexp
    rw [beat_field, zero_mul, add_zero] at e
    exact (e.congr_deriv (mul_comm _ _)).smul_const w
  refine ⟨fun q => Complex.exp (Complex.I * K * beat b q) • (z (q 0)).1,
    Fin.cons (fun q => Complex.exp (Complex.I * K * beat b q) • (z (q 0)).2) fun k q => (Complex.I * K * b k * Complex.exp (Complex.I * K * beat b q)) • (z (q 0)).1,
    Fin.cons (fun q => Complex.exp (Complex.I * K * beat b q) • m (q 0) (z (q 0)).1) fun k q => ((Complex.I * K * b k) ^ 2 * Complex.exp (Complex.I * K * beat b q)) • (z (q 0)).1, ⟨?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun q => ?_⟩, fun q hq => ?_⟩
  · fun_prop
  · refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.cons_zero]; fun_prop
    · simp only [Fin.cons_succ]; fun_prop
  · refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.cons_zero]; fun_prop
    · simp only [Fin.cons_succ]; fun_prop
  · refine Fin.cases (fun q => ?_) (fun k q => ?_) i
    · simp only [Fin.cons_zero, beat_size]
      have d := d₁ ((q + (0 : ℝ) • along (0 : Fin (n + 1))) 0)
      have := (HasDerivAt.scomp (0 : ℝ) d (size q)).const_smul (Complex.exp (Complex.I * K * beat b q))
      rw [at0, one_smul] at this
      exact this
    · simp only [Fin.cons_succ, same]
      exact turn k q _
  · refine Fin.cases (fun q => ?_) (fun k q => ?_) i
    · simp only [Fin.cons_zero, beat_size]
      have d := d₂ ((q + (0 : ℝ) • along (0 : Fin (n + 1))) 0)
      have := (HasDerivAt.scomp (0 : ℝ) d (size q)).const_smul (Complex.exp (Complex.I * K * beat b q))
      rw [at0, one_smul] at this
      exact this
    · simp only [Fin.cons_succ, same]
      have := turn k q ((Complex.I * K * b k) • (z (q 0)).1)
      simp only [smul_smul] at this
      refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
      · show (Complex.I * K * b k * Complex.exp (Complex.I * K * beat b (q + t • along k.succ))) • (z (q 0)).1 = _
        rw [mul_comm]
      · congr 1
        ring
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, signs, hm]
    have s : ∑ k : Fin n, ((1 : ℝ) : ℂ) • ((Complex.I * K * b k) ^ 2 * Complex.exp (Complex.I * K * beat b q)) • (z (q 0)).1 = (-(K : ℂ) ^ 2 * (∑ k, (b k : ℂ) ^ 2) * Complex.exp (Complex.I * K * beat b q)) • (z (q 0)).1 := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_one, one_smul]
      congr 1
      linear_combination ((K : ℂ) ^ 2 * (b k : ℂ) ^ 2 * Complex.exp (Complex.I * K * beat b q)) * Complex.I_sq
    rw [s]
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_smul]
    push_cast
    module
  · simp only [Fin.cons_zero, hq, z0, and_self]

/-- **There are states without time for every start.** Any finite sum of waves in the fields, each with any content and any slope at the size `α`, belongs to one state that obeys the equation without time at all sizes. So the theorems about all states are about many states. -/
theorem many_states [CompleteSpace W] {β : Type*} (S : Finset β) (K α : ℝ) {v : ℝ → ℝ} {g : ℝ → W →L[ℂ] W} (cv : Continuous v) (cg : Continuous g) (b : β → Fin n → ℝ) (x y : β → W) :
    ∃ (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ Ψ₂ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W), Timeless K (signs n) along (fun q => v (q 0)) (fun q => g (q 0)) Ψ Ψ₁ Ψ₂ ∧
      ∀ q, q 0 = α → Ψ q = ∑ a ∈ S, Complex.exp (Complex.I * K * beat (b a) q) • x a ∧ Ψ₁ 0 q = ∑ a ∈ S, Complex.exp (Complex.I * K * beat (b a) q) • y a := by
  choose Ψ Ψ₁ Ψ₂ so start using fun a => one_state (W := W) K α cv cg (b a) (x a) (y a)
  exact ⟨_, _, _, sum_state S so, fun q hq => ⟨Finset.sum_congr rfl fun a _ => (start a q hq).1, Finset.sum_congr rfl fun a _ => (start a q hq).2⟩⟩

#print axioms sum_state
#print axioms beat_size
#print axioms beat_field
#print axioms one_state
#print axioms many_states
end Somestates
