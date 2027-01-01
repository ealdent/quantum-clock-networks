import Everyhistory

/- **A state without time contains only true histories.**

Hamilton's equations alone also allow motions for which `∑ η p² + V` is not zero. Relativity forbids them: this sum is zero in every universe (for the size of space this is Friedmann's equation).

**What is proved** (`only_true`). Ask a state without time about such a forbidden motion. How much it breaks the rule, times the size of the answer, is at most `C / √K` times the neighbours of the answer, and a part that falls with any power of `1 / √K`. So for large `K` the answer is almost zero compared with its neighbours. With `Everyhistory` this says: what a state without time contains are the histories of relativity, and along each the content changes in time.

`balance` is the exact identity behind it.

What this does not show. Whether a true history has a large weight. That depends on the state. -/
namespace Truehistory
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- What the slopes of the cut add to the second slopes of the packet. -/
noncomputable def hems (K R : ℝ) (η : ι → ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (s : ℝ) (q : ι → ℝ) : ℂ :=
  (starRingEnd ℂ) (c s) * (Complex.exp (-(Complex.I * K * phase (A s) (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s))) * fringe K R η (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s))

omit [DecidableEq ι] in
theorem hems_cont (K R : ℝ) (η : ι → ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (s : ℝ) : Continuous (hems K R η q₀ p M c A s) := by
  have := cut₁_cont R
  have := cut₂_cont R
  unfold hems fringe phase bend far
  fun_prop

omit [DecidableEq ι] in
theorem hems_out {R : ℝ} (R0 : 0 < R) (K : ℝ) (η : ι → ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (s : ℝ) {q : ι → ℝ} (out : R ^ 2 < far (q - q₀ s)) : hems K R η q₀ p M c A s q = 0 := by
  obtain ⟨-, z₁, z₂⟩ := cut_far R0 out.le
  rw [hems, fringe, z₁, z₂]
  simp

/-- Bounds for the width and the motion of a packet along a history. -/
theorem sizes {η : ι → ℝ} {V : (ι → ℝ) → ℝ} {T : ℝ} {q₀ p : ℝ → ι → ℝ} (y : History η V T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (pk : Packet η V T q₀ p M c A) :
    ∃ b P, 0 ≤ b ∧ 0 ≤ P ∧ ∀ s ∈ Icc 0 T, (∀ i j, ‖(starRingEnd ℂ) (M s i j)‖ ≤ b) ∧ ∀ i, |p s i| ≤ P := by
  have cM : ContinuousOn (fun s => fun i j => M s i j) (Icc 0 T) := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => fun s hs => (pk.width s hs i j).continuousAt.continuousWithinAt
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn cM
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn y.cont_p
  refine ⟨|b|, |P|, abs_nonneg b, abs_nonneg P, fun s hs => ⟨fun i j => ?_, fun i => (norm_le_pi_norm (p s) i).trans ((hP s hs).trans (le_abs_self P))⟩⟩
  rw [Complex.norm_conj]
  exact ((norm_le_pi_norm (M s i) j).trans (norm_le_pi_norm (M s) i)).trans ((hb s hs).trans (le_abs_self b))

/-- **The cut adds nothing at any order.** -/
theorem hems_small (n : ℕ) {η : ι → ℝ} {V : (ι → ℝ) → ℝ} {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (y : History η V T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (pk : Packet η V T q₀ p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ s ∈ Icc 0 T, ‖∫ q, hems K R η q₀ p M c A s q • Ψ q‖ ≤ K * (C / √K ^ n * weight K R q₀ M c Ψ s) := by
  obtain ⟨m, m0, held⟩ := pk.held
  obtain ⟨b, P, b0, P0, hbP⟩ := sizes y pk
  have rm := Real.sqrt_pos.mpr m0
  have e0 : 0 ≤ ∑ i, |η i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have E0 : 0 ≤ fringes R b P η := by unfold fringes; positivity
  refine ⟨fringes R b P η * (√2 / R) ^ n * ((1 + n.factorial) * (2 / √m) ^ n), by positivity, fun K K1 Ψ cΨ s hs => ?_⟩
  have K0 : 0 < K := by linarith
  rw [← mul_assoc]
  refine weigh (weight_cont K q₀ M c cΨ s) (fun q _ => ?_) fun q hq => by rw [hems_out R0 K η q₀ p M c A s hq, zero_smul]
  have e := off_small n K0 R0 m0 (c := (starRingEnd ℂ) (c s)) (A := A s) (p := p s) (N := fun i j => (starRingEnd ℂ) (M s i j)) (x := q - q₀ s) (e := fringe K R η (p s) (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s)) (D := K * fringes R b P η)
    (by rw [grip_hold]; exact held s hs _) (by positivity) (fun h => by obtain ⟨-, z₁, z₂⟩ := cut_near R0 h; rw [fringe, z₁, z₂]; simp) (fun h => by obtain ⟨-, z₁, z₂⟩ := cut_far R0 h; rw [fringe, z₁, z₂]; simp)
    fun h => fringe_le K1 R0 b0 (hbP s hs).1 P0 (hbP s hs).2 h
  rw [Complex.norm_conj, grip_hold] at e
  rw [norm_smul, hems]
  calc _ ≤ _ := mul_le_mul_of_nonneg_right e (norm_nonneg _)
    _ = _ := by ring

section
variable {K R : ℝ} {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} {Ψ : (ι → ℝ) → W} {s : ℝ}

omit [DecidableEq ι] in
/-- A continuous factor times the packet can be added up against the state. -/
theorem adds_up (R0 : 0 < R) (cΨ : Continuous Ψ) {g : (ι → ℝ) → ℂ} (cg : Continuous g) : Integrable fun q => (g q * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q :=
  ((cg.mul (packet_cont K R q₀ p M c A s)).smul cΨ).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (q₀ s) |R|) fun q hq => by rw [packet_out R0 K q₀ p M c A s (ball_far R _ hq), mul_zero, zero_smul])

omit [DecidableEq ι] in
/-- One distance. -/
theorem first_near (K0 : 0 < K) {B : ℝ} (hB : ∀ r : Fin 1 → ι, ‖near K R q₀ p M c A Ψ s r‖ ≤ B) (j : ι) : ‖∫ q, (((q - q₀ s) j : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q‖ ≤ B / √K := by
  have e := near_power K0 R q₀ p M c A Ψ s (fun _ : Fin 1 => j)
  simp only [Finset.univ_unique, Finset.prod_singleton, pow_one] at e
  rw [e]
  exact div_le_div_of_nonneg_right (hB _) (Real.sqrt_nonneg _)

omit [DecidableEq ι] in
/-- Two distances. -/
theorem second_near (K0 : 0 < K) {B : ℝ} (hB : ∀ r : Fin 2 → ι, ‖near K R q₀ p M c A Ψ s r‖ ≤ B) (j k : ι) : ‖∫ q, (((q - q₀ s) j : ℂ) * ((q - q₀ s) k : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q‖ ≤ B / K := by
  have e := near_power K0 R q₀ p M c A Ψ s ![j, k]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sq_sqrt K0.le, Complex.ofReal_mul] at e
  rw [e]
  exact div_le_div_of_nonneg_right (hB _) K0.le

omit [DecidableEq ι] in
/-- The width of the packet against the state, once. -/
theorem bend_near (K0 : 0 < K) (R0 : 0 < R) (cΨ : Continuous Ψ) {B b : ℝ} (b0 : 0 ≤ b) {N : ι → ι → ℂ} (hb : ∀ i j, ‖N i j‖ ≤ b) (hB : ∀ r : Fin 1 → ι, ‖near K R q₀ p M c A Ψ s r‖ ≤ B) (i : ι) :
    ‖∫ q, (bend N (q - q₀ s) i * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q‖ ≤ Fintype.card ι * b * (B / √K) := by
  have e : ∀ q, (bend N (q - q₀ s) i * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q = ∑ j, N i j • (((q - q₀ s) j : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q := fun q => by
    simp only [bend, Finset.sum_mul, Finset.sum_smul, smul_smul, mul_assoc]
  simp only [e]
  have a : ∀ j, Integrable fun q => N i j • (((q - q₀ s) j : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q := fun j => (adds_up R0 cΨ (by fun_prop)).smul (N i j)
  rw [integral_finset_sum _ fun j _ => a j]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ (b * (B / √K)) fun j _ => ?_)).trans_eq (by rw [Finset.card_univ, nsmul_eq_mul]; ring)
  rw [integral_smul, norm_smul]
  exact mul_le_mul (hb i j) (first_near K0 hB j) (norm_nonneg _) b0

omit [DecidableEq ι] in
/-- The width of the packet against the state, twice. -/
theorem bends_near (K0 : 0 < K) (R0 : 0 < R) (cΨ : Continuous Ψ) {B b : ℝ} (b0 : 0 ≤ b) {N : ι → ι → ℂ} (hb : ∀ i j, ‖N i j‖ ≤ b) (hB : ∀ r : Fin 2 → ι, ‖near K R q₀ p M c A Ψ s r‖ ≤ B) (i : ι) :
    ‖∫ q, (bend N (q - q₀ s) i ^ 2 * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q‖ ≤ (Fintype.card ι * b) ^ 2 * (B / K) := by
  have e : ∀ q, (bend N (q - q₀ s) i ^ 2 * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q = ∑ j, ∑ k, (N i j * N i k) • (((q - q₀ s) j : ℂ) * ((q - q₀ s) k : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q := fun q => by
    rw [sq, bend, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul]
    congr 1
    ring
  simp only [e]
  have a : ∀ j k, Integrable fun q => (N i j * N i k) • (((q - q₀ s) j : ℂ) * ((q - q₀ s) k : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q := fun j k => (adds_up R0 cΨ (by fun_prop)).smul (N i j * N i k)
  rw [integral_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ => a j k]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ (Fintype.card ι * (b * b * (B / K))) fun j _ => ?_)).trans_eq (by rw [Finset.card_univ, nsmul_eq_mul]; ring)
  rw [integral_finset_sum _ fun k _ => a j k]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ (b * b * (B / K)) fun k _ => ?_)).trans_eq (by rw [Finset.card_univ, nsmul_eq_mul])
  rw [integral_smul, norm_smul, norm_mul]
  exact mul_le_mul (mul_le_mul (hb i j) (hb i k) (norm_nonneg _) b0) (second_near K0 hB j k) (norm_nonneg _) (by positivity)
end

/-- The parts of the second slopes that the width of the packet gives. -/
noncomputable def turned (K R : ℝ) (η : ι → ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (Ψ : (ι → ℝ) → W) (s : ℝ) : W :=
  ∑ i, (2 * (η i : ℂ) * p s i) • (∫ q, (bend (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s) i * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q)
    + ∑ i, (η i : ℂ) • ∫ q, (bend (fun i j => (starRingEnd ℂ) (M s i j)) (q - q₀ s) i ^ 2 * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q

omit [DecidableEq ι] in
/-- **The second slopes of the packet against the state.** -/
theorem slopes_side {K R : ℝ} (R0 : 0 < R) (η : ι → ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) (s : ℝ) :
    ∫ q, (∑ i, (η i : ℂ) * packet₂ K R q₀ p M c A i s q) • Ψ q = (∫ q, hems K R η q₀ p M c A s q • Ψ q)
      + (-(K : ℂ) ^ 2 * ∑ i, (η i : ℂ) * (p s i : ℂ) ^ 2 - Complex.I * K * ∑ i, (η i : ℂ) * (starRingEnd ℂ) (M s i i)) • told K R q₀ p M c A Ψ s + (-(K : ℂ) ^ 2) • turned K R η q₀ p M c A Ψ s := by
  obtain ⟨N, hN⟩ : ∃ N : ι → ι → ℂ, N = fun i j => (starRingEnd ℂ) (M s i j) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : (ι → ℝ) → ℂ, f = fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q) := ⟨_, rfl⟩
  have up : ∀ {g : (ι → ℝ) → ℂ}, Continuous g → Integrable fun q => (g q * f q) • Ψ q := fun cg => by rw [hf]; exact adds_up R0 cΨ cg
  have cb : ∀ i, Continuous fun q : ι → ℝ => bend N (q - q₀ s) i := fun i => by unfold bend; fun_prop
  have a₀ : Integrable fun q => hems K R η q₀ p M c A s q • Ψ q := ((hems_cont K R η q₀ p M c A s).smul cΨ).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (q₀ s) |R|) fun q hq => by rw [hems_out R0 K η q₀ p M c A s (ball_far R _ hq), zero_smul])
  have a₁ : Integrable fun q => f q • Ψ q := by simpa using up continuous_const (g := fun _ => 1)
  have a₂ : ∀ i, Integrable fun q => (2 * (η i : ℂ) * p s i) • (bend N (q - q₀ s) i * f q) • Ψ q := fun i => (up (cb i)).smul _
  have a₃ : ∀ i, Integrable fun q => (η i : ℂ) • (bend N (q - q₀ s) i ^ 2 * f q) • Ψ q := fun i => (up ((cb i).pow 2)).smul _
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = -(K : ℂ) ^ 2 * ∑ i, (η i : ℂ) * (p s i : ℂ) ^ 2 - Complex.I * K * ∑ i, (η i : ℂ) * N i i := ⟨_, rfl⟩
  have point : ∀ q, (∑ i, (η i : ℂ) * packet₂ K R q₀ p M c A i s q) • Ψ q = hems K R η q₀ p M c A s q • Ψ q + z • f q • Ψ q
      + (-(K : ℂ) ^ 2) • (∑ i, (2 * (η i : ℂ) * p s i) • (bend N (q - q₀ s) i * f q) • Ψ q + ∑ i, (η i : ℂ) • (bend N (q - q₀ s) i ^ 2 * f q) • Ψ q) := fun q => by
    simp only [packet₂]
    rw [sum_wave₂, hf, hz]
    beta_reduce
    rw [mirror, wave, hems, fringe, ← hN]
    have tr : ∀ i, (starRingEnd ℂ) (M s i i) = N i i := fun i => by rw [hN]
    simp only [tr, smul_smul, ← Finset.sum_smul, ← add_smul]
    congr 1
    have e1 : ∑ i, 2 * (η i : ℂ) * p s i * (bend N (q - q₀ s) i * ((starRingEnd ℂ) (c s) * (Complex.exp (-(Complex.I * K * phase (A s) (p s) N (q - q₀ s))) * (cut R (far (q - q₀ s)) : ℂ)))) = 2 * (∑ i, (η i : ℂ) * p s i * bend N (q - q₀ s) i) * ((starRingEnd ℂ) (c s) * (Complex.exp (-(Complex.I * K * phase (A s) (p s) N (q - q₀ s))) * (cut R (far (q - q₀ s)) : ℂ))) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, (η i : ℂ) * (bend N (q - q₀ s) i ^ 2 * ((starRingEnd ℂ) (c s) * (Complex.exp (-(Complex.I * K * phase (A s) (p s) N (q - q₀ s))) * (cut R (far (q - q₀ s)) : ℂ)))) = (∑ i, (η i : ℂ) * bend N (q - q₀ s) i ^ 2) * ((starRingEnd ℂ) (c s) * (Complex.exp (-(Complex.I * K * phase (A s) (p s) N (q - q₀ s))) * (cut R (far (q - q₀ s)) : ℂ))) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2]
    ring
  have b₁ : Integrable fun q => z • f q • Ψ q := a₁.smul z
  have b₂ : Integrable fun q => hems K R η q₀ p M c A s q • Ψ q + z • f q • Ψ q := a₀.add b₁
  have b₃ : Integrable fun q => ∑ i, (2 * (η i : ℂ) * p s i) • (bend N (q - q₀ s) i * f q) • Ψ q := integrable_finset_sum _ fun i _ => a₂ i
  have b₄ : Integrable fun q => ∑ i, (η i : ℂ) • (bend N (q - q₀ s) i ^ 2 * f q) • Ψ q := integrable_finset_sum _ fun i _ => a₃ i
  have b₅ : Integrable fun q => (-(K : ℂ) ^ 2) • (∑ i, (2 * (η i : ℂ) * p s i) • (bend N (q - q₀ s) i * f q) • Ψ q + ∑ i, (η i : ℂ) • (bend N (q - q₀ s) i ^ 2 * f q) • Ψ q) := (b₃.add b₄).smul _
  simp only [point]
  rw [integral_add b₂ b₅, integral_add a₀ b₁, integral_smul, integral_smul, integral_add b₃ b₄, integral_finset_sum _ fun i _ => a₂ i, integral_finset_sum _ fun i _ => a₃ i]
  simp only [integral_smul]
  rw [turned, told, hz, hN, hf]

/-- **The constraint against the state.** What breaks the equation of Hamilton along a history, times the answer of the state, is what the width of the packet, the slopes of the potential and the energy of the content add. This is exact. -/
theorem balance [CompleteSpace W] {K : ℝ} (K0 : 0 < K) {η : ι → ℝ} {V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (smooth : ContDiff ℝ 3 V) (ch : Continuous h) {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (y : History η V T q₀ p)
    {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (pk : Packet η V T q₀ p M c A) {Ψ : (ι → ℝ) → W} {Ψ₁ Ψ₂ : ι → (ι → ℝ) → W} (so : Timeless K η along V h Ψ Ψ₁ Ψ₂) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ((∑ i, η i * p s i ^ 2 + V (q₀ s) : ℝ) : ℂ) • told K R q₀ p M c A Ψ s = ((K : ℂ)⁻¹ ^ 2) • (∫ q, hems K R η q₀ p M c A s q • Ψ q) - (Complex.I * (K : ℂ)⁻¹ * ∑ i, (η i : ℂ) * (starRingEnd ℂ) (M s i i)) • told K R q₀ p M c A Ψ s - turned K R η q₀ p M c A Ψ s
      - (∫ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) • times W (V q - given V (q₀ s) 1 (q - q₀ s)) (Ψ q)) - (2 * (K : ℂ)⁻¹) • ∫ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) • h q (Ψ q) := by
  have cΨ := so.cont
  have b := both so (good smooth R0 K y pk) hs
  rw [slopes_side R0 η q₀ p M c A cΨ s] at b
  have cf := packet_cont K R q₀ p M c A s
  have small : ∀ {g : (ι → ℝ) → W}, Continuous g → Integrable fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q) • g q := fun cg =>
    (cf.smul cg).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (q₀ s) |R|) fun q hq => by rw [packet_out R0 K q₀ p M c A s (ball_far R _ hq), zero_smul])
  have g1 : ∀ q, given V (q₀ s) 1 (q - q₀ s) = V (q₀ s) := fun q => by rw [given, Finset.sum_range_one, iteratedFDeriv_zero_apply]; simp
  simp only [g1, times_apply]
  have cV := smooth.continuous
  have a₁ : Integrable fun q => (starRingEnd ℂ) (packet K R q₀ p M c A s q) • ((V q - V (q₀ s) : ℝ) : ℂ) • Ψ q := small ((Complex.continuous_ofReal.comp (cV.sub continuous_const)).smul cΨ)
  have a₂ := small cΨ
  have a₃ := small (ch.clm_apply cΨ)
  have point : ∀ q, ((K : ℂ) ^ 2 * (V q : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • Ψ q + (2 * (K : ℂ) * (starRingEnd ℂ) (packet K R q₀ p M c A s q)) • h q (Ψ q)
      = (K : ℂ) ^ 2 • ((starRingEnd ℂ) (packet K R q₀ p M c A s q) • ((V q - V (q₀ s) : ℝ) : ℂ) • Ψ q) + ((K : ℂ) ^ 2 * V (q₀ s)) • ((starRingEnd ℂ) (packet K R q₀ p M c A s q) • Ψ q) + (2 * (K : ℂ)) • ((starRingEnd ℂ) (packet K R q₀ p M c A s q) • h q (Ψ q)) := fun q => by
    simp only [smul_smul, ← add_smul]
    congr 2
    push_cast
    ring
  have b₁ : Integrable fun q => (K : ℂ) ^ 2 • ((starRingEnd ℂ) (packet K R q₀ p M c A s q) • ((V q - V (q₀ s) : ℝ) : ℂ) • Ψ q) := a₁.smul _
  have b₂ : Integrable fun q => ((K : ℂ) ^ 2 * V (q₀ s)) • ((starRingEnd ℂ) (packet K R q₀ p M c A s q) • Ψ q) := a₂.smul _
  have b₃ : Integrable fun q => (2 * (K : ℂ)) • ((starRingEnd ℂ) (packet K R q₀ p M c A s q) • h q (Ψ q)) := a₃.smul _
  have b₄ : Integrable fun q => (K : ℂ) ^ 2 • ((starRingEnd ℂ) (packet K R q₀ p M c A s q) • ((V q - V (q₀ s) : ℝ) : ℂ) • Ψ q) + ((K : ℂ) ^ 2 * V (q₀ s)) • ((starRingEnd ℂ) (packet K R q₀ p M c A s q) • Ψ q) := b₁.add b₂
  simp only [point] at b
  rw [integral_add b₄ b₃, integral_add b₁ b₂, integral_smul, integral_smul, integral_smul] at b
  obtain ⟨F, hF⟩ : ∃ F, F = told K R q₀ p M c A Ψ s := ⟨_, rfl⟩
  have hF' : ∫ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) • Ψ q = F := by rw [hF, told]
  rw [hF', ← hF] at b
  rw [← hF]
  obtain ⟨X, hX⟩ : ∃ X, X = ∫ q, hems K R η q₀ p M c A s q • Ψ q := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = turned K R η q₀ p M c A Ψ s := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = ∫ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) • ((V q - V (q₀ s) : ℝ) : ℂ) • Ψ q := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∫ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) • h q (Ψ q) := ⟨_, rfl⟩
  rw [← hX, ← hY, ← hU, ← hQ] at b
  rw [← hX, ← hY, ← hU, ← hQ]
  have K2 : (K : ℂ) ≠ 0 := by exact_mod_cast K0.ne'
  have b' := congrArg (fun x => ((K : ℂ)⁻¹ ^ 2) • x) b
  simp only [smul_add, smul_smul] at b'
  have e1 : (K : ℂ)⁻¹ ^ 2 * (K : ℂ) ^ 2 = 1 := by field_simp
  have e2 : (K : ℂ)⁻¹ ^ 2 * (2 * (K : ℂ)) = 2 * (K : ℂ)⁻¹ := by field_simp
  have e3 : (K : ℂ)⁻¹ ^ 2 * -(K : ℂ) ^ 2 = -1 := by field_simp
  have e4 : (K : ℂ)⁻¹ ^ 2 * ((K : ℂ) ^ 2 * V (q₀ s)) = V (q₀ s) := by field_simp
  have e5 : (K : ℂ)⁻¹ ^ 2 * (-(K : ℂ) ^ 2 * ∑ i, (η i : ℂ) * (p s i : ℂ) ^ 2 - Complex.I * K * ∑ i, (η i : ℂ) * (starRingEnd ℂ) (M s i i)) = -(∑ i, (η i : ℂ) * (p s i : ℂ) ^ 2) - Complex.I * (K : ℂ)⁻¹ * ∑ i, (η i : ℂ) * (starRingEnd ℂ) (M s i i) := by field_simp
  rw [e1, e2, e3, e4, e5, one_smul] at b'
  have e6 : ((∑ i, η i * p s i ^ 2 + V (q₀ s) : ℝ) : ℂ) = ∑ i, (η i : ℂ) * (p s i : ℂ) ^ 2 + V (q₀ s) := by push_cast; rfl
  have goal : ((K : ℂ)⁻¹ ^ 2) • X + (-(∑ i, (η i : ℂ) * (p s i : ℂ) ^ 2) - Complex.I * (K : ℂ)⁻¹ * ∑ i, (η i : ℂ) * (starRingEnd ℂ) (M s i i)) • F + (-1 : ℂ) • Y - (U + (V (q₀ s) : ℂ) • F + (2 * (K : ℂ)⁻¹) • Q) = 0 := sub_eq_zero.mpr b'
  rw [e6, ← sub_eq_zero, ← neg_eq_zero, ← goal]
  module

/-- **A state without time contains only true histories.** Take any motion of the heavy variables under Hamilton's equations, also one that breaks the equation of Hamilton `∑ η p² + V = 0`, which in relativity is Friedmann's equation. How much it breaks it, times the answer of the state on this history, is at most `C / √K` times the neighbours of the answer, and a part that falls with any power of `1 / √K`. -/
theorem only_true [CompleteSpace W] (n : ℕ) {η : ι → ℝ} {V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (smooth : ContDiff ℝ (n + 3 : ℕ) V) (smooth' : ContDiff ℝ (n + 1 : ℕ) h) {T R : ℝ} (R0 : 0 < R)
    {q₀ p : ℝ → ι → ℝ} (y : History η V T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (pk : Packet η V T q₀ p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ (Ψ : (ι → ℝ) → W) (Ψ₁ Ψ₂ : ι → (ι → ℝ) → W), Timeless K η along V h Ψ Ψ₁ Ψ₂ → ∀ s ∈ Icc 0 T,
      ∀ B, 0 ≤ B → (∀ j ≤ n + 2, ∀ r : Fin j → ι, ‖near K R q₀ p M c A Ψ s r‖ ≤ B) → |∑ i, η i * p s i ^ 2 + V (q₀ s)| * ‖told K R q₀ p M c A Ψ s‖ ≤ C / √K * B + C / √K ^ (n + 1) * weight K R q₀ M c Ψ s := by
  have smooth3 : ContDiff ℝ 3 V := smooth.of_le (by exact_mod_cast (by omega : 3 ≤ n + 3))
  have smooth1 : ContDiff ℝ (n + 1 : ℕ) V := smooth.of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 3))
  obtain ⟨b, P, b0, P0, hbP⟩ := sizes y pk
  obtain ⟨C₁, C₁0, h₁⟩ := part (times W) (a := 1) (n := n) (by omega) smooth1 R0 y.cont pk
  obtain ⟨C₂, C₂0, h₂⟩ := part (ContinuousLinearMap.id ℝ (W →L[ℂ] W)) (a := 0) (n := n) (by omega) smooth' R0 y.cont pk
  obtain ⟨C₃, C₃0, h₃⟩ := hems_small (W := W) (n + 1) R0 y pk
  obtain ⟨e, he⟩ : ∃ e, e = ∑ i, |η i| := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨d, hd⟩ : ∃ d, d = Fintype.card ι * b := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  refine ⟨e * b + 2 * e * P * d + e * d ^ 2 + C₁ + 2 * C₂ + C₃, by positivity, fun K K1 Ψ Ψ₁ Ψ₂ so s hs B B0 hB => ?_⟩
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  have rK1 : 1 ≤ √K := Real.one_le_sqrt.mpr K1
  have sK : √K * √K = K := Real.mul_self_sqrt K0.le
  have KK : K⁻¹ ≤ 1 / √K := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le rK (by nlinarith)
  have K1' : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ K1
  have Ki : 0 ≤ K⁻¹ := by positivity
  have nK : ‖(K : ℂ)⁻¹‖ = K⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos K0]
  obtain ⟨hb, hP⟩ := hbP s hs
  have w0 := weight_nonneg K R q₀ M c Ψ s
  obtain ⟨w, hw⟩ : ∃ w, w = weight K R q₀ M c Ψ s / √K ^ (n + 1) := ⟨_, rfl⟩
  have w0' : 0 ≤ w := by rw [hw]; positivity
  obtain ⟨β, hβ⟩ : ∃ β, β = B / √K := ⟨_, rfl⟩
  have β0 : 0 ≤ β := by rw [hβ]; positivity
  have KB : K⁻¹ * B ≤ β := by rw [hβ, div_eq_mul_one_div, mul_comm B]; exact mul_le_mul_of_nonneg_right KK B0
  have F : ‖told K R q₀ p M c A Ψ s‖ ≤ B := by rw [← near_told K R q₀ p M c A Ψ s Fin.elim0]; exact hB 0 (by omega) _
  have tr : ‖∑ i, (η i : ℂ) * (starRingEnd ℂ) (M s i i)‖ ≤ e * b := by
    rw [he, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb i i) (abs_nonneg _)
  have t₁ : ‖((K : ℂ)⁻¹ ^ 2) • ∫ q, hems K R η q₀ p M c A s q • Ψ q‖ ≤ C₃ * w := by
    rw [norm_smul, norm_pow, nK]
    calc _ ≤ K⁻¹ ^ 2 * (K * (C₃ / √K ^ (n + 1) * weight K R q₀ M c Ψ s)) := mul_le_mul_of_nonneg_left (h₃ K K1 Ψ so.cont s hs) (by positivity)
      _ = K⁻¹ * (C₃ * w) := by rw [hw]; field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) K1'
  have t₂ : ‖(Complex.I * (K : ℂ)⁻¹ * ∑ i, (η i : ℂ) * (starRingEnd ℂ) (M s i i)) • told K R q₀ p M c A Ψ s‖ ≤ e * b * β := by
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, one_mul, nK]
    calc _ ≤ K⁻¹ * (e * b) * B := by gcongr
      _ = e * b * (K⁻¹ * B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left KB (by positivity)
  have t₃ : ‖turned K R η q₀ p M c A Ψ s‖ ≤ 2 * e * P * d * β + e * d ^ 2 * β := by
    rw [turned]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) ((norm_sum_le _ _).trans ?_))
    · rw [he, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have x := bend_near (A := A) (c := c) (p := p) K0 R0 so.cont b0 hb (fun r => hB 1 (by omega) r) i
      rw [← hd, ← hβ] at x
      have n1 : ‖2 * (η i : ℂ) * (p s i : ℂ)‖ ≤ 2 * |η i| * P := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hP i) (by positivity)
      rw [norm_smul]
      exact (mul_le_mul n1 x (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [he, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have x := bends_near (A := A) (c := c) (p := p) K0 R0 so.cont b0 hb (fun r => hB 2 (by omega) r) i
      rw [← hd] at x
      have x' : d ^ 2 * (B / K) ≤ d ^ 2 * β := mul_le_mul_of_nonneg_left (by rw [div_eq_inv_mul]; exact KB) (by positivity)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (x.trans x') (abs_nonneg _)).trans_eq (by ring)
  have t₄ : ‖∫ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) • times W (V q - given V (q₀ s) 1 (q - q₀ s)) (Ψ q)‖ ≤ C₁ * β + C₁ * w := by
    refine (h₁ K K1 Ψ so.cont s hs B B0 fun j _ jn r => hB j (by omega) r).trans_eq ?_
    rw [hβ, hw, pow_one]
    ring
  have t₅ : ‖(2 * (K : ℂ)⁻¹) • ∫ q, (starRingEnd ℂ) (packet K R q₀ p M c A s q) • h q (Ψ q)‖ ≤ 2 * C₂ * β + 2 * C₂ * w := by
    have x := h₂ K K1 Ψ so.cont s hs B B0 fun j _ jn r => hB j (by omega) r
    have g : ∀ q, given h (q₀ s) 0 (q - q₀ s) = 0 := fun q => by rw [given, Finset.sum_range_zero]
    simp only [g, sub_zero, ContinuousLinearMap.id_apply, pow_zero, div_one] at x
    have x' : C₂ / √K ^ (n + 1) * weight K R q₀ M c Ψ s = C₂ * w := by rw [hw]; ring
    rw [x'] at x
    rw [norm_smul, norm_mul, Complex.norm_ofNat, nK]
    calc _ ≤ 2 * K⁻¹ * (C₂ * B + C₂ * w) := mul_le_mul_of_nonneg_left x (by positivity)
      _ = 2 * C₂ * (K⁻¹ * B) + 2 * C₂ * (K⁻¹ * w) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left KB (by positivity)) (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left w0' K1') (by positivity))
  have all := balance K0 smooth3 smooth'.continuous R0 y pk so hs
  have n0 : |∑ i, η i * p s i ^ 2 + V (q₀ s)| * ‖told K R q₀ p M c A Ψ s‖ = ‖((∑ i, η i * p s i ^ 2 + V (q₀ s) : ℝ) : ℂ) • told K R q₀ p M c A Ψ s‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  rw [n0, all]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add t₁ t₂)) t₃)) t₄)) t₅).trans ?_)
  have l : ∀ C : ℝ, C / √K * B + C / √K ^ (n + 1) * weight K R q₀ M c Ψ s = C * β + C * w := fun C => by rw [hβ, hw]; ring
  rw [l]
  have p₁ : 0 ≤ C₃ * β := by positivity
  have p₂ : 0 ≤ (e * b + 2 * e * P * d + e * d ^ 2) * w := by positivity
  nlinarith

#print axioms hems_cont
#print axioms hems_out
#print axioms sizes
#print axioms hems_small
#print axioms adds_up
#print axioms first_near
#print axioms second_near
#print axioms bend_near
#print axioms bends_near
#print axioms slopes_side
#print axioms balance
#print axioms only_true
end Truehistory
