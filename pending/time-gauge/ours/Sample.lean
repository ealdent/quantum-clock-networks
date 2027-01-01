import Found
import Preferred
import Rivals

/- **The theorems are not empty.** Atoms with two levels that share their quanta evenly, as on the page `Dicke`. Here nobody says that the step down is the hand: each atom has a list with this one operator, and the matrix of all pairs does the rest. -/
namespace Sample
open scoped InnerProductSpace ComplexConjugate ComplexOrder
open Accord Instants OneTime Unasked Found Preferred Dicke ContinuousLinearMap Filter

variable {N : ℕ}

/-- The list of each atom: its step down. -/
noncomputable def steps (N : ℕ) : Fin N → Unit → Pairs N →L[ℂ] Pairs N := fun i _ => low i

theorem mix_steps (z : Fin N → Unit → ℂ) (i : Fin N) : mix (steps N) z i = z i () • low i := by
  simp [mix, steps]

theorem low_big (i : Fin N) : 1 ≤ ‖low i‖ := by
  have h := (low i).le_opNorm (EuclideanSpace.single ({i} : Finset (Fin N)) (1 : ℂ))
  rw [EuclideanSpace.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have := PiLp.norm_apply_le (low i (EuclideanSpace.single ({i} : Finset (Fin N)) (1 : ℂ))) (∅ : Finset (Fin N))
  refine le_trans (le_of_eq ?_) this
  rw [low_apply]
  simp

theorem parts {n : ℕ} (h : n ≤ N) {ω : ℝ} (hω : ω ≠ 0) : Parts (go (N := N) ω) (steps N) ω (together N n) where
  one := together_one h
  rest := (timeless h hω).rest
  runs := hω
  ticks := fun t i _ v => (timeless h hω).ticks t i v
  apart := fun i j hij _ _ => Dicke.separate i j hij
  synth := fun i z => by
    have e : ∑ k, z k • steps N i k = z () • low i := by simp [steps]
    rw [e, norm_smul]
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (low_small i)

theorem anal (i : Fin N) (z : Unit → ℂ) (h : ‖∑ k, z k • steps N i k‖ ≤ 1) : ∑ k, ‖z k‖ ^ 2 ≤ 1 := by
  have e : ∑ k, z k • steps N i k = z () • low i := by simp [steps]
  rw [e, norm_smul] at h
  simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  have : ‖z ()‖ ≤ 1 := by nlinarith [low_big i, norm_nonneg (z ())]
  exact pow_le_one₀ (norm_nonneg _) this

theorem value {n : ℕ} (h : n ≤ N) (hN : 0 < N) : ‖∑ i, mix (steps N) (fun _ _ => 1) i (together N n)‖ ^ 2 = n * (N - n + 1) := by
  have e : mix (steps N) (fun _ _ => 1) = low := funext fun i => by rw [mix_steps, one_smul]
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [e, ← accord_mul, agree h hN, Fintype.card_fin]
  field_simp

/-- **An example for `Parts.emerges`.** With half of the atoms in the upper level and at least `16 K` atoms, the matrix of all pairs gives the hands, and the state is an equal sum of `K` moments. -/
theorem moments {n : ℕ} (hn : 0 < n) {ω : ℝ} (hω : ω ≠ 0) {K : ℕ} (hK : K ≠ 0) (h : 16 * K ≤ 2 * n) :
    ∃ z : Fin (2 * n) → Unit → ℂ, (∀ i, ‖mix (steps (2 * n)) z i‖ ≤ 1) ∧ (1 / 4 : ℝ) ^ 2 ≤ accord (mix (steps (2 * n)) z) (together (2 * n) n) ∧
      Orthonormal ℂ (fun k : Fin K => moment (mix (steps (2 * n)) z) (together (2 * n) n) K (2 * Real.pi * (k : ℕ) / K)) ∧
      together (2 * n) n = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment (mix (steps (2 * n)) z) (together (2 * n) n) K (2 * Real.pi * (k : ℕ) / K) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : (16 * K : ℝ) ≤ 2 * n := by exact_mod_cast h
  obtain ⟨z, z1, z2, z3, z4, -⟩ := (parts (N := 2 * n) (n := n) (by omega) hω).emerges (fun _ _ => 1) (by simp; omega) (ε := 1 / 4) (by norm_num)
    (by
      rw [value (by omega) (by omega)]
      simp only [Fintype.card_fin, Finset.univ_unique, Finset.card_singleton, norm_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_one]
      push_cast
      nlinarith) hK
    (by
      rw [Fintype.card_fin, div_lt_iff₀ (by push_cast; linarith)]
      push_cast
      linarith)
  exact ⟨z, z1, z2, z3, z4⟩

/-- **An example for `criterion`.** Universes with `2 (n + 1)` atoms, half of them in the upper level. The matrix of all pairs keeps the value `N / 4`, so by the criterion hands can be chosen that keep agreeing. -/
theorem keeps : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ z : Fin (2 * (n + 1)) → Unit → ℂ, (∀ i, ‖mix (steps (2 * (n + 1))) z i‖ ≤ 1) ∧ c ≤ accord (mix (steps (2 * (n + 1))) z) (together (2 * (n + 1)) (n + 1)) := by
  refine (criterion (V := fun n => Pairs (2 * (n + 1))) (ι := fun n => Fin (2 * (n + 1))) (α := fun _ => Unit) (fun n => steps (2 * (n + 1))) (fun n => together (2 * (n + 1)) (n + 1))
    (fun n => together_one (by omega)) (fun n => (parts (N := 2 * (n + 1)) (n := n + 1) (by omega) one_ne_zero).synth) one_pos (fun n => anal)).mpr ⟨1 / 4, by norm_num, Eventually.of_forall fun n => ⟨fun _ _ => 1, by simp; positivity, ?_⟩⟩
  rw [value (by omega) (by omega)]
  simp only [Fintype.card_fin, Finset.univ_unique, Finset.card_singleton, norm_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_one]
  push_cast
  nlinarith

theorem real_of_nonneg {z : ℂ} (h : 0 ≤ z) : (1 : ℂ) * z = ‖z‖ := by
  obtain ⟨r, i⟩ := Complex.nonneg_iff.mp h
  have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using i.symm)
  rw [one_mul, e, Complex.norm_real, Real.norm_of_nonneg (by simpa using r)]

/-- **An example for the page `Preferred`.** In this state the steps down with the number one for every atom fit what they show. -/
theorem fits (n : ℕ) : Fits (steps N) (fun _ _ => 1) (together N n) := fun i _ => by
  have e : mix (steps N) (fun _ _ => 1) = low := funext fun i => by rw [mix_steps, one_smul]
  rw [e]
  refine real_of_nonneg ?_
  have t0 : ∀ s : Finset (Fin N), 0 ≤ together N n s := fun s => by
    rw [together_apply]
    split_ifs
    · exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _))
    · exact le_rfl
  have l0 : ∀ (j : Fin N) (s : Finset (Fin N)), 0 ≤ low j (together N n) s := fun j s => by
    rw [low_apply]
    split_ifs
    · exact le_rfl
    · exact t0 _
  have m0 : ∀ s : Finset (Fin N), 0 ≤ mean low (together N n) s := fun s => by
    rw [mean_apply]
    have : (∑ j, low j (together N n)) s = ∑ j, low j (together N n) s := map_sum (EuclideanSpace.proj s : Pairs N →L[ℂ] ℂ) (fun j => low j (together N n)) Finset.univ
    rw [PiLp.smul_apply, this, smul_eq_mul]
    have c : ((Fintype.card (Fin N) : ℂ))⁻¹ = (((Fintype.card (Fin N) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [c]
    exact mul_nonneg (Complex.zero_le_real.mpr (by positivity)) (Finset.sum_nonneg fun j _ => l0 j s)
  rw [steps, PiLp.inner_apply]
  refine Finset.sum_nonneg fun s _ => ?_
  rw [RCLike.inner_apply]
  exact mul_nonneg (l0 i s) (by rw [Complex.conj_eq_iff_real.mpr ⟨_, (Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.mp (m0 s)).2.symm) : mean low (together N n) s = ((mean low (together N n) s).re : ℂ))⟩]; exact m0 s)

/-- **An example for `rates`.** The step down turns at the rate `ω` and the operator that does nothing turns at the rate zero, so they do not agree. -/
theorem still {n : ℕ} (h : n ≤ N) {ω : ℝ} (hω : ω ≠ 0) (i : Fin N) : ⟪low i (together N n), (1 : Pairs N →L[ℂ] Pairs N) (together N n)⟫_ℂ = 0 :=
  rates (together_one h) (timeless h hω).rest hω (fun t v => (timeless h hω).ticks t i v) fun t v => by
    rw [zero_mul, turn, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    rfl

theorem low_high (n : ℕ) (i j : Fin N) : ⟪low i (together N n), high j (together N n)⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [low_apply, high_apply]
  by_cases hi : i ∈ s
  · simp [hi]
  by_cases hj : j ∈ s
  · rw [if_neg hi, if_pos hj, together_apply, together_apply, Finset.card_insert_of_notMem hi, Finset.card_erase_of_mem hj]
    have c : 0 < s.card := Finset.card_pos.mpr ⟨j, hj⟩
    by_cases e : s.card + 1 = n
    · rw [if_pos e, if_neg (by omega)]
      simp
    · rw [if_neg e]
      simp
  · simp [hj]

/-- **An example for `offset` and `mirror`.** The steps down and the steps up never agree across. So the relative zero point of the two crowds is free: turning all steps up by one number changes nothing in the agreement of all pairs. -/
theorem free (n : ℕ) (s : ℂ) (hs : ‖s‖ = 1) :
    (Fintype.card (Fin N ⊕ Fin N) : ℝ) ^ 2 * accord (Sum.elim low fun j => s • high (N := N) j) (together N n) = (Fintype.card (Fin N) : ℝ) ^ 2 * accord low (together N n) + (Fintype.card (Fin N) : ℝ) ^ 2 * accord high (together N n) :=
  offset low high (together N n) (low_high n) s hs

/-- The steps up agree almost as well as the steps down. -/
theorem upward {n : ℕ} (h : n ≤ N) : accord low (together N n) - 1 / Fintype.card (Fin N) ≤ accord high (together N n) := by
  have := mirror (low (N := N)) low_small Dicke.separate (together_one h)
  simpa only [adjoint_low] using this

/-- **An example for `unlinked`.** With all atoms in the upper level the state is a product over the atoms, and the pairs agree with at most `1 / N`. -/
theorem product {ω : ℝ} (hω : ω ≠ 0) : accord low (together N N) ≤ 1 / Fintype.card (Fin N) + 0 := by
  refine unlinked (together_one le_rfl) (timeless le_rfl hω).rest hω low_small (timeless le_rfl hω).ticks le_rfl fun i j hij => ?_
  have a0 : ⟪together N N, low j (together N N)⟫_ℂ = 0 := (timeless le_rfl hω).alone j
  have c0 : ⟪low i (together N N), low j (together N N)⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [low_apply, low_apply]
    by_cases hi : i ∈ s
    · simp [hi]
    by_cases hj : j ∈ s
    · simp [hj]
    rw [if_neg hi, if_neg hj, together_apply, together_apply, Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj]
    have c : (insert j (insert i s)).card ≤ N := by simpa using Finset.card_le_univ (insert j (insert i s))
    rw [Finset.card_insert_of_notMem (by simp [hj, Ne.symm hij]), Finset.card_insert_of_notMem hi] at c
    rw [if_neg (by omega)]
    simp
  rw [a0, c0]
  simp

/-- **An example for `settled` and `fits_of_top`.** One atom in the upper level: no choice agrees better than the step down, so it fits. This example has a single clock, and it only shows that the conditions of the two theorems can be met. -/
theorem lone : Fits (steps 1) (fun _ _ => 1) (together 1 1) := by
  refine fits_of_top (steps 1) (fun _ _ => 1) (together 1 1) (fun _ _ => by simp) fun g hg => ?_
  have e : mix (steps 1) (fun _ _ => 1) = low := funext fun i => by rw [mix_steps, one_smul]
  have v : accord low (together 1 1) = 1 := by
    rw [agree le_rfl one_pos]
    norm_num
  rw [e, v]
  refine accord_le _ (fun i => ?_) (together_one le_rfl)
  rw [mix_steps, norm_smul]
  exact mul_le_one₀ (hg i ()) (norm_nonneg _) (low_small i)

theorem lone_settled (i : Fin 1) {B : Pairs 1 →L[ℂ] Pairs 1} (hB : ‖B‖ ≤ 1) : ‖⟪mean low (together 1 1), B (together 1 1)⟫_ℂ‖ ≤ (⟪mean low (together 1 1), low i (together 1 1)⟫_ℂ).re := by
  refine settled (C := fun _ => {A : Pairs 1 →L[ℂ] Pairs 1 | ‖A‖ ≤ 1}) (fun _ A hA s hs => ?_) (fun j => low_small j) (fun a' ha' => ?_) i hB
  · simpa [norm_smul, hs] using hA
  · have v : accord low (together 1 1) = 1 := by
      rw [agree le_rfl one_pos]
      norm_num
    rw [v]
    exact accord_le _ ha' (together_one le_rfl)

/-- **An example for `few`.** Each atom has the list of its step down and its step up. The two crowds show orthogonal things, each with a strength of at least `1 / 4 - 1 / N`, and two is at most `2 / ε`. -/
theorem two {n : ℕ} (h : 0 < accord low (together (2 * n) n) - 1 / Fintype.card (Fin (2 * n))) :
    (Fintype.card Bool : ℝ) * (accord low (together (2 * n) n) - 1 / Fintype.card (Fin (2 * n))) ≤ 1 * Fintype.card Bool := by
  have up := upward (N := 2 * n) (n := n) (by omega)
  have e : ∀ c : Bool, mix (fun (i : Fin (2 * n)) (k : Bool) => if k then low i else high i) (fun _ k => if k = c then 1 else 0) = if c then low else high := fun c => by
    funext i
    cases c <;> simp [mix]
  refine Rivals.few (fun (i : Fin (2 * n)) (k : Bool) => if k then low i else high i) (Ψ := together (2 * n) n) (fun i k => ?_) zero_le_one (fun (c : Bool) _ k => if k = c then 1 else 0) (fun c i => by cases c <;> simp) (fun c c' hc => ?_) h fun c => ?_
  · have one := together_one (N := 2 * n) (n := n) (by omega)
    cases k
    · have hh : ‖high i‖ ≤ 1 := by rw [← adjoint_low, LinearIsometryEquiv.norm_map]; exact low_small i
      have := (high i).le_of_opNorm_le hh (together (2 * n) n)
      simpa [one] using this
    · have := (low i).le_of_opNorm_le (low_small i) (together (2 * n) n)
      simpa [one] using this
  · rw [e, e]
    have z : ⟪mean low (together (2 * n) n), mean high (together (2 * n) n)⟫_ℂ = 0 := by
      rw [mean_apply, mean_apply, inner_smul_left, inner_smul_right, sum_inner]
      simp [inner_sum, low_high]
    cases c <;> cases c'
    · exact absurd rfl hc
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact inner_eq_zero_symm.mp z
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact z
    · exact absurd rfl hc
  · rw [e]
    cases c
    · simpa using up
    · simp

#print axioms mix_steps
#print axioms low_big
#print axioms parts
#print axioms anal
#print axioms value
#print axioms moments
#print axioms keeps
#print axioms real_of_nonneg
#print axioms fits
#print axioms still
#print axioms low_high
#print axioms free
#print axioms upward
#print axioms product
#print axioms lone
#print axioms lone_settled
#print axioms two
end Sample
