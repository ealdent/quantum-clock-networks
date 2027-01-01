import Clockacts

/- **Two questions one after the other, and two memories.**

Any matter `Z` moves by unitary steps `U i`. It is asked two questions, the first at the step `i₁` and the second at the later step `i₂`. Each answer is written into a memory by a unitary. Nothing is projected and no state is replaced. Then one looks once, at any later step, at what the memories show.

**What is proved.** At the start `Z` is in the state `z` and both memories are blank (`blank`).
* `write`: writing is unitary. The part of the state that belongs to the answer `a` moves the memory on by `a + 1` places, so a blank memory shows `a + 1` afterwards.
* `blank_first`: before the step `i₁` both memories are blank.
* `shows_one`: from the step `i₁` until the step `i₂` the first memory shows `a` with the weight `‖P a (U … z)‖²`, and the second one is blank.
* `shows_both`: from the step `i₂` on the memories show `a` and `b` with the weight `‖Q b (U … (P a (U … z)))‖²`. This is the rule of quantum theory for two questions one after the other, in the right order. `both_all`: these weights add up to `‖z‖²`.

**What this does not show.** The memories are ideal and are put in by hand, and so is the writing. That a written answer counts as an answer that was found is the usual assumption and is not derived. -/
namespace Twomemories
open scoped InnerProductSpace
open Clockacts (done done_zero done_next)
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] {k l : ℕ}

/-- The rest with two memories. The first one is blank (`0`) or shows one of `k` answers, and the second one is blank or shows one of `l` answers. A state is a list of states of `Z`, one for each pair. -/
abbrev Kept (k l : ℕ) (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] := PiLp 2 (fun _ : Fin (k + 1) × Fin (l + 1) => Z)

/-- **A question with finitely many answers.** `P a` is the part of the state that belongs to the answer `a`. The parts are orthogonal projections and add up to the state. -/
structure Question (P : Fin k → Z →L[ℂ] Z) : Prop where
  self : ∀ a u v, ⟪P a u, v⟫_ℂ = ⟪u, P a v⟫_ℂ
  twice : ∀ a b u, P a (P b u) = if a = b then P b u else 0
  all : ∀ u, ∑ a, P a u = u

/-- The squares of the parts add up to the square of the state. -/
theorem Question.parts {P : Fin k → Z →L[ℂ] Z} (h : Question P) (u : Z) : ∑ a, ‖P a u‖ ^ 2 = ‖u‖ ^ 2 := by
  have sq : ∀ u : Z, ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := fun u => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have e : ∀ a, ⟪P a u, P a u⟫_ℂ = ⟪u, P a u⟫_ℂ := fun a => by rw [h.self, h.twice, if_pos rfl]
  have : ((∑ a, ‖P a u‖ ^ 2 : ℝ) : ℂ) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [sq, e]
    rw [← inner_sum, h.all]
  exact_mod_cast this

/-- **Writing an answer into a memory.** On the part `P a` of the state the memory with the places `0, …, k` is moved on by `a + 1` places, around. So a blank memory shows `a + 1` afterwards. `s` says which place is read for each place and each answer. -/
noncomputable def shiftMap (P : Fin k → Z →L[ℂ] Z) {ι : Type*} [Fintype ι] (s : Fin k → ι ≃ ι) : PiLp 2 (fun _ : ι => Z) →ₗ[ℂ] PiLp 2 (fun _ : ι => Z) where
  toFun w := WithLp.toLp 2 fun x => ∑ a, P a (w (s a x))
  map_add' v w := PiLp.ext fun x => by
    show ∑ a, P a (v (s a x) + w (s a x)) = ∑ a, P a (v (s a x)) + ∑ a, P a (w (s a x))
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => map_add _ _ _
  map_smul' c w := PiLp.ext fun x => by
    show ∑ a, P a (c • w (s a x)) = c • ∑ a, P a (w (s a x))
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

theorem shiftMap_at (P : Fin k → Z →L[ℂ] Z) {ι : Type*} [Fintype ι] (s : Fin k → ι ≃ ι) (w : PiLp 2 (fun _ : ι => Z)) (x : ι) : shiftMap P s w x = ∑ a, P a (w (s a x)) := rfl

theorem Question.pick {P : Fin k → Z →L[ℂ] Z} (h : Question P) (b : Fin k) (v : Fin k → Z) : P b (∑ a, P a (v a)) = P b (v b) := by
  rw [map_sum, Finset.sum_eq_single b (fun a _ ne => by rw [h.twice, if_neg ne.symm]) (fun n => absurd (Finset.mem_univ b) n), h.twice, if_pos rfl]

theorem shiftMap_norm {P : Fin k → Z →L[ℂ] Z} (h : Question P) {ι : Type*} [Fintype ι] (s : Fin k → ι ≃ ι) (w : PiLp 2 (fun _ : ι => Z)) : ‖shiftMap P s w‖ = ‖w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  calc ∑ x, ‖shiftMap P s w x‖ ^ 2 = ∑ x, ∑ b, ‖P b (w (s b x))‖ ^ 2 := Finset.sum_congr rfl fun x _ => by
        rw [shiftMap_at, ← h.parts]; exact Finset.sum_congr rfl fun b _ => by rw [h.pick b fun a => w (s a x)]
    _ = ∑ b, ∑ x, ‖P b (w x)‖ ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Equiv.sum_comp (s b) fun x => ‖P b (w x)‖ ^ 2
    _ = ∑ x, ‖w x‖ ^ 2 := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => h.parts _

theorem shiftMap_back {P : Fin k → Z →L[ℂ] Z} (h : Question P) {ι : Type*} [Fintype ι] (s : Fin k → ι ≃ ι) (w : PiLp 2 (fun _ : ι => Z)) : shiftMap P s (shiftMap P (fun a => (s a).symm) w) = w := PiLp.ext fun x => by
  show ∑ b, P b (∑ a, P a (w ((s a).symm (s b x)))) = w x
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (h.all (w x))
  rw [h.pick b fun a => w ((s a).symm (s b x)), Equiv.symm_apply_apply]

/-- The writing as a unitary. -/
noncomputable def write {P : Fin k → Z →L[ℂ] Z} (h : Question P) {ι : Type*} [Fintype ι] (s : Fin k → ι ≃ ι) : PiLp 2 (fun _ : ι => Z) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : ι => Z) :=
  LinearIsometryEquiv.ofSurjective ⟨shiftMap P s, shiftMap_norm h s⟩ fun w => ⟨_, shiftMap_back h s w⟩

theorem write_at {P : Fin k → Z →L[ℂ] Z} (h : Question P) {ι : Type*} [Fintype ι] (s : Fin k → ι ≃ ι) (w : PiLp 2 (fun _ : ι => Z)) (x : ι) : write h s w x = ∑ a, P a (w (s a x)) := rfl

/-! ### The course of the rest with its two memories -/

section course
variable (U : ℤ → Z ≃ₗᵢ[ℂ] Z)

/-- What happens to `Z` between the step `s` and the step `i`: the steps `U (s + 1)`, …, `U i`. -/
noncomputable def between (s i : ℤ) : Z ≃ₗᵢ[ℂ] Z := (done U s).symm.trans (done U i)

theorem between_none (s : ℤ) (z : Z) : between U s s z = z := (done U s).apply_symm_apply z

theorem between_next (s i : ℤ) (z : Z) : between U s (i + 1) z = U (i + 1) (between U s i z) := done_next U i _

theorem between_done (s i : ℤ) (z : Z) : between U s i (done U s z) = done U i z := congrArg (done U i) ((done U s).symm_apply_apply z)

/-- A step of `Z` alone. The memories stay as they are. -/
noncomputable def free (k l : ℕ) (u : Z ≃ₗᵢ[ℂ] Z) : Kept k l Z ≃ₗᵢ[ℂ] Kept k l Z := LinearIsometryEquiv.piLpCongrRight 2 fun _ => u

theorem free_at (u : Z ≃ₗᵢ[ℂ] Z) (w : Kept k l Z) (x : Fin (k + 1) × Fin (l + 1)) : free k l u w x = u (w x) := rfl

/-- Steps in which nothing is written are steps of `Z` alone. -/
theorem done_free {W : ℤ → Kept k l Z ≃ₗᵢ[ℂ] Kept k l Z} {s i : ℤ} (hs : s ≤ i) (h : ∀ j, s < j → j ≤ i → W j = free k l (U j)) (w : Kept k l Z) : done W i w = free k l (between U s i) (done W s w) := by
  induction i, hs using Int.le_induction with
  | base => exact PiLp.ext fun x => (between_none U s _).symm
  | succ i hi ih =>
    rw [done_next, ih fun j a b => h j a (by omega), h (i + 1) (by omega) le_rfl]
    exact PiLp.ext fun x => (between_next U s i _).symm

/-- The same for the steps before the step zero. -/
theorem done_before {W : ℤ → Kept k l Z ≃ₗᵢ[ℂ] Kept k l Z} {i : ℤ} (hi : i ≤ 0) (h : ∀ j ≤ 0, W j = free k l (U j)) (w : Kept k l Z) : done W i w = free k l (done U i) w := by
  induction i, hi using Int.le_induction_down with
  | base => exact PiLp.ext fun x => rfl
  | pred i hi ih =>
    have a := done_next W (i - 1) w
    rw [sub_add_cancel, ih, h i hi] at a
    refine ((free k l (U i)).injective ?_).symm
    rw [← a]
    refine PiLp.ext fun x => ?_
    have b := done_next U (i - 1) (w x)
    rw [sub_add_cancel] at b
    exact b.symm

variable {P : Fin k → Z →L[ℂ] Z} {Q : Fin l → Z →L[ℂ] Z} (hP : Question P) (hQ : Question Q)

/-- The answer to the first question is written into the first memory. On the part `P a` of the state the first memory goes on by `a + 1` places. So a memory that was blank shows `a + 1`. -/
noncomputable def write₁ (l : ℕ) : Kept k l Z ≃ₗᵢ[ℂ] Kept k l Z := write hP fun a => (Equiv.subRight a.succ).prodCongr (Equiv.refl _)

/-- The answer to the second question is written into the second memory in the same way. -/
noncomputable def write₂ (k : ℕ) : Kept k l Z ≃ₗᵢ[ℂ] Kept k l Z := write hQ fun b => (Equiv.refl _).prodCongr (Equiv.subRight b.succ)

theorem write₁_at (w : Kept k l Z) (x : Fin (k + 1) × Fin (l + 1)) : write₁ hP l w x = ∑ a, P a (w (x.1 - a.succ, x.2)) := rfl

theorem write₂_at (w : Kept k l Z) (x : Fin (k + 1) × Fin (l + 1)) : write₂ hQ k w x = ∑ b, Q b (w (x.1, x.2 - b.succ)) := rfl

/-- **The steps.** At each step `i` the matter `Z` moves by `U i`. At the step `i₁` the answer to the first question is then written into the first memory, and at the step `i₂` the answer to the second question into the second memory. -/
noncomputable def recording (i₁ i₂ : ℤ) (i : ℤ) : Kept k l Z ≃ₗᵢ[ℂ] Kept k l Z :=
  if i = i₁ then (free k l (U i)).trans (write₁ hP l) else if i = i₂ then (free k l (U i)).trans (write₂ hQ k) else free k l (U i)

/-- `Z` is in the state `z`, and both memories are blank. -/
noncomputable def blank (k l : ℕ) (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] : Z →L[ℂ] Kept k l Z :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (k + 1) × Fin (l + 1) => Z)).symm : (Fin (k + 1) × Fin (l + 1) → Z) →L[ℂ] Kept k l Z) ∘L ContinuousLinearMap.single ℂ (fun _ : Fin (k + 1) × Fin (l + 1) => Z) (0, 0)

theorem blank_at (z : Z) (x : Fin (k + 1) × Fin (l + 1)) : blank k l Z z x = if x = (0, 0) then z else 0 := by
  show (Pi.single (0, 0) z : Fin (k + 1) × Fin (l + 1) → Z) x = _
  rw [Pi.single_apply]

variable {i₁ i₂ : ℤ} (h₁ : 0 < i₁) (h₂ : i₁ < i₂)
include h₁ h₂

/-- **Before the first step of writing both memories are blank**, and `Z` has moved by its own steps. -/
theorem at_first {i : ℤ} (h : i < i₁) (w : Kept k l Z) : done (recording U hP hQ i₁ i₂) i w = free k l (done U i) w := by
  have same : ∀ j < i₁, recording U hP hQ i₁ i₂ j = free k l (U j) := fun j hj => by rw [recording, if_neg (by omega), if_neg (by omega)]
  rcases le_total 0 i with i0 | i0
  · exact done_free U i0 (fun j _ hj => same j (by omega)) w
  · exact done_before U i0 (fun j hj => same j (by omega)) w

/-- At the step `i₁` and until the step `i₂`. -/
theorem at_middle {i : ℤ} (h : i₁ ≤ i) (h' : i < i₂) (w : Kept k l Z) : done (recording U hP hQ i₁ i₂) i w = free k l (between U i₁ i) (write₁ hP l (free k l (done U i₁) w)) := by
  rw [done_free U h (fun j a b => by rw [recording, if_neg (by omega), if_neg (by omega)]) w]
  congr 1
  have a := done_next (recording U hP hQ i₁ i₂) (i₁ - 1) w
  have s : recording U hP hQ i₁ i₂ i₁ = (free k l (U i₁)).trans (write₁ hP l) := by rw [recording, if_pos rfl]
  rw [sub_add_cancel, at_first U hP hQ h₁ h₂ (i := i₁ - 1) (by omega), s] at a
  rw [a]
  refine congrArg (write₁ hP l) ?_
  refine PiLp.ext fun x => ?_
  have b := done_next U (i₁ - 1) (w x)
  rw [sub_add_cancel] at b
  exact b.symm

/-- From the step `i₂` on. -/
theorem at_last {i : ℤ} (h : i₂ ≤ i) (w : Kept k l Z) : done (recording U hP hQ i₁ i₂) i w = free k l (between U i₂ i) (write₂ hQ k (free k l (between U i₁ i₂) (write₁ hP l (free k l (done U i₁) w)))) := by
  rw [done_free U h (fun j a b => by rw [recording, if_neg (by omega), if_neg (by omega)]) w]
  congr 1
  have a := done_next (recording U hP hQ i₁ i₂) (i₂ - 1) w
  have s : recording U hP hQ i₁ i₂ i₂ = (free k l (U i₂)).trans (write₂ hQ k) := by rw [recording, if_neg (by omega), if_pos rfl]
  rw [sub_add_cancel, at_middle U hP hQ h₁ h₂ (i := i₂ - 1) (by omega) (by omega), s] at a
  rw [a]
  refine congrArg (write₂ hQ k) ?_
  refine PiLp.ext fun x => ?_
  have b := between_next U i₁ (i₂ - 1) (write₁ hP l (free k l (done U i₁) w) x)
  rw [sub_add_cancel] at b
  exact b.symm

/-- **Before the first question** the memories are blank with the whole weight. -/
theorem blank_first {i : ℤ} (h : i < i₁) (z : Z) : ‖done (recording U hP hQ i₁ i₂) i (blank k l Z z) (0, 0)‖ = ‖z‖ := by
  rw [at_first U hP hQ h₁ h₂ h, free_at, LinearIsometryEquiv.norm_map, blank_at, if_pos rfl]

omit h₁ h₂ in
/-- What the first memory shows after the first question. -/
theorem first_written (z : Z) (a : Fin k) (c : Fin (l + 1)) : write₁ hP l (free k l (done U i₁) (blank k l Z z)) (a.succ, c) = if c = 0 then P a (done U i₁ z) else 0 := by
  rw [write₁_at, Finset.sum_eq_single a]
  · rw [free_at, blank_at, sub_self]
    by_cases h : c = 0
    · rw [if_pos (by rw [h]), if_pos h]
    · rw [if_neg (fun e => h (Prod.ext_iff.mp e).2), if_neg h, map_zero, map_zero]
  · intro b _ ne
    rw [free_at, blank_at, if_neg (fun e => ne (Fin.succ_injective k (sub_eq_zero.mp (Prod.ext_iff.mp e).1).symm)), map_zero, map_zero]
  · exact fun n => absurd (Finset.mem_univ a) n

/-- **Between the two questions** the first memory shows `a` with the weight that quantum theory gives for the first question, and the second memory is blank. -/
theorem shows_one {i : ℤ} (h : i₁ ≤ i) (h' : i < i₂) (z : Z) (a : Fin k) : ‖done (recording U hP hQ i₁ i₂) i (blank k l Z z) (a.succ, 0)‖ = ‖P a (done U i₁ z)‖ := by
  rw [at_middle U hP hQ h₁ h₂ h h', free_at, LinearIsometryEquiv.norm_map, first_written, if_pos rfl]

/-- **After both questions** the two memories show `a` and `b` with the weight that quantum theory gives for two questions one after the other. -/
theorem shows_both {i : ℤ} (h : i₂ ≤ i) (z : Z) (a : Fin k) (b : Fin l) : ‖done (recording U hP hQ i₁ i₂) i (blank k l Z z) (a.succ, b.succ)‖ = ‖Q b (between U i₁ i₂ (P a (done U i₁ z)))‖ := by
  rw [at_last U hP hQ h₁ h₂ h, free_at, LinearIsometryEquiv.norm_map, write₂_at, Finset.sum_eq_single b]
  · rw [free_at, first_written, if_pos (sub_self _)]
  · intro c _ ne
    rw [free_at, first_written, if_neg (fun e => ne (Fin.succ_injective l (sub_eq_zero.mp e).symm)), map_zero, map_zero]
  · exact fun n => absurd (Finset.mem_univ b) n

omit h₁ h₂ in
/-- **The weights for both answers add up to the whole.** -/
theorem both_all (hP : Question P) (hQ : Question Q) (z : Z) : ∑ a, ∑ b, ‖Q b (between U i₁ i₂ (P a (done U i₁ z)))‖ ^ 2 = ‖z‖ ^ 2 := by
  simp only [hQ.parts, LinearIsometryEquiv.norm_map, hP.parts]

end course

/-! ### Asking what the memories show -/

/-- **The question whether the memories show `x`.** -/
noncomputable def memories (x : Fin (k + 1) × Fin (l + 1)) : Kept k l Z →L[ℂ] Kept k l Z :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (k + 1) × Fin (l + 1) => Z)).symm : (Fin (k + 1) × Fin (l + 1) → Z) →L[ℂ] Kept k l Z) ∘L ContinuousLinearMap.single ℂ (fun _ : Fin (k + 1) × Fin (l + 1) => Z) x ∘L PiLp.proj 2 (fun _ : Fin (k + 1) × Fin (l + 1) => Z) x

theorem memories_at (x : Fin (k + 1) × Fin (l + 1)) (w : Kept k l Z) (y : Fin (k + 1) × Fin (l + 1)) : memories x w y = if y = x then w x else 0 := by
  show (Pi.single x (w x) : Fin (k + 1) × Fin (l + 1) → Z) y = _
  rw [Pi.single_apply]

/-- The answer is the weight of the part in which they show it. -/
theorem memories_inner (x : Fin (k + 1) × Fin (l + 1)) (w : Kept k l Z) : (⟪w, memories x w⟫_ℂ).re = ‖w x‖ ^ 2 := by
  rw [PiLp.inner_apply, Finset.sum_eq_single x (fun y _ ne => by rw [memories_at, if_neg ne, inner_zero_right]) (fun n => absurd (Finset.mem_univ x) n), memories_at, if_pos rfl, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem memories_le (x : Fin (k + 1) × Fin (l + 1)) : ‖memories (Z := Z) x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [memories_at]
  split_ifs with h
  · rw [h]
  · rw [norm_zero]; exact norm_nonneg _

/-- A state with blank memories is what it says for blank memories. -/
theorem memories_blank (z : Z) : memories (0, 0) (blank k l Z z) = blank k l Z z := PiLp.ext fun y => by
  rw [memories_at, blank_at, blank_at, if_pos rfl]

theorem blank_of {w : Kept k l Z} (h : memories (0, 0) w = w) : w = blank k l Z (w (0, 0)) := PiLp.ext fun y => by
  conv_lhs => rw [← h]
  rw [memories_at, blank_at]

#print axioms Question.parts
#print axioms shiftMap_at
#print axioms Question.pick
#print axioms shiftMap_norm
#print axioms shiftMap_back
#print axioms write_at
#print axioms between_none
#print axioms between_next
#print axioms between_done
#print axioms free_at
#print axioms done_free
#print axioms done_before
#print axioms write₁_at
#print axioms write₂_at
#print axioms blank_at
#print axioms at_first
#print axioms at_middle
#print axioms at_last
#print axioms blank_first
#print axioms first_written
#print axioms shows_one
#print axioms shows_both
#print axioms both_all
#print axioms memories_at
#print axioms memories_inner
#print axioms memories_le
#print axioms memories_blank
#print axioms blank_of
end Twomemories
