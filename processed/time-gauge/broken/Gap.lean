import Model

/- The symmetry between directions cannot be broken a little. Of the idle
   constraints, which turn directions and speeds into each other, either all
   hold or at least two are lost. -/
namespace Gap
open Finset Light Model

variable {m : ℕ}

/-- The constraint that turns the directions i and j into each other. -/
noncomputable def S (i j : Fin (m + 1)) : Skew m := ⟨rot i j, rot_skew i j⟩

theorem flip (φ : Skew m →ₗ[ℝ] ℝ) (i j : Fin (m + 1)) : φ (S i j) = - φ (S j i) := by
  have : S i j = (-1 : ℝ) • S j i := by
    refine Subtype.ext (LinearMap.ext fun v => funext fun r => ?_)
    show Table.turn _ i j v r = -1 * Table.turn _ j i v r
    unfold Table.turn; ring
  rw [this, map_smul, smul_eq_mul, neg_one_mul]

theorem S_comm {i j k : Fin (m + 1)} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    comm (S i k) (S k j) = Light.sign m k • S i j := Subtype.ext (rot_comm ij ik jk)

/-- Every idle constraint is a sum of these. -/
theorem spread (h : Skew m) :
    h = (2 : ℝ)⁻¹ • ∑ i, ∑ j, (Light.sign m j * h.1 (Pi.single j 1) i) • S i j := by
  have e : ∀ i j, Light.sign m i * h.1 (Pi.single j 1) i + Light.sign m j * h.1 (Pi.single i 1) j = 0 := fun i j => by
    have := h.2 (Pi.single i 1) (Pi.single j 1)
    rwa [form_single, form_single] at this
  have u := sign_unit (m := m)
  refine Subtype.ext (LinearMap.ext fun v => funext fun k => ?_)
  have ex : h.1 v k = ∑ j, v j * h.1 (Pi.single j 1) k := by
    conv_lhs => rw [show v = ∑ j, v j • (Pi.single j 1 : Fin (m + 1) → ℝ) from by
      funext r; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum, Finset.sum_apply]
    exact sum_congr rfl fun j _ => by rw [map_smul]; rfl
  have val : ((2 : ℝ)⁻¹ • ∑ i, ∑ j, (Light.sign m j * h.1 (Pi.single j 1) i) • S i j).1 v k =
      2⁻¹ * ∑ i, ∑ j, Light.sign m j * h.1 (Pi.single j 1) i * Table.turn (Light.sign m) i j v k := by
    simp only [Submodule.coe_smul, Submodule.coe_sum, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    rfl
  rw [val, ex]
  have one : ∑ i, ∑ j, Light.sign m j * h.1 (Pi.single j 1) i * (Table.δ k i * (Light.sign m j * v j)) =
      ∑ j, v j * h.1 (Pi.single j 1) k := by
    rw [sum_eq_single k (fun i _ n => sum_eq_zero fun j _ => by unfold Table.δ; rw [if_neg (Ne.symm n)]; ring) (by simp)]
    refine sum_congr rfl fun j _ => ?_
    unfold Table.δ; rw [if_pos rfl]; linear_combination (v j * h.1 (Pi.single j 1) k) * u j
  have two : ∑ i, ∑ j, Light.sign m j * h.1 (Pi.single j 1) i * (Table.δ k j * (Light.sign m i * v i)) =
      - ∑ j, v j * h.1 (Pi.single j 1) k := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single k (fun j _ n => by unfold Table.δ; rw [if_neg (Ne.symm n)]; ring) (by simp)]
    unfold Table.δ; rw [if_pos rfl]
    linear_combination (Light.sign m k * v i) * e i k - (v i * h.1 (Pi.single i 1) k) * u k
  simp only [Table.turn, mul_sub, sum_sub_distrib]
  rw [one, two]; ring

theorem comm_two (a b c : Skew m) (A B C : ℝ) : comm (B • a + (-A) • b) (C • b + (-B) • c) =
    (B * C) • comm a b + (-(B * B)) • comm a c + (A * B) • comm b c := by
  refine Subtype.ext (LinearMap.ext fun v => funext fun r => ?_)
  show (comm _ _).1 v r = (B * C) * (comm a b).1 v r + (-(B * B)) * (comm a c).1 v r + (A * B) * (comm b c).1 v r
  have e : ∀ (x y : ℝ) (f g : Skew m) (w : Fin (m + 1) → ℝ), (x • f + y • g).1 w = x • f.1 w + y • g.1 w := fun _ _ _ _ _ => rfl
  simp only [comm_apply, e, map_add, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Three directions at a time. -/
theorem triple {φ : Skew m →ₗ[ℝ] ℝ} (closed : ∀ x y, φ x = 0 → φ y = 0 → φ (comm x y) = 0) {i j k : Fin (m + 1)}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    φ (S k i) * (Light.sign m i * φ (S j k) ^ 2 + Light.sign m j * φ (S k i) ^ 2 + Light.sign m k * φ (S i j) ^ 2) = 0 := by
  have h := closed (φ (S k i) • S j k + (-φ (S j k)) • S k i) (φ (S i j) • S k i + (-φ (S k i)) • S i j)
    (by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring)
    (by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring)
  have swap : comm (S j k) (S i j) = (-1 : ℝ) • comm (S i j) (S j k) := by
    refine Subtype.ext (LinearMap.ext fun v => funext fun r => ?_)
    show (comm _ _).1 v r = -1 * (comm _ _).1 v r
    simp only [comm_apply, Pi.sub_apply]; ring
  rw [comm_two, S_comm ij.symm jk ik, swap, S_comm ik ij jk.symm, S_comm jk.symm ik.symm ij.symm] at h
  simp only [map_add, map_smul, smul_eq_mul] at h
  rw [flip φ j i, flip φ i k, flip φ k j] at h
  linear_combination -h

theorem all_three {φ : Skew m →ₗ[ℝ] ℝ} (closed : ∀ x y, φ x = 0 → φ y = 0 → φ (comm x y) = 0) {i j k : Fin (m + 1)}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Light.sign m i * φ (S j k) ^ 2 + Light.sign m j * φ (S k i) ^ 2 + Light.sign m k * φ (S i j) ^ 2 = 0 := by
  by_contra n
  have h1 := (mul_eq_zero.mp (triple closed ij ik jk)).resolve_right n
  have h2 := (mul_eq_zero.mp (triple closed jk ij.symm ik.symm)).resolve_right fun e => n (by linear_combination e)
  have h3 := (mul_eq_zero.mp (triple closed ik.symm jk.symm ij)).resolve_right fun e => n (by linear_combination e)
  exact n (by rw [h1, h2, h3]; ring)

/-- **All or at least two fewer.** Suppose that the idle constraints that hold
    are those with φ = 0, where φ is linear, so that at most one independent
    constraint is lost, and that their commutators hold as well. If space has
    three or more dimensions, all idle constraints hold. -/
theorem gap (three : 3 ≤ m) (φ : Skew m →ₗ[ℝ] ℝ) (closed : ∀ x y, φ x = 0 → φ y = 0 → φ (comm x y) = 0) : φ = 0 := by
  have time : Light.sign m 0 = 1 := rfl
  have place : ∀ j : Fin m, Light.sign m j.succ = -1 := fun j => rfl
  -- two directions in space
  have space : ∀ i j : Fin m, i ≠ j → φ (S i.succ j.succ) = 0 := fun i j ij => by
    obtain ⟨k, hk⟩ : ∃ k : Fin m, k ∉ ({i, j} : Finset (Fin m)) := by
      by_contra h
      push_neg at h
      have := (card_le_card fun k _ => h k : (univ : Finset (Fin m)).card ≤ _).trans (card_insert_le i {j})
      rw [card_univ, Fintype.card_fin, card_singleton] at this
      omega
    rw [mem_insert, mem_singleton, not_or] at hk
    have h := all_three closed ((Fin.succ_injective _).ne ij) ((Fin.succ_injective _).ne (Ne.symm hk.1))
      ((Fin.succ_injective _).ne (Ne.symm hk.2))
    rw [place, place, place] at h
    refine (pow_eq_zero_iff two_ne_zero).mp ?_
    linarith [sq_nonneg (φ (S j.succ k.succ)), sq_nonneg (φ (S k.succ i.succ)), sq_nonneg (φ (S i.succ j.succ))]
  -- a direction in space and time
  have speed : ∀ j : Fin m, φ (S 0 j.succ) = 0 := fun j => by
    obtain ⟨k, hk⟩ : ∃ k : Fin m, k ≠ j := by
      have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
      exact exists_ne j
    have h := all_three closed (Fin.succ_ne_zero j).symm (Fin.succ_ne_zero k).symm ((Fin.succ_injective _).ne (Ne.symm hk))
    rw [time, place, place, space j k (Ne.symm hk)] at h
    refine (pow_eq_zero_iff two_ne_zero).mp ?_
    linarith [sq_nonneg (φ (S k.succ 0)), sq_nonneg (φ (S 0 j.succ))]
  have none : ∀ i j, φ (S i j) = 0 := fun i j => by
    have same : ∀ i : Fin (m + 1), φ (S i i) = 0 := fun i => by
      have h := flip φ i i
      linarith
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact same 0
    · exact speed j
    · rw [flip, speed, neg_zero]
    · by_cases e : i = j
      · rw [e]; exact same _
      · exact space i j e
  refine LinearMap.ext fun h => ?_
  rw [spread h, map_smul, map_sum]
  simp only [map_sum, map_smul, none, smul_zero, sum_const_zero, LinearMap.zero_apply]

#print axioms spread
#print axioms triple
#print axioms gap
end Gap
