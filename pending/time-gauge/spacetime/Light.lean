import Round
import Table
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/- The motions that keep a round cone are the moves of relativity. -/
namespace Light
open Matrix Set Later Round

variable {m : ℕ}

/-- One axis for time and m for space. -/
def sign (m : ℕ) : Fin (m + 1) → ℝ := Fin.cons 1 fun _ => -1

theorem sign_unit (i : Fin (m + 1)) : sign m i * sign m i = 1 := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [sign]

/-- What a signal at unit speed can reach. -/
def cone (m : ℕ) : Set (Fin (m + 1) → ℝ) := {x | 0 ≤ x 0 ∧ ∑ i : Fin m, x i.succ ^ 2 ≤ x 0 ^ 2}

/-- One unit along an axis. -/
local notation "ax" i:max => (Pi.single i 1 : Fin (_ + 1) → ℝ)

/-- The interval: time squared less distance squared. -/
noncomputable def form : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, sign m i * x i * y i)
    (fun x x' y => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp; ring)
    (fun c x y => by rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp; ring)
    (fun x y y' => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp; ring)
    (fun c x y => by rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp; ring)

theorem form_apply (x y : Fin (m + 1) → ℝ) : form x y = ∑ i, sign m i * x i * y i := rfl

theorem form_self (x : Fin (m + 1) → ℝ) : form x x = x 0 ^ 2 - ∑ i : Fin m, x i.succ ^ 2 := by
  rw [form_apply, Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp [sign, sq]

theorem form_symm (x y : Fin (m + 1) → ℝ) : form x y = form y x := by
  rw [form_apply, form_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem form_single (i : Fin (m + 1)) (y : Fin (m + 1) → ℝ) : form (ax i) y = sign m i * y i := by
  rw [form_apply, Finset.sum_eq_single i (fun j _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]
  simp

theorem cone_form (x : Fin (m + 1) → ℝ) : x ∈ cone m ↔ 0 ≤ x 0 ∧ 0 ≤ form x x := by
  rw [form_self, sub_nonneg]; rfl

/-- A motion that keeps the cone does not take a light ray off the cone. -/
theorem ray {A : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)} (K : Keeps A (cone m)) {x : Fin (m + 1) → ℝ}
    (first : 0 ≤ x 0) (null : form x x = 0) : form x (A x) = 0 := by
  obtain ⟨T, t0, dT, inv, still, stay⟩ := K.flow
  have hx : x ∈ cone m := (cone_form x).mpr ⟨first, null.ge⟩
  have d : HasDerivAt (fun s => form (T s x) (T s x)) (form (A x) x + form x (A x)) 0 := by
    have h : HasDerivAt (fun s => ∑ i, sign m i * T s x i * T s x i)
        (∑ i, (sign m i * A (T 0 x) i * T 0 x i + sign m i * T 0 x i * A (T 0 x) i)) 0 :=
      HasDerivAt.fun_sum fun i _ => ((coord (dT x 0) i).const_mul _).mul (coord (dT x 0) i)
    rw [t0, Finset.sum_add_distrib] at h
    exact h
  have low : IsLocalMin (fun s => form (T s x) (T s x)) 0 := Filter.Eventually.of_forall fun s => by
    show form (T 0 x) (T 0 x) ≤ form (T s x) (T s x)
    rw [t0, null]
    exact ((cone_form _).mp (stay s x hx)).2
  have := low.hasDerivAt_eq_zero d
  rw [form_symm (A x) x] at this
  linarith

/-- **A motion that keeps the cone is a rescaling and a motion that keeps
    the interval.** -/
theorem scaled {A : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)} (K : Keeps A (cone m)) (i j : Fin (m + 1)) :
    form (ax i) (A (ax j)) + form (ax j) (A (ax i)) =
      2 * form (ax 0) (A (ax 0)) * form (ax i) (ax j) := by
  have own : ∀ i : Fin (m + 1), form (ax i) (ax i) = sign m i := fun i => by
    rw [form_single]; simp
  have off : ∀ i j : Fin (m + 1), i ≠ j → form (ax i) (ax j) = 0 := fun i j h => by
    rw [form_single, Pi.single_eq_of_ne h, mul_zero]
  have s0 : sign m 0 = 1 := rfl
  have s1 : ∀ i : Fin m, sign m i.succ = -1 := fun i => rfl
  have plus : ∀ i : Fin m, form (ax 0 + ax i.succ) (A (ax 0 + ax i.succ)) = 0 :=
    fun i => ray K (by simp) (by
      simp only [map_add, LinearMap.add_apply, own, off _ _ (Fin.succ_ne_zero i), off _ _ (Fin.succ_ne_zero i).symm,
        s0, s1]
      ring)
  have minus : ∀ i : Fin m,
      form (ax 0 - ax i.succ) (A (ax 0 - ax i.succ)) = 0 :=
    fun i => ray K (by simp) (by
      simp only [map_sub, LinearMap.sub_apply, own, off _ _ (Fin.succ_ne_zero i), off _ _ (Fin.succ_ne_zero i).symm,
        s0, s1]
      ring)
  have both : ∀ i j : Fin m, i ≠ j →
      form (ax 0 + (3 / 5 : ℝ) • ax i.succ + (4 / 5 : ℝ) • ax j.succ)
        (A (ax 0 + (3 / 5 : ℝ) • ax i.succ + (4 / 5 : ℝ) • ax j.succ)) = 0 :=
    fun i j ne => ray K
      (by simp) (by
        have ne' : i.succ ≠ j.succ := fun h => ne (Fin.succ_injective _ h)
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, own, off _ _ (Fin.succ_ne_zero i),
          off _ _ (Fin.succ_ne_zero i).symm, off _ _ (Fin.succ_ne_zero j), off _ _ (Fin.succ_ne_zero j).symm,
          off _ _ ne', off _ _ ne'.symm, s0, s1, smul_eq_mul]
        ring)
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul] at plus minus both
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [own, s0]; ring
    · rw [off _ _ (Fin.succ_ne_zero j).symm]
      linarith [plus j, minus j]
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [off _ _ (Fin.succ_ne_zero i)]
      linarith [plus i, minus i]
    · by_cases h : i = j
      · subst h
        rw [own, s1]
        linarith [plus i, minus i]
      · rw [off _ _ fun e => h (Fin.succ_injective _ e)]
        linarith [both i j h, plus i, minus i, plus j, minus j]

/-- A motion is zero if the interval sees nothing of it. -/
theorem blind (M : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ))
    (h : ∀ i j, form (ax i) (M (ax j)) = 0) : M = 0 := by
  refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
  funext i
  have h1 := h i j
  rw [form_single] at h1
  have h2 := sign_unit i
  show M (ax j) i = 0
  linear_combination sign m i * h1 - M (ax j) i * h2

/-- The move that turns the axes i and j into each other and keeps the
    interval: a rotation if both are space, a boost if one is time. -/
noncomputable def rot (i j : Fin (m + 1)) : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun := Table.turn (sign m) i j
  map_add' x y := by funext r; simp only [Table.turn, Pi.add_apply]; ring
  map_smul' c x := by funext r; simp only [Table.turn, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem rot_apply (i j : Fin (m + 1)) (x : Fin (m + 1) → ℝ) : rot i j x = Table.turn (sign m) i j x := rfl

theorem rot_same (i : Fin (m + 1)) : rot i i = (0 : (Fin (m + 1) → ℝ) →ₗ[ℝ] _) := by
  refine LinearMap.ext fun x => funext fun r => ?_
  show Table.turn (sign m) i i x r = 0
  unfold Table.turn; ring

theorem rot_skew (i j : Fin (m + 1)) (x y : Fin (m + 1) → ℝ) : form x (rot i j y) + form y (rot i j x) = 0 := by
  have e : ∀ x y, form x (rot i j y) = x i * sign m i * (sign m j * y j) - x j * sign m j * (sign m i * y i) :=
    fun x y => by
      rw [form_apply]
      simp only [rot_apply, Table.turn, Table.δ, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single i (fun r _ h => by rw [if_neg h]; ring) (by simp), if_pos rfl]; ring
      · rw [Finset.sum_eq_single j (fun r _ h => by rw [if_neg h]; ring) (by simp), if_pos rfl]; ring
  rw [e, e]; ring

/-- The commutator of two such moves is a third. -/
theorem rot_comm {i j k : Fin (m + 1)} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    rot i k ∘ₗ rot k j - rot k j ∘ₗ rot i k = sign m k • rot i j := by
  refine LinearMap.ext fun x => funext fun r => ?_
  show Table.turn (sign m) i k (Table.turn (sign m) k j x) r - Table.turn (sign m) k j (Table.turn (sign m) i k x) r =
    sign m k * Table.turn (sign m) i j x r
  simp only [Table.turn, Table.δ, if_neg ij, if_neg ij.symm, if_neg ik, if_neg ik.symm, if_neg jk, if_neg jk.symm,
    if_true]
  ring

/-- Every motion that keeps the interval is made of these moves. -/
theorem made (K : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ))
    (skew : ∀ i j, form (ax i) (K (ax j)) + form (ax j) (K (ax i)) = 0) :
    K = ∑ i, ∑ j, (sign m j * K (ax j) i / 2) • rot i j := by
  refine LinearMap.pi_ext' fun s => LinearMap.ext_ring ?_
  funext r
  show K (ax s) r = (∑ i, ∑ j, (sign m j * K (ax j) i / 2) • rot i j) (ax s) r
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rot_apply,
    Table.turn, mul_sub, Finset.sum_sub_distrib]
  have a : ∑ i, ∑ j, sign m j * K (ax j) i / 2 *
      (Table.δ r i * (sign m j * (ax s) j)) = sign m s * K (ax s) r / 2 * sign m s := by
    rw [Finset.sum_eq_single r (fun i _ h => Finset.sum_eq_zero fun j _ => by
      unfold Table.δ; rw [if_neg (Ne.symm h)]; ring) (by simp),
      Finset.sum_eq_single s (fun j _ h => by rw [Pi.single_eq_of_ne h]; ring) (by simp)]
    unfold Table.δ; rw [if_pos rfl, Pi.single_eq_same]; ring
  have b : ∑ i, ∑ j, sign m j * K (ax j) i / 2 *
      (Table.δ r j * (sign m i * (ax s) i)) = sign m r * K (ax r) s / 2 * sign m s := by
    rw [Finset.sum_eq_single s (fun i _ h => Finset.sum_eq_zero fun j _ => by
      rw [Pi.single_eq_of_ne h]; ring) (by simp),
      Finset.sum_eq_single r (fun j _ h => by unfold Table.δ; rw [if_neg (Ne.symm h)]; ring) (by simp)]
    unfold Table.δ; rw [if_pos rfl, Pi.single_eq_same]; ring
  rw [a, b]
  have h := skew s r
  rw [form_single, form_single] at h
  linear_combination ((1 / 2 : ℝ) * sign m r) * h - (1 / 2 : ℝ) * K (ax s) r * sign_unit r
    - (1 / 2 : ℝ) * K (ax s) r * sign_unit s

/-- **The motions are exactly the moves of relativity.** A set of motions
    that keep the cone, closed under commutators, without a pure rescaling
    and with at least one for each pair of differences, is the set of
    rotations and boosts. -/
theorem lorentz (two : 2 ≤ m) (S : Submodule ℝ ((Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)))
    (keep : ∀ A ∈ S, Keeps A (cone m)) (pure : LinearMap.id ∉ S)
    (closed : ∀ A ∈ S, ∀ B ∈ S, A ∘ₗ B - B ∘ₗ A ∈ S)
    (count : Fintype.card (Pairs (m + 1)) ≤ Module.finrank ℝ S) :
    (∀ i j, rot i j ∈ S) ∧ ∀ A ∈ S, A = ∑ i, ∑ j, (sign m j * A (ax j) i / 2) • rot i j := by
  have split : ∀ A ∈ S, ∀ r : ℝ, ∀ i j,
      form (ax i) ((A + r • LinearMap.id : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) (ax j)) +
        form (ax j) ((A + r • LinearMap.id : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) (ax i)) =
      2 * (form (ax 0) (A (ax 0)) + r) * form (ax i) (ax j) :=
    fun A hA r i j => by
      have := scaled (keep A hA) i j
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul, smul_eq_mul]
      rw [form_symm (ax j) (ax i)]
      linarith
  have unscaled : ∀ A ∈ S, ∀ r : ℝ, A + r • LinearMap.id = 0 → A = 0 ∧ r = 0 := fun A hA r zero => by
    have r0 : r = 0 := by
      by_contra ne
      refine pure ?_
      have : LinearMap.id = (-r⁻¹) • A := by
        rw [eq_neg_of_add_eq_zero_left zero, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ ne, one_smul]
      rw [this]
      exact S.smul_mem _ hA
    subst r0
    exact ⟨by simpa using zero, rfl⟩
  let Θ : ((Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) →ₗ[ℝ] (ℝ × (Pairs (m + 1) → ℝ)) :=
    { toFun := fun A => (form (ax 0) (A (ax 0)),
        fun p => form (ax p.1.1) (A (ax p.1.2)))
      map_add' := fun A B => by simp only [LinearMap.add_apply, map_add]; rfl
      map_smul' := fun r A => by simp only [LinearMap.smul_apply, map_smul]; rfl }
  have rest : ∀ M : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ),
      (∀ i j, form (ax i) (M (ax j)) + form (ax j) (M (ax i)) = 0) →
      (∀ p : Pairs (m + 1), form (ax p.1.1) (M (ax p.1.2)) = 0) → M = 0 := fun M sk h =>
    blind M fun i j => by
      rcases lt_trichotomy i j with l | l | l
      · exact h ⟨(i, j), l⟩
      · subst l; linarith [sk i i]
      · linarith [sk i j, h ⟨(j, i), l⟩]
  have full : ∀ K : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ),
      (∀ x y, form x (K y) + form y (K x) = 0) → ∃ A ∈ S, ∃ r : ℝ, A + r • LinearMap.id = K := fun K sk => by
    obtain ⟨A, hA, r, h⟩ := fill S Θ
      (by rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card]; omega)
      (fun A hA r h => by
        have h0 : form (ax 0) (A (ax 0)) + r = 0 := by
          have := congrArg Prod.fst h
          change form _ ((A + r • LinearMap.id : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) _) = 0 at this
          rw [LinearMap.add_apply, map_add, LinearMap.smul_apply, map_smul, LinearMap.id_apply] at this
          simp only [form_single] at this ⊢
          simpa [sign] using this
        exact unscaled A hA r (rest _ (fun i j => by rw [split A hA, h0]; ring)
          fun p => congrFun (congrArg Prod.snd h) p)) (Θ K)
    refine ⟨A, hA, r, sub_eq_zero.mp (rest _ (fun i j => ?_) fun p => ?_)⟩
    · have h0 : form (ax 0) (A (ax 0)) + r = 0 := by
        have h1 := congrArg Prod.fst h
        change form _ ((A + r • LinearMap.id : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) _) = form _ (K _) at h1
        have h2 := sk (ax 0) (ax 0)
        rw [LinearMap.add_apply, map_add, LinearMap.smul_apply, map_smul, LinearMap.id_apply,
          show form (ax 0) (K (ax 0)) = 0 by linarith] at h1
        simp only [form_single] at h1 ⊢
        simpa [sign] using h1
      have h1 := split A hA r i j
      rw [h0] at h1
      have h2 := sk (ax i) (ax j)
      simp only [LinearMap.sub_apply, map_sub]
      linarith
    · have := congrFun (congrArg Prod.snd h) p
      change form _ ((A + r • LinearMap.id : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) _) = form _ (K _) at this
      rw [LinearMap.sub_apply, map_sub, this, sub_self]
  have all : ∀ i j, rot i j ∈ S := fun i j => by
    by_cases ij : i = j
    · subst ij; rw [rot_same]; exact S.zero_mem
    obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), k ∉ ({i, j} : Finset (Fin (m + 1))) := by
      by_contra h
      push_neg at h
      have h1 := Finset.card_le_card (fun k _ => h k : (Finset.univ : Finset (Fin (m + 1))) ⊆ {i, j})
      have h2 := Finset.card_le_two (a := i) (b := j)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      omega
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨A, hA, r, ha⟩ := full _ (rot_skew i k)
    obtain ⟨B, hB, s, hb⟩ := full _ (rot_skew k j)
    have e : A ∘ₗ B - B ∘ₗ A = sign m k • rot i j := by
      rw [← rot_comm ij (Ne.symm hk.1) (Ne.symm hk.2), ← ha, ← hb]
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.id_apply, map_add, map_smul]
      module
    have := S.smul_mem (sign m k) (closed A hA B hB)
    rwa [e, smul_smul, sign_unit, one_smul] at this
  refine ⟨all, fun A hA => ?_⟩
  let c := form (ax 0) (A (ax 0))
  let K := A + (-c) • LinearMap.id
  have sk : ∀ i j, form (ax i) (K (ax j)) + form (ax j) (K (ax i)) = 0 :=
    fun i j => by rw [split A hA]; ring
  have hK : K ∈ S := by
    rw [made K sk]
    exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (all i j)
  have c0 : c = 0 := (unscaled (A - K) (S.sub_mem hA hK) (-c) (by simp only [K]; module)).2 |> neg_eq_zero.mp
  have : K = A := by simp only [K, c0]; simp
  rw [this] at sk
  exact made A sk

#print axioms ray
#print axioms scaled
#print axioms rot_skew
#print axioms rot_comm
#print axioms made
#print axioms lorentz
end Light
