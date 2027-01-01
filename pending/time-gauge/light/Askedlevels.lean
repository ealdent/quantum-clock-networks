import Levelmoves

/- **A body with infinitely many levels is asked for its state within finitely many levels.** A body with finitely many levels can be asked for its state in a basis in which its reduced state is diagonal (`Ownsplit.divides`). A body with infinitely many levels has no finite basis. Here the body is asked within the finite set `S` of its levels, and there is one more answer: outside `S`. The states `r l` are an orthonormal basis of the states within `S`, in which the part of the reduced state within `S` is diagonal (`divides_within`). The answers are the questions `ask`: one for each `r l`, and one for outside. They share out every state (`proj_full`, `proj_adds`). In the answer `r l` the body has the state `r l`. For each quantity `X` of the body the answers show together what the state shows, up to twice the size of `X` times the length of the part outside `S` (`ask_shows`). This error cannot be avoided: what `X` does between the levels within `S` and those outside is lost. -/
namespace Askedlevels
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Friedmann (step step_at)
open Onlyeven (Inside)
open Ownsplit (step_add step_smul step_star cross sum_inside)
open Notalone (step_twice)
open Manylevels Nearlevels

section room
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {ι : Type*} {u : ι → Q} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {F : (Q →L[ℂ] Q) → (V →L[ℂ] V)}

/-- The states within the levels `S`. -/
def room (u : ι → Q) (S : Finset ι) : Submodule ℂ Q := Submodule.span ℂ (u '' (S : Set ι))

instance room_finite (S : Finset ι) : FiniteDimensional ℂ (room u S) := FiniteDimensional.span_of_finite ℂ (S.finite_toSet.image u)

omit [CompleteSpace Q] in
theorem room_within (hu : Orthonormal ℂ u) (S : Finset ι) {v : Q} (hv : v ∈ room u S) : within u S v = v := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨k, hk, rfl⟩
    exact within_level hu (Finset.mem_coe.mp hk)
  · exact map_zero _
  · intro x y _ _ hx hy
    rw [map_add, hx, hy]
  · intro c x _ hx
    rw [map_smul, hx]

omit [CompleteSpace Q] in
theorem within_room (S : Finset ι) (x : Q) : within u S x ∈ room u S := by
  rw [within_at]
  exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩)

/-- **The reduced state within the levels `S`.** It says what the body shows in the state `x` of the whole, as far as the levels `S` go. -/
noncomputable def reducedIn (hF : Inside F) (S : Finset ι) (x : V) : room u S →ₗ[ℂ] room u S where
  toFun v := ⟨∑ k ∈ S, ⟪x, F (step (u k) (v : Q)) x⟫_ℂ • u k, Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩)⟩
  map_add' v v' := Subtype.ext (by simp only [Submodule.coe_add, step_add, hF.add, ContinuousLinearMap.add_apply, inner_add_right, add_smul, Finset.sum_add_distrib])
  map_smul' c v := Subtype.ext (by simp only [Submodule.coe_smul, step_smul, hF.smul, ContinuousLinearMap.smul_apply, inner_smul_right, RingHom.id_apply, mul_smul, Finset.smul_sum])

theorem reducedIn_inner (hu : Orthonormal ℂ u) (hF : Inside F) (S : Finset ι) (x : V) (a v : room u S) : ⟪(a : Q), (reducedIn hF S x v : Q)⟫_ℂ = ⟪x, F (step (a : Q) (v : Q)) x⟫_ℂ := by
  have e : step (a : Q) (v : Q) = ∑ k ∈ S, ⟪(a : Q), u k⟫_ℂ • step (u k) (v : Q) := ContinuousLinearMap.ext fun y => by
    have h : ⟪(a : Q), y⟫_ℂ = ⟪(a : Q), within u S y⟫_ℂ := by
      rw [← adjoint_inner_left, within_star, room_within hu S a.2]
    rw [ContinuousLinearMap.sum_apply]
    simp only [ContinuousLinearMap.smul_apply, step_at, smul_smul]
    rw [← Finset.sum_smul, h, within_at, inner_sum]
    simp only [inner_smul_right, mul_comm]
  rw [e, sum_inside hF, ContinuousLinearMap.sum_apply, inner_sum]
  show ⟪(a : Q), ∑ k ∈ S, ⟪x, F (step (u k) (v : Q)) x⟫_ℂ • u k⟫_ℂ = _
  rw [inner_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right, hF.smul, ContinuousLinearMap.smul_apply, inner_smul_right, mul_comm]

theorem reducedIn_sym (hu : Orthonormal ℂ u) (hF : Inside F) (S : Finset ι) (x : V) : (reducedIn (u := u) hF S x).IsSymmetric := fun v a => by
  rw [Submodule.coe_inner, Submodule.coe_inner, ← inner_conj_symm, reducedIn_inner hu, reducedIn_inner hu, inner_conj_symm, ← adjoint_inner_right, ← hF.star, step_star]

/-- **The states within the levels `S` in which the reduced state is diagonal.** They are orthonormal, they lie within `S`, their questions add up to the question for `S`, and the state `x` shows nothing between two of them. -/
theorem divides_within (hu : Orthonormal ℂ u) (hF : Inside F) (S : Finset ι) (x : V) : ∃ r : Fin (Module.finrank ℂ (room u S)) → Q, Orthonormal ℂ r ∧ (∀ l, within u S (r l) = r l) ∧ ∑ l, step (r l) (r l) = within u S ∧ ∀ l l', l ≠ l' → ⟪x, F (step (r l) (r l')) x⟫_ℂ = 0 := by
  obtain ⟨b, hb⟩ : ∃ b, b = (reducedIn_sym hu hF S x).eigenvectorBasis rfl := ⟨_, rfl⟩
  refine ⟨fun l => (b l : Q), b.orthonormal.comp_linearIsometry (room u S).subtypeₗᵢ, fun l => room_within hu S (b l).2, ?_, fun l l' ne => ?_⟩
  · refine ContinuousLinearMap.ext fun y => ?_
    have rep := congrArg Subtype.val (b.sum_repr' ⟨within u S y, within_room S y⟩)
    rw [Submodule.coe_sum] at rep
    rw [ContinuousLinearMap.sum_apply]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans rep
    show step (b l : Q) (b l : Q) y = _
    rw [step_at, Submodule.coe_smul, Submodule.coe_inner]
    show _ = ⟪(b l : Q), within u S y⟫_ℂ • (b l : Q)
    rw [← adjoint_inner_left, within_star, room_within hu S (b l).2]
  · rw [← reducedIn_inner hu hF S x (b l) (b l'), hb, (reducedIn_sym hu hF S x).apply_eigenvectorBasis rfl, Submodule.coe_smul, inner_smul_right, ← Submodule.coe_inner]
    have o := (reducedIn_sym hu hF S x).eigenvectorBasis rfl |>.orthonormal.2 ne
    rw [o, mul_zero]

end room

section answers
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {ι : Type*} {u : ι → Q} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {F : (Q →L[ℂ] Q) → (V →L[ℂ] V)} {A : Type*} [Fintype A]

/-- **Questions that leave nothing out.** Each question is its own reverse, asking it twice is asking it once, and together the questions are everything. -/
structure Questions (P : A → Q →L[ℂ] Q) : Prop where
  star : ∀ o, adjoint (P o) = P o
  twice : ∀ o, P o * P o = P o
  all : ∑ o, P o = 1

variable {P : A → Q →L[ℂ] Q}

theorem proj_norm (hF : Inside F) (h : Questions P) (o : A) (y : V) : ((‖F (P o) y‖ ^ 2 : ℝ) : ℂ) = ⟪y, F (P o) y⟫_ℂ := by
  rw [← Strength.sq_inner, ← adjoint_inner_right, ← hF.star, h.star, ← ContinuousLinearMap.mul_apply, ← hF.mul, h.twice]

/-- **The answers share out every state**: their squared lengths add up to the squared length of the state. -/
theorem proj_full (hF : Inside F) (h : Questions P) (y : V) : ∑ o, ‖F (P o) y‖ ^ 2 = ‖y‖ ^ 2 := by
  have s : ((∑ o, ‖F (P o) y‖ ^ 2 : ℝ) : ℂ) = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_congr rfl fun o _ => proj_norm hF h o y, ← inner_sum, ← ContinuousLinearMap.sum_apply, ← sum_inside hF, h.all, hF.one, ContinuousLinearMap.one_apply, Strength.sq_inner]
  exact_mod_cast s

/-- The answers add up to the state. -/
theorem proj_adds (hF : Inside F) (h : Questions P) (y : V) : ∑ o, F (P o) y = y := by
  rw [← ContinuousLinearMap.sum_apply, ← sum_inside hF, h.all, hF.one, ContinuousLinearMap.one_apply]

/-- **What the questions do not disturb is shown by the answers together.** -/
theorem proj_keeps (hF : Inside F) (h : Questions P) {Y : V →L[ℂ] V} (com : ∀ o y, F (P o) (Y y) = Y (F (P o) y)) (y : V) : ∑ o, ⟪F (P o) y, Y (F (P o) y)⟫_ℂ = ⟪y, Y y⟫_ℂ := by
  have k : ∀ o, ⟪F (P o) y, Y (F (P o) y)⟫_ℂ = ⟪y, F (P o) (Y y)⟫_ℂ := fun o => by
    rw [← com, ← adjoint_inner_right, ← hF.star, h.star, ← ContinuousLinearMap.mul_apply, ← hF.mul, h.twice]
  rw [Finset.sum_congr rfl fun o _ => k o, ← inner_sum, proj_adds hF h]

/-- **The questions for a body with levels.** One question for each of the states `r l`, and one more: is the body outside the levels `S`? -/
noncomputable def ask (u : ι → Q) (S : Finset ι) {n : ℕ} (r : Fin n → Q) : Option (Fin n) → Q →L[ℂ] Q
  | some l => step (r l) (r l)
  | none => 1 - within u S

omit [CompleteSpace Q] in
theorem within_twice (hu : Orthonormal ℂ u) (S : Finset ι) : within u S * within u S = within u S := ContinuousLinearMap.ext fun x => within_within hu Finset.Subset.rfl x

theorem ask_questions (hu : Orthonormal ℂ u) (S : Finset ι) {n : ℕ} {r : Fin n → Q} (unit : ∀ l, ‖r l‖ = 1) (all : ∑ l, step (r l) (r l) = within u S) : Questions (ask u S r) where
  star o := by
    cases o with
    | some l => exact step_star _ _
    | none =>
      show adjoint (1 - within u S) = 1 - within u S
      rw [← ContinuousLinearMap.star_eq_adjoint, star_sub, star_one, ContinuousLinearMap.star_eq_adjoint, within_star]
  twice o := by
    cases o with
    | some l => exact step_twice (unit l)
    | none =>
      show (1 - within u S) * (1 - within u S) = 1 - within u S
      simp only [mul_sub, sub_mul, mul_one, one_mul, within_twice hu, sub_self, sub_zero]
  all := by
    rw [Fintype.sum_option]
    show (1 - within u S) + ∑ l, step (r l) (r l) = 1
    rw [all, sub_add_cancel]

omit [CompleteSpace Q] in
/-- The question for outside is its own reverse. -/
theorem outer_star [CompleteSpace Q] (S : Finset ι) : adjoint (1 - within u S) = 1 - within u S := by
  rw [← ContinuousLinearMap.star_eq_adjoint, star_sub, star_one, ContinuousLinearMap.star_eq_adjoint, within_star]

omit [CompleteSpace Q] in
/-- Asking twice for outside is asking once. -/
theorem outer_twice (hu : Orthonormal ℂ u) (S : Finset ι) : (1 - within u S) * (1 - within u S) = 1 - within u S := by
  simp only [mul_sub, sub_mul, mul_one, one_mul, within_twice hu, sub_self, sub_zero]

/-- The squared length of the part outside the levels `S` is what the question for outside shows. -/
theorem outer_norm (hu : Orthonormal ℂ u) (hF : Inside F) (S : Finset ι) (y : V) : ((‖F (1 - within u S) y‖ ^ 2 : ℝ) : ℂ) = ⟪y, F (1 - within u S) y⟫_ℂ := by
  rw [← Strength.sq_inner, ← adjoint_inner_right, ← hF.star, outer_star, ← ContinuousLinearMap.mul_apply, ← hF.mul, outer_twice hu]

/-- The questions do not disturb the question for outside. -/
theorem ask_outer (S : Finset ι) {n : ℕ} {r : Fin n → Q} (inS : ∀ l, within u S (r l) = r l) (o : Option (Fin n)) : ask u S r o * (1 - within u S) = (1 - within u S) * ask u S r o := by
  cases o with
  | none => rfl
  | some l =>
    show step (r l) (r l) * (1 - within u S) = (1 - within u S) * step (r l) (r l)
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, step_at, inner_sub_right, map_smul, inS]
    rw [← adjoint_inner_left, within_star, inS, sub_self, zero_smul, sub_self, smul_zero]

/-- Within the levels `S`, the answers show together what the part of the state within `S` shows. -/
theorem inside_shows (hF : Inside F) (S : Finset ι) {n : ℕ} {r : Fin n → Q} (all : ∑ l, step (r l) (r l) = within u S) (x : V) (off : ∀ l l', l ≠ l' → ⟪x, F (step (r l) (r l')) x⟫_ℂ = 0) (X : Q →L[ℂ] Q) :
    ∑ l, ⟪F (step (r l) (r l)) x, F X (F (step (r l) (r l)) x)⟫_ℂ = ⟪F (within u S) x, F X (F (within u S) x)⟫_ℂ := by
  have e : within u S * X * within u S = ∑ i, ∑ j, step (r i) (r i) * X * step (r j) (r j) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, all]
  have l : ∀ i, ⟪F (step (r i) (r i)) x, F X (F (step (r i) (r i)) x)⟫_ℂ = ⟪r i, X (r i)⟫_ℂ * ⟪x, F (step (r i) (r i)) x⟫_ℂ := fun i => by
    rw [← adjoint_inner_right, ← hF.star, step_star, ← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, ← hF.mul, ← hF.mul, cross, hF.smul, ContinuousLinearMap.smul_apply, inner_smul_right]
  have rr : ⟪F (within u S) x, F X (F (within u S) x)⟫_ℂ = ∑ i, ⟪r i, X (r i)⟫_ℂ * ⟪x, F (step (r i) (r i)) x⟫_ℂ := by
    rw [← adjoint_inner_right, ← hF.star, within_star, ← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, ← hF.mul, ← hF.mul, e]
    rw [sum_inside hF, ContinuousLinearMap.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_inside hF, ContinuousLinearMap.sum_apply, inner_sum, Finset.sum_eq_single i]
    · rw [cross, hF.smul, ContinuousLinearMap.smul_apply, inner_smul_right]
    · intro j _ ji
      rw [cross, hF.smul, ContinuousLinearMap.smul_apply, inner_smul_right, off j i ji, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [rr]
  exact Finset.sum_congr rfl fun i _ => l i

/-- **For each quantity of the body the answers show together what the state shows**, up to twice the size of the quantity times the length of the part of the state outside the levels `S`. -/
theorem ask_shows (hu : Orthonormal ℂ u) (hF : Inside F) (S : Finset ι) {n : ℕ} {r : Fin n → Q} (all : ∑ l, step (r l) (r l) = within u S) (x : V) (off : ∀ l l', l ≠ l' → ⟪x, F (step (r l) (r l')) x⟫_ℂ = 0) (X : Q →L[ℂ] Q) :
    ‖∑ o, ⟪F (ask u S r o) x, F X (F (ask u S r o) x)⟫_ℂ - ⟪x, F X x⟫_ℂ‖ ≤ 2 * ‖X‖ * (‖F (1 - within u S) x‖ * ‖x‖) := by
  have sum : ∑ o, ⟪F (ask u S r o) x, F X (F (ask u S r o) x)⟫_ℂ = ⟪F (1 - within u S) x, F X (F (1 - within u S) x)⟫_ℂ + ⟪F (within u S) x, F X (F (within u S) x)⟫_ℂ := by
    rw [Fintype.sum_option, ← inside_shows hF S all x off X]
    rfl
  have a1 : ‖F (within u S) x‖ ≤ ‖x‖ := ((F _).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) ((hF.small _).trans (opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact within_le hu S v)))
  obtain ⟨a, ha⟩ : ∃ a, a = F (within u S) x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = F (1 - within u S) x := ⟨_, rfl⟩
  have xe : x = a + b := by rw [ha, hb, ← ContinuousLinearMap.add_apply, ← hF.add, add_sub_cancel, hF.one, ContinuousLinearMap.one_apply]
  rw [← ha] at a1 sum
  rw [← hb] at sum ⊢
  have ex : ⟪x, F X x⟫_ℂ = ⟪a, F X a⟫_ℂ + ⟪a, F X b⟫_ℂ + ⟪b, F X a⟫_ℂ + ⟪b, F X b⟫_ℂ := by
    conv_lhs => rw [xe]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    ring
  have d : ⟪b, F X b⟫_ℂ + ⟪a, F X a⟫_ℂ - (⟪a, F X a⟫_ℂ + ⟪a, F X b⟫_ℂ + ⟪b, F X a⟫_ℂ + ⟪b, F X b⟫_ℂ) = -(⟪a, F X b⟫_ℂ + ⟪b, F X a⟫_ℂ) := by ring
  rw [sum, ex, d, norm_neg]
  have does : ∀ z, ‖F X z‖ ≤ ‖X‖ * ‖z‖ := fun z => ((F X).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hF.small X) (norm_nonneg z))
  have h1 : ‖⟪a, F X b⟫_ℂ‖ ≤ ‖X‖ * (‖b‖ * ‖x‖) := (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ((mul_le_mul a1 (does b) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
  have h2 : ‖⟪b, F X a⟫_ℂ‖ ≤ ‖X‖ * (‖b‖ * ‖x‖) := (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ((mul_le_mul_of_nonneg_left ((does a).trans (mul_le_mul_of_nonneg_left a1 (norm_nonneg X))) (norm_nonneg b)).trans_eq (by ring))
  linarith [norm_add_le ⟪a, F X b⟫_ℂ ⟪b, F X a⟫_ℂ]

/-- **Every state can be asked.** There are states `r l` within the levels `S` such that the questions for them and for outside leave nothing out, and the answers show together what the state `x` shows about the body, up to the part of `x` outside `S`. -/
theorem asks (hu : Orthonormal ℂ u) (hF : Inside F) (S : Finset ι) (x : V) : ∃ r : Fin (Module.finrank ℂ (room u S)) → Q, (∀ l, ‖r l‖ = 1) ∧ (∀ l, within u S (r l) = r l) ∧ Questions (ask u S r) ∧
    ∀ X : Q →L[ℂ] Q, ‖∑ o, ⟪F (ask u S r o) x, F X (F (ask u S r o) x)⟫_ℂ - ⟪x, F X x⟫_ℂ‖ ≤ 2 * ‖X‖ * (‖F (1 - within u S) x‖ * ‖x‖) := by
  obtain ⟨r, orth, rS, all, off⟩ := divides_within hu hF S x
  exact ⟨r, fun l => orth.1 l, rS, ask_questions hu S (fun l => orth.1 l) all, fun X => ask_shows hu hF S all x off X⟩

end answers

#print axioms room_within
#print axioms within_room
#print axioms reducedIn_inner
#print axioms reducedIn_sym
#print axioms divides_within
#print axioms proj_norm
#print axioms proj_full
#print axioms proj_adds
#print axioms proj_keeps
#print axioms within_twice
#print axioms ask_questions
#print axioms outer_star
#print axioms outer_twice
#print axioms outer_norm
#print axioms ask_outer
#print axioms inside_shows
#print axioms ask_shows
#print axioms asks
end Askedlevels
