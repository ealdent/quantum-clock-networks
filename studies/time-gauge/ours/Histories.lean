import Overall
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Operator.Completeness

/- **A space whose states are histories.** Let `V` be the states of a universe and `G` the outside times. A bounded history is a state for each outside time, in any order and as rough as one likes. Two histories are compared on average over all outside times. This gives a space with inner products, `World G V`. Everything that can be done to the universe can be done to a history, at each time. -/
namespace Histories
open scoped InnerProductSpace ComplexConjugate
open Overall ContinuousLinearMap

section lists
variable {G : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A list with one entry for each outside time, of bounded size. -/
def Held {E : Type*} [Norm E] (f : G → E) : Prop := ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C

theorem Held.inner {f g : G → V} (hf : Held f) (hg : Held g) : Limited fun t => ⟪f t, g t⟫_ℂ := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C * D, fun t => (norm_inner_le_norm _ _).trans (mul_le_mul (hC t) (hD t) (norm_nonneg _) ((norm_nonneg _).trans (hC t)))⟩

theorem Held.add {E : Type*} [SeminormedAddCommGroup E] {f g : G → E} (hf : Held f) (hg : Held g) : Held (f + g) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun t => norm_add_le_of_le (hC t) (hD t)⟩

theorem Held.smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] (c : ℂ) {f : G → E} (hf : Held f) : Held (c • f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨‖c‖ * C, fun t => by rw [Pi.smul_apply, norm_smul]; gcongr; exact hC t⟩

end lists

variable {G : Type*} [AddCommGroup G] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

section space

variable (G V) in
/-- All bounded histories. -/
def histories : Submodule ℂ (G → V) where
  carrier := {f | Held f}
  zero_mem' := ⟨0, fun t => by simp⟩
  add_mem' := Held.add
  smul_mem' := Held.smul

variable (G V) in
/-- The bounded histories, before histories that agree on average are put together. -/
def Hist : Type _ := histories G V

instance : AddCommGroup (Hist G V) := inferInstanceAs (AddCommGroup (histories G V))
instance : Module ℂ (Hist G V) := inferInstanceAs (Module ℂ (histories G V))

/-- Two histories are compared on average over all outside times. -/
noncomputable instance core : PreInnerProductSpace.Core ℂ (Hist G V) where
  inner f g := overall fun t => ⟪f.1 t, g.1 t⟫_ℂ
  conj_inner_symm f g := by
    rw [← overall_conj (g.2.inner f.2)]
    simp only [inner_conj_symm]
  re_inner_nonneg f := overall_pos (f.2.inner f.2) fun t => inner_self_nonneg (𝕜 := ℂ)
  add_left f g h := by
    rw [← overall_add (f.2.inner h.2) (g.2.inner h.2)]
    exact congrArg overall (funext fun t => inner_add_left _ _ _)
  smul_left f g c := by
    rw [← overall_smul _ (f.2.inner g.2)]
    exact congrArg overall (funext fun t => inner_smul_left _ _ _)

noncomputable instance : SeminormedAddCommGroup (Hist G V) := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

noncomputable instance : InnerProductSpace ℂ (Hist G V) :=
  { InnerProductSpace.Core.toNormedSpace (𝕜 := ℂ), core with
    norm_sq_eq_re_inner := fun f => Real.sq_sqrt (core.re_inner_nonneg f) }

end space

section complete
/-! The completion of a space with an inner product has an inner product. This is in Mathlib (`Mathlib.Analysis.InnerProductSpace.Completion`) and is repeated here because the compiled file was not at hand. -/
open UniformSpace UniformSpace.Completion

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable instance fullInner : Inner ℂ (Completion E) where
  inner := Function.curry <| (isDenseInducing_coe.prodMap isDenseInducing_coe).extend (Function.uncurry (inner ℂ))

theorem full_coe (a b : E) : ⟪(a : Completion E), (b : Completion E)⟫_ℂ = ⟪a, b⟫_ℂ :=
  (isDenseInducing_coe.prodMap isDenseInducing_coe).extend_eq (continuous_inner : Continuous (Function.uncurry (inner ℂ))) (a, b)

theorem full_continuous : Continuous fun p : Completion E × Completion E => ⟪p.1, p.2⟫_ℂ := by
  let inner' : E →+ E →+ ℂ :=
    { toFun := fun x => (innerₛₗ ℂ x).toAddMonoidHom
      map_zero' := by ext x; exact inner_zero_left _
      map_add' := fun x y => by ext z; exact inner_add_left _ _ _ }
  have : Continuous fun p : E × E => inner' p.1 p.2 := continuous_inner
  exact (isDenseInducing_toCompl E).extend_Z_bilin (isDenseInducing_toCompl E) this

theorem full_comp {α : Type*} [TopologicalSpace α] {f g : α → Completion E} (hf : Continuous f) (hg : Continuous g) : Continuous fun x => ⟪f x, g x⟫_ℂ :=
  full_continuous.comp (hf.prodMk hg)

noncomputable instance full : InnerProductSpace ℂ (Completion E) where
  norm_sq_eq_re_inner x :=
    Completion.induction_on x (isClosed_eq (by fun_prop) (Complex.continuous_re.comp (full_comp continuous_id continuous_id))) fun a => by
      simp only [Completion.norm_coe, full_coe, inner_self_eq_norm_sq]
  conj_inner_symm x y :=
    Completion.induction_on₂ x y (isClosed_eq (Complex.continuous_conj.comp (full_comp continuous_snd continuous_fst)) (full_comp continuous_fst continuous_snd)) fun a b => by
      simp only [full_coe, inner_conj_symm]
  add_left x y z :=
    Completion.induction_on₃ x y z (isClosed_eq (full_comp (by fun_prop) (by fun_prop)) ((full_comp (by fun_prop) (by fun_prop)).add (full_comp (by fun_prop) (by fun_prop)))) fun a b c => by
      simp only [← Completion.coe_add, full_coe, inner_add_left]
  smul_left x y c :=
    Completion.induction_on₂ x y (isClosed_eq (full_comp (continuous_fst.const_smul c) continuous_snd) (continuous_const.mul (full_comp continuous_fst continuous_snd))) fun a b => by
      simp only [← Completion.coe_smul c a, full_coe, inner_smul_left]

end complete

variable (G V) in
/-- **The unchanging universe.** Its states are the bounded histories of the universe `V`, with the average over the outside times `G` as inner product, and limits of them. -/
abbrev World : Type _ := UniformSpace.Completion (Hist G V)

/-- A bounded history. -/
def Held.hist {f : G → V} (h : Held f) : Hist G V := ⟨f, h⟩

open scoped Classical in
/-- The history `f` as a state. (If `f` is not bounded, this is zero.) -/
noncomputable def as (f : G → V) : World G V := if h : Held f then (h.hist : World G V) else 0

theorem as_eq {f : G → V} (h : Held f) : as f = (h.hist : World G V) := dif_pos h

theorem as_inner {f g : G → V} (hf : Held f) (hg : Held g) : ⟪as f, as g⟫_ℂ = overall fun t => ⟪f t, g t⟫_ℂ := by
  rw [as_eq hf, as_eq hg, full_coe]
  rfl

theorem as_add {f g : G → V} (hf : Held f) (hg : Held g) : as (fun t => f t + g t) = as f + as g := by
  rw [as_eq hf, as_eq hg, ← UniformSpace.Completion.coe_add]
  exact as_eq (hf.add hg)

theorem as_smul (c : ℂ) {f : G → V} (hf : Held f) : as (fun t => c • f t) = c • as f := by
  rw [as_eq hf, ← UniformSpace.Completion.coe_smul]
  exact as_eq (hf.smul c)

theorem as_sum {κ : Type*} (A : Finset κ) {f : κ → G → V} (hf : ∀ k, Held (f k)) : as (fun t => ∑ k ∈ A, f k t) = ∑ k ∈ A, as (f k) := by
  classical
  have zero : as (fun _ : G => (0 : V)) = 0 := by
    have := as_smul (0 : ℂ) (f := fun _ : G => (0 : V)) ⟨0, fun _ => by simp⟩
    simpa using this
  have held : ∀ A : Finset κ, Held fun t => ∑ k ∈ A, f k t := fun A => by
    choose C hC using hf
    exact ⟨∑ k ∈ A, C k, fun t => norm_sum_le_of_le A fun k _ => hC k t⟩
  induction A using Finset.induction_on with
  | empty => simpa using zero
  | insert k A hk ih =>
    simp only [Finset.sum_insert hk]
    rw [← ih, ← as_add (hf k) (held A)]

/-- What holds for all histories and for limits holds for all states. -/
theorem every {p : World G V → Prop} (closed : IsClosed {x | p x}) (h : ∀ f : G → V, Held f → p (as f)) (x : World G V) : p x :=
  UniformSpace.Completion.induction_on x closed fun f => by
    have := h f.1 f.2
    rwa [as_eq f.2] at this

theorem agree {S T : World G V →L[ℂ] World G V} (h : ∀ f : G → V, Held f → S (as f) = T (as f)) : S = T :=
  ContinuousLinearMap.ext fun x => every (isClosed_eq S.continuous T.continuous) h x

theorem as_sq {f : G → V} (h : Held f) : ‖as f‖ ^ 2 = (overall fun t => ⟪f t, f t⟫_ℂ).re := by
  rw [← as_inner h h, ← @inner_self_eq_norm_sq ℂ]
  rfl

/-- A history of constant length has this length. -/
theorem as_norm {f : G → V} {c : ℝ} (h : ∀ t, ‖f t‖ = c) : ‖as f‖ = c := by
  have c0 : 0 ≤ c := (h 0) ▸ norm_nonneg _
  have e : ∀ t, ⟪f t, f t⟫_ℂ = ((c ^ 2 : ℝ) : ℂ) := fun t => by
    rw [inner_self_eq_norm_sq_to_K, h]
    push_cast
    rfl
  have s : ‖as f‖ ^ 2 = c ^ 2 := by
    rw [as_sq ⟨c, fun t => (h t).le⟩]
    simp only [e, overall_const, Complex.ofReal_re]
  exact (pow_left_inj₀ (norm_nonneg _) c0 two_ne_zero).mp s

section push

theorem Held.pushed {B : G → V →L[ℂ] V} (hB : Held B) {f : G → V} (hf : Held f) (s : G) : Held fun t => B t (f (t - s)) := by
  obtain ⟨C, hC⟩ := hB
  obtain ⟨D, hD⟩ := hf
  exact ⟨C * D, fun t => ((B t).le_opNorm _).trans (mul_le_mul (hC t) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC t)))⟩

theorem push_le {B : G → V →L[ℂ] V} {C : ℝ} (hC : ∀ t, ‖B t‖ ≤ C) {f : G → V} (hf : Held f) (s : G) : ‖as fun t => B t (f (t - s))‖ ≤ C * ‖as f‖ := by
  have c0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hB : Held B := ⟨C, hC⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  have sh := overall_shift (hf.inner hf) (-s)
  simp only [← sub_eq_add_neg] at sh
  have hs : Held fun t => f (t - s) := by
    obtain ⟨D, hD⟩ := hf
    exact ⟨D, fun t => hD _⟩
  have l1 := (hB.pushed hf s).inner (hB.pushed hf s)
  have l2 := hs.inner hs
  rw [mul_pow, as_sq (hB.pushed hf s), as_sq hf, ← sh]
  have p := overall_pos (f := fun t => ((C ^ 2 : ℝ) : ℂ) * ⟪f (t - s), f (t - s)⟫_ℂ + (-1) * ⟪B t (f (t - s)), B t (f (t - s))⟫_ℂ) ?_ fun t => ?_
  · rw [overall_add ?_ ?_, overall_smul _ l2, overall_smul _ l1, Complex.add_re, Complex.re_ofReal_mul] at p
    · simp only [neg_mul, one_mul, Complex.neg_re] at p
      linarith
    · obtain ⟨D, hD⟩ := l2
      exact ⟨_, fun t => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hD t) (norm_nonneg _)⟩
    · obtain ⟨D, hD⟩ := l1
      exact ⟨D, fun t => by simpa using hD t⟩
  · obtain ⟨D, hD⟩ := l2
    obtain ⟨D', hD'⟩ := l1
    exact ⟨‖((C ^ 2 : ℝ) : ℂ)‖ * D + 1 * D', fun t => norm_add_le_of_le (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hD t) (norm_nonneg _)) (by simpa using hD' t)⟩
  · have k : ∀ x : V, (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := fun x => inner_self_eq_norm_sq (𝕜 := ℂ) x
    rw [Complex.add_re, Complex.re_ofReal_mul, neg_one_mul, Complex.neg_re, k, k, ← mul_pow]
    have := ((B t).le_opNorm (f (t - s))).trans (mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _))
    have := pow_le_pow_left₀ (norm_nonneg _) this 2
    linarith

open scoped Classical in
/-- What happens to the histories if they are moved on by `s` and `B t` is then done at each time `t`. -/
noncomputable def push (s : G) (B : G → V →L[ℂ] V) : World G V →L[ℂ] World G V :=
  if h : Held B then
    ContinuousLinearMap.extend
      (LinearMap.mkContinuous (𝕜 := ℂ)
        { toFun := fun f : Hist G V => ((h.pushed f.2 s).hist : World G V)
          map_add' := fun f g => by
            rw [← as_eq, ← as_eq, ← as_eq, ← as_add (h.pushed f.2 s) (h.pushed g.2 s)]
            exact congrArg as (funext fun t => map_add _ _ _)
          map_smul' := fun c f => by
            rw [← as_eq, ← as_eq, RingHom.id_apply, ← as_smul c (h.pushed f.2 s)]
            exact congrArg as (funext fun t => map_smul _ _ _) }
        h.choose fun f => by
          have := push_le h.choose_spec f.2 s
          rw [as_eq f.2, as_eq (h.pushed f.2 s), UniformSpace.Completion.norm_coe (E := Hist G V) f.2.hist] at this
          exact this)
      UniformSpace.Completion.toComplL UniformSpace.Completion.denseRange_coe UniformSpace.Completion.toComplₗᵢ.isometry.isUniformInducing
  else 0

theorem push_as {B : G → V →L[ℂ] V} (hB : Held B) {f : G → V} (hf : Held f) (s : G) : push s B (as f) = as fun t => B t (f (t - s)) := by
  rw [push, dif_pos hB, as_eq hf, as_eq (hB.pushed hf s)]
  exact ContinuousLinearMap.extend_eq _ _ _ _ hf.hist

theorem push_small {B : G → V →L[ℂ] V} {C : ℝ} (hC : ∀ t, ‖B t‖ ≤ C) (s : G) : ‖push s B‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC 0)) fun x => ?_
  refine every (p := fun x => ‖push s B x‖ ≤ C * ‖x‖) (isClosed_le (by fun_prop) (by fun_prop)) (fun f hf => ?_) x
  simp only [push_as ⟨C, hC⟩ hf]
  exact push_le hC hf s

end push

section act

theorem push_push {B D : G → V →L[ℂ] V} (hB : Held B) (hD : Held D) (s r : G) {f : G → V} (hf : Held f) : push s B (push r D (as f)) = as fun t => B t (D (t - s) (f (t - s - r))) := by
  rw [push_as hD hf, push_as hB (hD.pushed hf r)]

omit [AddCommGroup G] in
theorem Held.star [CompleteSpace V] {B : G → V →L[ℂ] V} (hB : Held B) : Held fun t => adjoint (B t) := by
  obtain ⟨C, hC⟩ := hB
  exact ⟨C, fun t => (LinearIsometryEquiv.norm_map _ _).trans_le (hC t)⟩

omit [AddCommGroup G] in
theorem held_const (B : V →L[ℂ] V) : Held fun _ : G => B := ⟨‖B‖, fun _ => le_rfl⟩

omit [AddCommGroup G] [InnerProductSpace ℂ V] in
theorem still_held (v : V) : Held fun _ : G => v := ⟨‖v‖, fun _ => le_rfl⟩

theorem push_star [CompleteSpace V] {B : G → V →L[ℂ] V} (hB : Held B) : adjoint (push 0 B) = push 0 fun t => adjoint (B t) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  refine every (p := fun x => ⟪push 0 (fun t => adjoint (B t)) x, y⟫_ℂ = ⟪x, push 0 B y⟫_ℂ) (isClosed_eq (by fun_prop) (by fun_prop)) (fun f hf => ?_) x
  refine every (p := fun y => ⟪push 0 (fun t => adjoint (B t)) (as f), y⟫_ℂ = ⟪as f, push 0 B y⟫_ℂ) (isClosed_eq (by fun_prop) (by fun_prop)) (fun g hg => ?_) y
  simp only [push_as hB hg, push_as hB.star hf]
  rw [as_inner (hB.star.pushed hf 0) hg, as_inner hf (hB.pushed hg 0)]
  simp only [adjoint_inner_left, sub_zero]

variable [CompleteSpace V]

variable (G) in
/-- **Everything in the universe is there in the histories as well.** What `B` does to a history is what it does at each outside time. Sums, products and adjoints are kept. -/
noncomputable def thing : (V →L[ℂ] V) →⋆ₐ[ℂ] (World G V →L[ℂ] World G V) where
  toFun B := push 0 fun _ => B
  map_one' := agree fun f hf => by
    rw [push_as (held_const _) hf]
    simp
  map_mul' B D := agree fun f hf => by
    rw [ContinuousLinearMap.mul_apply, push_push (held_const _) (held_const _) 0 0 hf, push_as (held_const _) hf]
    simp
  map_zero' := agree fun f hf => by
    rw [push_as (held_const _) hf]
    have := as_smul (0 : ℂ) hf
    simpa using this
  map_add' B D := agree fun f hf => by
    rw [ContinuousLinearMap.add_apply, push_as (held_const _) hf, push_as (held_const _) hf, push_as (held_const _) hf, ← as_add ((held_const _).pushed hf 0) ((held_const _).pushed hf 0)]
    rfl
  commutes' c := agree fun f hf => by
    rw [push_as (held_const _) hf]
    simp only [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, sub_zero]
    exact as_smul c hf
  map_star' B := (push_star (held_const B)).symm

theorem thing_eq (B : V →L[ℂ] V) : thing G B = push 0 fun _ => B := rfl

theorem thing_as (B : V →L[ℂ] V) {f : G → V} (hf : Held f) : thing G B (as f) = as fun t => B (f t) := by
  rw [thing_eq, push_as (held_const B) hf]
  simp only [sub_zero]

/-- The size of a thing is kept. -/
theorem thing_norm (B : V →L[ℂ] V) : ‖thing G B‖ = ‖B‖ := by
  have p : 0 ≤ ‖thing G B‖ := ContinuousLinearMap.opNorm_nonneg _
  refine le_antisymm (push_small (fun _ => le_rfl) 0) (ContinuousLinearMap.opNorm_le_bound _ p fun v => ?_)
  have := (thing G B).le_opNorm (as fun _ => v)
  rwa [thing_as B (still_held v), as_norm (c := ‖B v‖) fun _ => rfl, as_norm (c := ‖v‖) fun _ => rfl] at this

/-- What `B` shows in a history is the average over the outside times of what it shows at each of them. -/
theorem thing_shows (B : V →L[ℂ] V) {f g : G → V} (hf : Held f) (hg : Held g) : ⟪as f, thing G B (as g)⟫_ℂ = overall fun t => ⟪f t, B (g t)⟫_ℂ := by
  rw [thing_as B hg, as_inner hf]
  obtain ⟨D, hD⟩ := hg
  exact ⟨‖B‖ * D, fun t => (B.le_opNorm _).trans (by gcongr; exact hD t)⟩

end act

#print axioms Held.inner
#print axioms Held.add
#print axioms Held.smul
#print axioms full_coe
#print axioms full_continuous
#print axioms full_comp
#print axioms as_eq
#print axioms as_inner
#print axioms as_add
#print axioms as_smul
#print axioms as_sum
#print axioms every
#print axioms agree
#print axioms as_sq
#print axioms as_norm
#print axioms Held.pushed
#print axioms push_le
#print axioms push_as
#print axioms push_small
#print axioms push_push
#print axioms Held.star
#print axioms held_const
#print axioms still_held
#print axioms push_star
#print axioms thing_eq
#print axioms thing_as
#print axioms thing_norm
#print axioms thing_shows
end Histories
