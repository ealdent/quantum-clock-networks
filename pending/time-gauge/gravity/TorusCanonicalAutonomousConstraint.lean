import TorusCanonicalAutonomousBase
/-! # A bounded positive propagation constraint on coherent records -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

abbrev Book {ι : Type} (A : ι → Type) := PiLp 2 (fun i => Bank (A i))

structure Link {ι : Type} (A : ι → Type) [∀ i, Fintype (A i)] where
  src : ι
  dst : ι
  gate : Bank (A src) →ₗᵢ[ℂ] Bank (A dst)

structure Program {ι : Type} (A : ι → Type) [∀ i, Fintype (A i)] (κ : Type) where
  root : ι
  link : κ → Link A
  reach : ∀ p : ι → Prop, p root →
    (∀ e, p (link e).src → p (link e).dst) → ∀ i, p i

variable {ι κ : Type} {A : ι → Type} [Fintype ι] [∀ i, Fintype (A i)]
open ContinuousLinearMap (adjoint)

def Link.error (e : Link A) : Book A →L[ℂ] Bank (A e.dst) :=
  PiLp.proj 2 (𝕜:=ℂ) (fun i => Bank (A i)) e.dst -
    e.gate.toContinuousLinearMap.comp (PiLp.proj 2 (𝕜:=ℂ) (fun i => Bank (A i)) e.src)

theorem Link.error_at (e : Link A) (z : Book A) :
    e.error z = z e.dst - e.gate (z e.src) := rfl

def Consistent (m : Program A κ) (z : Book A) : Prop :=
  ∀ e, z (m.link e).dst = (m.link e).gate (z (m.link e).src)

omit [Fintype ι] in
theorem Consistent.unique {m : Program A κ} {z v : Book A} (hz : Consistent m z)
    (hv : Consistent m v) (h : z m.root = v m.root) : z = v := by
  apply PiLp.ext
  refine m.reach (fun i => z i = v i) h fun e he => ?_
  exact (hz e).trans ((congrArg (m.link e).gate he).trans (hv e).symm)

variable [Fintype κ]

/-- Only adjacent propagation instructions enter the constraint. -/
def constraint (m : Program A κ) : Book A →L[ℂ] Book A :=
  ∑ e, (adjoint (m.link e).error).comp (m.link e).error

theorem constraint_self (m : Program A κ) : IsSelfAdjoint (constraint m) := by
  unfold IsSelfAdjoint constraint
  rw [ContinuousLinearMap.star_eq_adjoint,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

theorem constraint_form (m : Program A κ) (z : Book A) :
    (⟪z,constraint m z⟫_ℂ).re = ∑ e, ‖(m.link e).error z‖^2 := by
  rw [constraint,ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem constraint_pos (m : Program A κ) (z : Book A) :
    0 ≤ (⟪z,constraint m z⟫_ℂ).re := by
  rw [constraint_form]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem constraint_zero (m : Program A κ) (z : Book A) :
    constraint m z = 0 ↔ Consistent m z := by
  constructor
  · intro hz e
    have h := (constraint_form m z).symm
    rw [hz,inner_zero_right,Complex.zero_re] at h
    have h₀ := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      sq_nonneg ‖(m.link i).error z‖)).mp h e (Finset.mem_univ _)
    rw [Link.error_at] at h₀
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h₀))
  · intro hz
    rw [constraint,ContinuousLinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro e _
    rw [ContinuousLinearMap.comp_apply,Link.error_at,hz e,sub_self,map_zero]

#print axioms Link.error_at
#print axioms Consistent.unique
#print axioms constraint_self
#print axioms constraint_form
#print axioms constraint_pos
#print axioms constraint_zero

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
