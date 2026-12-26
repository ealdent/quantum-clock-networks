import ClockFlow.FluxRay

/-! Tests on an arbitrary set of joint eigenvectors embedded in
the original system. The channel need not preserve their span. -/
noncomputable section
namespace ClockFlow.Flux
open scoped ComplexConjugate
open Finset Matrix
variable {I K : Type*} (e : K ↪ I)

def pad (x : K → ℂ) : I → ℂ := Function.extend e x 0
def lift (P : Obs K) : Obs I :=
  Matrix.of fun i j => pad e (fun k => pad e (P k) j) i

theorem pad_in (x : K → ℂ) (i : K) : pad e x (e i) = x i :=
  e.injective.extend_apply _ _ _

theorem pad_out (x : K → ℂ) {i : I} (h : i ∉ Set.range e) :
    pad e x i = 0 := Function.extend_apply' _ _ _ h

theorem lift_in (P : Obs K) (i j : K) : lift e P (e i) (e j) = P i j := by
  simp only [lift,of_apply,pad_in]

theorem lift_out (P : Obs K) {i : I} (h : i ∉ Set.range e) (j : I) :
    lift e P i j = 0 := pad_out e (fun k => pad e (P k) j) h

theorem lift_clear (P : Obs K) {j : I} (h : j ∉ Set.range e) (i : I) :
    lift e P i j = 0 := by
  by_cases b : i ∈ Set.range e
  · obtain ⟨a,rfl⟩ := b
    simp only [lift,of_apply,pad_in,pad_out e _ h]
  exact lift_out e P b j

def lifted : Obs K →ₗ[ℝ] Obs I where
  toFun := lift e
  map_add' P Q := by
    ext i j : 1
    by_cases h : i ∈ Set.range e
    · by_cases k : j ∈ Set.range e
      · obtain ⟨u,rfl⟩ := h
        obtain ⟨v,rfl⟩ := k
        simp only [add_apply,lift_in]
      simp [lift_clear e _ k]
    simp [lift_out e _ h]
  map_smul' a P := by
    ext i j : 1
    by_cases h : i ∈ Set.range e
    · by_cases k : j ∈ Set.range e
      · obtain ⟨u,rfl⟩ := h
        obtain ⟨v,rfl⟩ := k
        simp [lift_in]
      simp [lift_clear e _ k]
    simp [lift_out e _ h]

theorem beam_lift (x : K → ℂ) (d : ℝ) : lift e (beam d x) = beam d (pad e x) := by
  ext i j : 1
  by_cases h : i ∈ Set.range e
  · by_cases k : j ∈ Set.range e
    · obtain ⟨u,rfl⟩ := h
      obtain ⟨v,rfl⟩ := k
      simp only [lift_in,beam_entry,pad_in]
    simp [lift_clear e _ k,beam_entry,pad_out e _ k]
  simp [lift_out e _ h,beam_entry,pad_out e _ h]

variable [Fintype I] [Fintype K]

theorem pad_inner (x y : K → ℂ) : bracket (pad e x) (pad e y) = bracket x y := by
  symm
  exact Fintype.sum_of_injective _ e.injective _ _
    (by intro i h; simp [pad_out e _ h]) (by intro i; simp [pad_in])

theorem lift_ray {P : Obs K} (h : Ray P) : Ray (lift e P) := by
  obtain ⟨d,x,b,u,rfl⟩ := h
  exact ⟨d,pad e x,b,(pad_inner e x x).trans u,beam_lift e x d⟩

theorem lift_pair {P Q : Obs K} (h : Pair P Q) : Pair (lift e P) (lift e Q) := by
  refine ⟨lift_ray e h.1,lift_ray e h.2.1,?_⟩
  ext i j : 1
  by_cases b : i ∈ Set.range e
  · by_cases k : j ∈ Set.range e
    · obtain ⟨u,rfl⟩ := b
      obtain ⟨v,rfl⟩ := k
      rw [Matrix.mul_apply,zero_apply,← show (P*Q) u v = 0 by rw [h.2.2,zero_apply]]
      symm
      rw [Matrix.mul_apply]
      exact Fintype.sum_of_injective _ e.injective _ _
        (by intro i r; simp [lift_out e _ r]) (by intro i; simp [lift_in])
    simp [Matrix.mul_apply,lift_clear e _ k]
  simp [Matrix.mul_apply,lift_out e _ b]

theorem lift_weight (p : I → ℝ) (P : Obs K) : weight p (lift e P) = weight (p ∘ e) P := by
  symm
  exact Fintype.sum_of_injective _ e.injective _ _
    (by intro i r; simp [lift_out e _ r]) (by intro i; simp [lift_in])

def restrict (A : Edge I) : Edge K := fun i j => A (e i) (e j)

theorem lift_flux (A : Edge I) (P Q : Obs K) :
    flux A (lift e P) (lift e Q) = flux (restrict e A) P Q := by
  symm
  apply Fintype.sum_of_injective _ e.injective
  · intro i r
    simp [angle,lift_out e _ r]
  intro i
  exact Fintype.sum_of_injective _ e.injective _ _
    (by intro j r; simp [angle,lift_out e _ r]) (by intro j; simp [angle,restrict,lift_in])

def localResponse (T : Response (Obs I)) : Response (Obs K) :=
  T.compl₁₂ (lifted e) (lifted e)

theorem net_local (p : I → ℝ) (T : Response (Obs I)) (P Q : Obs K) :
    net (weight p) T (lift e P) (lift e Q) =
    net (weight (p ∘ e)) (localResponse e T) P Q := by
  rw [net,lift_weight,lift_weight]
  rfl

end ClockFlow.Flux
