import ClockFlow.Forward
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! A continuous functional calculus suffices to recover the unshifted
filter from the shifted one. Use both directions of orthogonality. -/
noncomputable section
namespace ClockFlow.Calibration
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U X : E ≃ₗᵢ[ℂ] E} {e : E}
open Filter Topology
variable {K : Set ℂ}

abbrev coord (K : Set ℂ) : C(K,ℂ) := ContinuousMap.restrict K (.id ℂ)

structure Functions (K : Set ℂ) (X : E ≃ₗᵢ[ℂ] E) where
  act : C(K,ℂ) → E → E
  cont : ∀ x, Continuous fun f => act f x
  scalar : ∀ r x, act (.const K r) x = r • x
  add : ∀ f g x, act (f+g) x = act f x + act g x
  mul : ∀ f g x, act (f*g) x = act f (act g x)
  id : ∀ x, act (coord K) x = X x
  back : ∀ x, act (star (coord K)) x = X.symm x

def DisjointMoments (X : E ≃ₗᵢ[ℂ] E) (u v : E) : Prop :=
  ∀ n m : ℕ, inner ℂ ((X^n) u) ((X^m) v) = 0

theorem disjoint_of_zero {u v : E} (a : ∀ n : ℕ, inner ℂ ((X^n) u) v = 0)
    (b : ∀ n : ℕ, inner ℂ ((X^n) v) u = 0) : DisjointMoments X u v := by
  intro n m
  induction n generalizing m with
  | zero => rw [pow_zero]; exact inner_eq_zero_symm.mp (b _)
  | succ n ih =>
    cases m with
    | zero => rw [pow_zero]; exact a _
    | succ m => rw [succ_op,succ_op,X.inner_map_map]; exact ih _

theorem Functions.preserve [CompactSpace K] (p : Functions K X) (f : C(K,ℂ)) :
    ∀ u v, DisjointMoments X u v → DisjointMoments X (p.act f u) v := by
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    intro u v h n m
    rw [p.scalar,map_smul,inner_smul_left,h n m,mul_zero]
  | id =>
    intro u v h n m
    rw [p.id]
    have t := h (n+1) m
    rw [pow_succ] at t
    exact t
  | star_id =>
    intro u v h n m
    rw [p.back,← X.inner_map_map,← succ_op,← succ_op,pow_succ]
    change inner ℂ ((X^n) (X (X.symm u))) _ = 0
    rw [X.apply_symm_apply,h n (m+1)]
  | add f g a b =>
    intro u v h n m
    rw [p.add,map_add,inner_add_left,a u v h n m,b u v h n m,add_zero]
  | mul f g a b =>
    intro u v h
    rw [p.mul]
    exact a _ v (b _ v h)
  | frequently f hf =>
    intro u v h n m
    have d : Continuous (fun q => inner ℂ ((X^n) (p.act q u)) ((X^m) v)) :=
      ((X^n).continuous.comp (p.cont u)).inner continuous_const
    apply (isClosed_eq d (continuous_const (y := (0:ℂ)))).mem_of_frequently_of_tendsto
      (f := _root_.id) (b := 𝓝 f) _ tendsto_id
    exact hf.mono fun q w => w u v h n m

theorem Functions.recover [CompactSpace K] (p : Functions K X) (f : C(K,ℂ)) (u v : E)
    (a : ∀ n : ℕ, inner ℂ ((X^n) u) v = 0)
    (b : ∀ n : ℕ, inner ℂ ((X^n) v) u = 0) : inner ℂ (p.act f u) v = 0 := by
  have r := p.preserve f u v (disjoint_of_zero a b) 0 0
  rw [pow_zero] at r
  exact r

end ClockFlow.Calibration
