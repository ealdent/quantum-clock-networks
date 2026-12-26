import ClockFlow.OrbitFreedom

/-! Agreement on one nonzero marked vector removes the global
phase ambiguity of a unitary channel. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}

omit [Fintype J] [DecidableEq J] in
theorem phase_fixed (m : M≠0) (u : U ∈ unitary (Operator I)) (v : V ∈ unitary (Operator I))
    (k : U*M=V*M) (h : channel U=channel V) : U=V := by
  obtain ⟨z,r⟩ := same_channel u v (congrFun h)
  have n : V*M≠0 := by
    intro a
    have t := congrArg (fun Z => Vᴴ*Z) a
    dsimp only at t
    rw [← Matrix.mul_assoc,before v,Matrix.one_mul,Matrix.mul_zero] at t
    exact m t
  have b : (z-1) • (V*M)=0 := by
    rw [sub_smul,one_smul,← Matrix.smul_mul,← r,k,sub_self]
  have c := sub_eq_zero.mp ((smul_eq_zero.mp b).resolve_right n)
  rwa [c,one_smul] at r

def arcPoint (x : ℝ) := liftPoint 1 x

theorem arc_ok {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    star (arcPoint x)*arcPoint x=1 :=
  on_circle zero_lt_one (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]; exact h.2)

theorem arc_inj : Function.Injective arcPoint := by
  intro x y h
  simpa [arcPoint,liftPoint] using congrArg Complex.re h

omit [Fintype J] [DecidableEq J] in
theorem different_channels (m : M≠0) (u : U ∈ unitary (Operator I)) (a : A ∈ central S)
    (p : IsStarProjection A) (k : A*M=M) (n : A≠1) :
    Set.InjOn (fun t => channel (U*freedom A (arcPoint t))) (Set.Icc 0 1) := by
  intro x e y f h
  have l := (unitary _).mul_mem u (freedom_valid a p (arc_ok e)).1
  have r := (unitary _).mul_mem u (freedom_valid a p (arc_ok f)).1
  have q := phase_fixed m l r (by rw [Matrix.mul_assoc,Matrix.mul_assoc,
    freedom_keeps k,freedom_keeps k]) h
  have t := congrArg (fun Z => Uᴴ*Z) q
  simp only [← Matrix.mul_assoc,before u,Matrix.one_mul] at t
  exact arc_inj (freedom_injective n t)

end ClockFlow.Conserving
