import ClockFlow.ControlFinite

/-! The finite-set obstruction applies equally to states, algebras of observables, and operations. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V Q : Operator I} {K X : Type*} {D : K → Operator I}

def transport (D : K → Operator I) : Action D (Operator I) where
  act U X := U*X*Uᴴ
  one _ := by simp
  mul _ _ _ := by simp only [conjTranspose_mul,Matrix.mul_assoc]

def collections (F : Action D X) : Action D (Set X) where
  act U S := F.act U '' S
  one S := by
    rw [show F.act 1=id from funext F.one,Set.image_id]
  mul a b S := by
    rw [Set.image_image]
    exact congrArg (fun g => g '' S) (funext (F.mul a b))

def operations (F : Action D X) : Action D (X → X) where
  act U f x := F.act U (f (F.act Uᴴ x))
  one f := by funext x; rw [conjTranspose_one,F.one,F.one]
  mul a b f := by funext x; rw [conjTranspose_mul,F.mul a b,F.mul b.adj a.adj]

theorem invariant_sets {F : Action D X} {S : Set (Set X)}
    (s : S.Finite) (h : ∀ V, allowed D V → ∀ L ∈ S, F.act V '' L ∈ S)
    (a : allowed D U) {L : Set X} (p : L ∈ S) :
    F.act U '' L=L :=
  no_permutation (F:=collections F) (fun _ b _ q => h _ b _ q) s a p

theorem equivariant {F : Action D X} {S : Set (X → X)}
    (s : S.Finite)
    (h : ∀ V, allowed D V → ∀ f ∈ S, (fun x => F.act V (f (F.act Vᴴ x))) ∈ S)
    (a : allowed D U) {f : X → X} (p : f ∈ S) (x : X) :
    F.act U (f x) = f (F.act U x) := by
  have b := no_permutation (F:=operations F) (fun _ c _ q => h _ c _ q) s a p
  have k := congrFun b (F.act U x)
  change F.act U (f (F.act Uᴴ (F.act U x))) = _ at k
  rwa [← F.mul a.adj a,show Uᴴ*U=1 from (unitary.mem_iff.mp a.1).1,F.one] at k

theorem preserves_input_symmetries {S : Set (Operator I → Operator I)}
    (s : S.Finite)
    (h : ∀ V, allowed D V → ∀ f ∈ S, (fun X => V * f (Vᴴ * X * V) * Vᴴ) ∈ S)
    (a : allowed D U) {f : Operator I → Operator I} (p : f ∈ S)
    (q : U*Q*Uᴴ=Q) : U*f Q*Uᴴ=f Q := by
  have k (V) (v : allowed D V) (g) (b : g ∈ S) :
      (fun x => (transport D).act V (g ((transport D).act Vᴴ x))) ∈ S := by
    simpa only [transport,conjTranspose_conjTranspose] using h _ v g b
  have e := equivariant (F:=transport D) s k a p Q
  change U*f Q*Uᴴ=f (U*Q*Uᴴ) at e
  rwa [q] at e

end ClockFlow.Conserving
