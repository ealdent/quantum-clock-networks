import ModularTime.StepGram

noncomputable section
namespace ModularTime.ReturnSteps
open Set Filter Submodule
open scoped InnerProductSpace Topology

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

structure Action (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] where
  U : ℝ → H ≃ₗᵢ[𝕜] H
  zero : ∀ x, U 0 x = x
  add : ∀ t s x, U (t+s) x = U t (U s x)
  cont : ∀ x, Continuous (fun t => U t x)

def Matches (A : Action 𝕜 H) (B : Action 𝕜 K) (W : H →ₗᵢ[𝕜] K) (s : ℝ) :=
  ∀ x, W (A.U s x) = B.U s (W x)

variable {A : Action 𝕜 H} {B : Action 𝕜 K} {W : H →ₗᵢ[𝕜] K} {h s : ℝ}

theorem Action.inner (A : Action 𝕜 H) (t s : ℝ) (x y : H) :
    ⟪A.U t x,A.U s y⟫_𝕜 = ⟪x,A.U (s-t) y⟫_𝕜 := by
  rw [← (A.U t).inner_map_map x (A.U (s-t) y),← A.add,add_sub_cancel]

theorem Matches.plus (a : Matches A B W h) (b : Matches A B W s) : Matches A B W (h+s) :=
  fun x => by rw [A.add,B.add,a,b]

theorem Matches.minus (a : Matches A B W h) : Matches A B W (-h) := by
  intro x
  apply (B.U h).injective
  rw [← a,← A.add,← B.add,add_neg_cancel,A.zero,B.zero]

theorem Matches.nat (a : Matches A B W h) (q : ℕ) : Matches A B W (q*h) := by
  induction q with
  | zero => intro x; simp [A.zero,B.zero]
  | succ q ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ih.plus a

theorem Matches.extend (a : Matches A B W h) (b : Matches A B W s) (irr : Irrational (s/h)) :
    ∀ t, Matches A B W t := by
  have d : Dense (AddSubgroup.closure {s,h} : Set ℝ) := dense_addSubgroupClosure_pair_iff.mpr irr
  have hX (x) : EqOn (fun t => W (A.U t x)) (fun t => B.U t (W x))
      (AddSubgroup.closure {s,h} : Set ℝ) := by
    intro t ht
    suffices Matches A B W t from this x
    change t ∈ AddSubgroup.closure {s,h} at ht
    induction ht using AddSubgroup.closure_induction with
    | mem t ht =>
      rcases ht with rfl|ht
      · exact b
      · rw [mem_singleton_iff.mp ht]
        exact a
    | zero => intro z; rw [A.zero,B.zero]
    | add _ _ _ _ p q => exact p.plus q
    | neg _ _ p => exact p.minus
  intro t x
  exact (hX x).closure (W.continuous.comp (A.cont x)) (B.cont (W x)) (d t)

end ModularTime.ReturnSteps

