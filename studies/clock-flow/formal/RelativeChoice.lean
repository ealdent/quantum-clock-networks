import ClockFlow.RelativeStart
import ClockFlow.StaticPhase

/-! An independent reference eigenstate retains a rephasing symmetry.
Any finite equivariant list of joint states or effects is still blind. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Matrix J I ℂ} {G W : Obs J} {M : Obs I}

variable {S : Type*} [Fintype S] {V : S → Obs (Bool × J)}

def rephase (θ : ℝ) (P : Obs (Bool × J)) : Obs (Bool × J) :=
  Matrix.of fun x y => P x y * Static.phase
    ((if x.1 then θ else 0) - (if y.1 then θ else 0))

def covariant (V : S → Obs (Bool × J)) :=
  ∀ s θ, ∃ t, rephase θ (V s) = V t

omit [Fintype J] [DecidableEq J] in
theorem finite (h : covariant V) (s : S) (x y : Bool × J) (n : x.1 ≠ y.1) :
    V s x y = 0 := by
  apply Static.vanishes _ (fun t => V t x y)
  intro θ
  cases a : x.1 <;> cases b : y.1
  · exact False.elim (n (a.trans b.symm))
  · obtain ⟨t,r⟩ := h s (-θ)
    exact ⟨t,by simpa [rephase,a,b] using congrArg (fun P : Obs (Bool × J) => P x y) r⟩
  · obtain ⟨t,r⟩ := h s θ
    exact ⟨t,by simpa [rephase,a,b] using congrArg (fun P : Obs (Bool × J) => P x y) r⟩
  exact False.elim (n (a.trans b.symm))

theorem ref_invariant (h : covariant V) (s : S) :
    there J flag * V s = V s * there J flag := by
  ext ⟨a,i⟩ ⟨b,j⟩ : 1
  have k : V s (false,i) (true,j)=0 := finite h s _ _ (by simp)
  have q : V s (true,i) (false,j)=0 := finite h s _ _ (by simp)
  cases a <;> cases b <;>
    simp [there,flag,Matrix.mul_apply,Fintype.sum_prod_type,k,q]

theorem start_symmetry (g : legal G) (a : carriedBy G W) (θ : ℝ) :
    rephase θ (onlySide (mark G) W) = onlySide (mark G) W := by
  ext ⟨b,i⟩ ⟨k,j⟩ : 1
  cases b <;> cases k <;> simp [rephase,start_product g a,Static.phase]

theorem no_list (h : Images X Y) (v : covariant V) (s : S) (M : Obs I) :
    let T := mark (plane X Y)
    trace (V s * onlySide T (onlySide X M)) = trace (V s * onlySide T (onlySide Y M)) :=
  private_side h M (Or.inr (ref_invariant v s))

end ClockFlow.RelativeCode
