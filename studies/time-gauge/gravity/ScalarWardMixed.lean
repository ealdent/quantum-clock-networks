import ScalarWardTriple
import JetWardLimitMixed

/-! # Weak mixed brackets for scalar lapse, on varying common cores -/
noncomputable section
namespace ADM.Quantum.ScalarWard
open JetWard.Regulated TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1650000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]

variable {A : Scheme E} {D P Q P' Q' : OpNet E} {j : ℕ} {X : Drift}

/-- D is skew, i.e. the infinitesimal spatial action with the factor i
removed. No spatial group, limit of D, or nonzero limiting vector is assumed. -/
structure Tests (A : Scheme E) (j : ℕ) (X : Drift) (D : OpNet E) : Prop where
  skew : ∀ n x y, ⟪D n x,y⟫_ℝ + ⟪x,D n y⟫_ℝ = 0
  initial : Silent A (2*j) (2*j) D
  hd : ∀ f, Silent A (2*j-1) j (JetWard.Regulated.comm D (normal A f) - normal A (act X f))

def Weak (A : Scheme E) (j : ℕ) := ∀ X, ∃ D, Tests A j X D

def Exact (A : Scheme E) :=
  ∀ (n : ℕ) (X : Drift), ∃ D : Module.End ℝ (E n),
    (∀ x y, ⟪D x,y⟫_ℝ + ⟪x,D y⟫_ℝ = 0) ∧
    D (A n).seed = 0 ∧
    ∀ f v, D ((A n).H f v) = (A n).H f (D v) + (A n).H (act X f) v

theorem Exact.weak (h : Exact A) (j : ℕ) : Weak A j := by
  intro X
  choose D hs hi hw using fun n => h n X
  refine ⟨D,hs,?_,?_⟩
  · intro xs ys hx hy
    have hy' : ys = [] := List.length_eq_zero_iff.mp (by omega)
    subst ys
    simp only [Stage.word,hi,inner_zero_right]
    exact tendsto_const_nhds
  · intro f xs ys _ _
    simp only [JetWard.Regulated.comm,normal,Pi.sub_apply,Pi.mul_apply,LinearMap.sub_apply,Module.End.mul_apply,
      hw,add_sub_cancel_left,sub_self,inner_zero_right]
    exact tendsto_const_nhds

namespace Tests
variable (hm : Tests A j X D)
include hm

theorem letter (f : R) : Responds A D j 1 (normal A f) (normal A (act X f)) :=
  ⟨deg_normal A _,hm.hd _⟩

theorem error (hp : Responds A D j j P Q) :
    Silent A j j (D * P - Q) := by
  have e : D * P - Q = JetWard.Regulated.comm D P - Q + P * D := by unfold JetWard.Regulated.comm; abel
  have hh := hp.law
  rw [show 2*j-j=j by omega] at hh
  rw [e]
  exact hh.add (hm.initial.left_seed hp.degree)

theorem cross (hp : Responds A D j j P Q) (hw : Responds A D j j P' Q') :
    Tendsto (fun n => ⟪state A Q n,state A P' n⟫_ℝ + ⟪state A P n,state A Q' n⟫_ℝ)
      atTop (𝓝 0) := by
  have h₁ := ((hm.error hp).test hw.degree)
  have h₂ := ((hm.error hw).test hp.degree)
  have h₃ : Tendsto (fun n => -(⟪state A P' n,state A (D*P-Q) n⟫_ℝ +
      ⟪state A P n,state A (D*P'-Q') n⟫_ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero,neg_zero] using (h₁.add h₂).neg
  apply h₃.congr'
  filter_upwards with n
  simp only [state,Pi.sub_apply,Pi.mul_apply,Module.End.mul_apply,
    LinearMap.sub_apply,inner_sub_right]
  rw [← real_inner_comm (P' n ((A n).seed)) (D n _),
      ← real_inner_comm (P' n ((A n).seed)) (Q n _)]
  linarith [hm.skew n (P n (A n).seed) (P' n (A n).seed)]

theorem diag (hp : Responds A D j j P Q) :
    Tendsto (fun n => ⟪state A Q n,state A P n⟫_ℝ) atTop (𝓝 0) := by
  have he := (hm.cross hp hp).div_const 2
  rw [zero_div] at he
  apply he.congr'
  filter_upwards with n
  rw [real_inner_comm (state A P n) (state A Q n)]
  ring

end Tests
#print axioms Exact.weak
#print axioms Tests.cross
#print axioms Tests.diag
end ADM.Quantum.ScalarWard
