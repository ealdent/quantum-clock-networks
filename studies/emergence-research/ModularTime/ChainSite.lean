import ModularTime.ChainReturns

noncomputable section
namespace ModularTime.Harmonics
open Real Set Filter Topology
open Finset
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Two alternating linear operations together with the incoming site
and its coordinate functional. D is the active tail. -/
structure Site (V : Type*) [AddCommGroup V] [Module ℂ V] where
  A : Module.End ℂ V
  B : Module.End ℂ V
  e : V
  q : V →ₗ[ℂ] ℂ
  unit : q e=1
  D : Submodule ℂ V
  active : e ∈ D
  forward : ∀ v ∈ D, A v ∈ D
  backward : ∀ v ∈ D, q v=0 → B v ∈ D ∧ q (B v)=0

namespace Site

variable (s : Site V)

def step : Module.End ℂ V :=
  s.B.comp (s.A - (s.q.comp s.A).smulRight s.e)

theorem apply_step (x : V) :
    s.step x = s.B (s.A x - s.q (s.A x) • s.e) := rfl

def first : Seq := moments s.step s.e (s.q.comp s.A)
def walk : Seq := moments (s.A*s.B) s.e s.q

theorem constant : s.first 0 = s.q (s.A s.e) := by
  simp [first,moments]

theorem stays (x : V) (h : x ∈ s.D) : s.step x ∈ s.D :=
  (s.backward _ (s.D.sub_mem (s.forward x h) (s.D.smul_mem _ s.active))
    (by rw [map_sub,map_smul,smul_eq_mul,s.unit,mul_one,LinearMap.comp_apply,sub_self])).1

/-- At the initial site B fixes the input. The full moments are obtained
by summing the sequence of returns, with no truncation. -/
theorem full (h : s.B s.e=s.e) : Returns 1 s.first (fun i => s.walk (i+1)) := by
  let z := fun i : ℕ => ((s.B*s.A)^i) s.e
  have r : ∀ n, z (n+1) = s.step (z n) +
      (1:ℂ) • (s.q.comp s.A) (z n) • s.e := by
    intro n
    rw [apply_step,map_sub,map_smul,h,LinearMap.comp_apply,one_smul,sub_add_cancel]
    simp only [z,pow_succ',Module.End.mul_apply]
  have m (n : ℕ) : ((s.A*s.B)^(n+1)) s.e = s.A (z n) := by
    induction n with
    | zero => simp [z,Module.End.mul_apply,h]
    | succ n ih =>
      rw [pow_succ' _ (n+1),Module.End.mul_apply,ih]
      simp only [z,pow_succ',Module.End.mul_apply]
  have v : (fun i => s.walk (i+1)) = fun i => (s.q.comp s.A) (z i) := by
    funext i
    simp only [walk,moments,m,LinearMap.comp_apply]
  rw [v]
  exact renewal _ _ _ _ z (by simp [z]) r

end Site

end ModularTime.Harmonics

