import EscapeOps
import EscapeState
import WeightEigen

/-! # The common invariant domain at a fixed scalar potential

The fixed potential need only have a stationary zero after the
cosmological term is included. The lapse and shift remain arbitrary.
-/
noncomputable section
namespace ADM.Quantum.Escape
open TorusSpace Wheeler HJ Weight
open Wheeler.Poly (Uses ev)
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 200000

variable {B : Set ℝ} {c : ℝ} (hc : c ∈ B)
  {p : Wave} {u : Interaction} {Λ : ℝ}
include hc

theorem vanish_gamma (N : R) {a b : Poly L} (ha : Uses (Allowed B) a) (hb : Uses (Allowed B) b) :
    Vanish (Allowed B) (assignment c) (Poly.gamma (γ N) a b) := by
  induction a with
  | lit => exact ⟨trivial,rfl⟩
  | atom a => exact vanish_delta (fun b h => contraction hc N a b ha h) hb
  | add _ _ ih ik =>
    exact ⟨⟨(ih ha.1).1,(ik ha.2).1⟩,by simp [(ih ha.1).2,(ik ha.2).2]⟩
  | mul _ _ ih ik =>
    exact ⟨⟨⟨(ih ha.1).1,ha.2⟩,ha.1,(ik ha.2).1⟩,by simp [(ih ha.1).2,(ik ha.2).2]⟩

theorem vanish_kin (N : R) {a : Poly L} (ha : Uses (Allowed B) a) :
    Vanish (Allowed B) (assignment c) (Poly.kin (γ N) a) := by
  induction a with
  | lit | atom => exact ⟨trivial,rfl⟩
  | add _ _ ih ik =>
    exact ⟨⟨(ih ha.1).1,(ik ha.2).1⟩,by simp [(ih ha.1).2,(ik ha.2).2]⟩
  | mul a b ih ik =>
    have t := vanish_gamma hc N (a := a) (b := b) ha.1 ha.2
    exact ⟨⟨⟨⟨(ih ha.1).1,ha.2⟩,ha.1,(ik ha.2).1⟩,trivial,t.1⟩,
      by simp [(ih ha.1).2,(ik ha.2).2,t.2]⟩

theorem vanish_free (N : R) {a : Poly L} (ha : Uses (Allowed B) a) :
    Vanish (Allowed B) (assignment c) (Poly.H (γ N) 0 a) :=
  ⟨⟨⟨trivial,(vanish_kin hc N ha).1⟩,(kill_zero B c).1,ha⟩,
    by simp [(kill_zero B c).2,(vanish_kin hc N ha).2]⟩

private theorem spatial (s : region.calculus.Shift)
    (hs : ∀ a, Allowed B a → Killed (Allowed B) (assignment c) (s.S a))
    (hp : p ∈ domain (Allowed B)) : Silent (consistent hc) (Calculus.D s p) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := mem_domain.mp hp
  rw [Calculus.D_wave]
  exact (Silent.of_wave (consistent hc) (vanish_delta hs ha) (vanish_delta hs hb)).smul _

theorem tangent_silent (X : Vec R) (hp : p ∈ domain (Allowed B)) :
    Silent (consistent hc) (D X p) := spatial hc _ (shift hc X) hp

theorem deform_silent (N M : R) (hp : p ∈ domain (Allowed B)) :
    Silent (consistent hc) (S N M p) := spatial hc _ (metricShift hc N M) hp

theorem kinetic (N : R) (hp : p ∈ domain (Allowed B)) :
    Silent (consistent hc) (gravK N p) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := mem_domain.mp hp
  rw [gravK,Calculus.H_wave]
  exact Silent.of_wave (consistent hc) (vanish_free hc N ha) (vanish_free hc N hb)

theorem normal_silent (h : Stationary B u Λ) (N : R) (hp : p ∈ domain (Allowed B)) :
    Silent (consistent hc) (H u Λ N p) := by
  rw [H_base,potential_eq,mult_add,LinearMap.add_apply,LinearMap.add_apply]
  exact (kinetic hc N hp).add ((Silent.of_mult (consistent hc) (kill_U hc N) hp).add
    (Silent.of_mult (consistent hc)
      (kill_top hc (matter_eigen (effective u Λ) N) (h.critical N)) hp))

theorem solves (h : Stationary B u Λ) (N : R) : Solves (state hc) u Λ N 0 :=
  fun p => ⟨(normal_silent hc h N p.property).mem,
    ((normal_silent hc h N p.property).value _).trans (zero_mul _).symm⟩

#print axioms vanish_gamma
#print axioms tangent_silent
#print axioms deform_silent
#print axioms kinetic
#print axioms normal_silent
#print axioms solves
end ADM.Quantum.Escape
