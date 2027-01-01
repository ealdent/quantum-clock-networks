import OrderFreeze
import ExpandingLower
import HJJetPolynomial

/-! # Differentiating mixed-Hessian waves by commutators with atoms -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

open HJ.Oscillation

variable {z : Q} {F : ℝ → Q} {d : ℂ} {A : Op}

def TangentAction (F : ℝ → Q) (z : Q) (d : ℂ) (A : Op) :=
  ∀ a : L, ∃ b : ℂ, HasDerivAt (fun t => (region.calculus.value (F t) a : ℂ)) b 0 ∧
    ∀ p : Wave, (br A (mult a) p).val z = d * b * p.val z

theorem TangentAction.wave (e : TangentAction F z d A) (s : F 0 = z) (k : A seed = 0)
    (p : Wave) : ∃ b : ℂ, HasDerivAt (fun t => p.val (F t)) b 0 ∧ (A p).val z = d * b := by
  apply induct_wave (fun p => ∃ b : ℂ, HasDerivAt (fun t => p.val (F t)) b 0 ∧
    (A p).val z = d * b) _ _ _ _ p
  · refine ⟨0,?_,by rw [k,w_zero,mul_zero]⟩
    simp only [seed_apply]
    exact hasDerivAt_const _ _
  · rintro x y ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
    exact ⟨u+v,hu.add hv,by rw [map_add,w_add,eu,ev,mul_add]⟩
  · rintro r x ⟨u,hu,eu⟩
    exact ⟨r*u,hu.const_mul r,by rw [map_smul,w_smul,eu,mul_left_comm]⟩
  · rintro a x ⟨u,hu,eu⟩
    obtain ⟨v,hv,ev⟩ := e a
    have c := hv.mul hu
    rw [s] at c
    refine ⟨v * x.val z + (region.calculus.value z a : ℂ) * u,?_,?_⟩
    · simp only [mult_apply]; exact c
    · rw [commute_apply,w_add,ev,mult_apply,eu]; ring

theorem TangentAction.eval (e : TangentAction F z d A) (s : F 0 = z) (k : A seed = 0)
    (p : Wave) {u : ℂ} (h : HasDerivAt (fun t => p.val (F t)) u 0) :
    (A p).val z = d * u := by
  obtain ⟨b,hb,y⟩ := e.wave s k p
  exact y.trans (congrArg (d * ·) (hb.unique h))

#print axioms TangentAction.wave
#print axioms TangentAction.eval
end Order

end ADM.Quantum.Response
