import ClockFlow.FluxRecord
import ClockFlow.PhaseCharacter

/-! Joint rephasing of the two test projectors preserves the
single-system current. No dephasing channel needs to act. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Matrix Finset PhaseOrbit
open scoped ComplexConjugate
variable {I : Type*}

def phased (x : Signs I) (P : Obs I) : Obs I :=
  Matrix.of fun i j => P i j * char x i j

def wave (x : Signs I) (a : I → ℂ) : I → ℂ := fun i => a i * z x i

theorem wave_ray (x : Signs I) (d : ℝ) (a : I → ℂ) :
    phased x (beam d a) = beam d (wave x a) := by
  ext i j : 1
  simp only [phased,of_apply,beam_entry,wave,char,map_mul]
  ring

theorem char_cancel (x : Signs I) (i j k : I) :
    char x i k * char x k j = char x i j := by
  calc
    _ = char x i j * char x k k := by unfold char; ring
    _ = _ := by rw [PhaseOrbit.self,mul_one]

variable [Fintype I]
theorem phased_ray (x : Signs I) {B : Obs I} (h : Ray B) : Ray (phased x B) := by
  obtain ⟨d,a,p,b,rfl⟩ := h
  refine ⟨d,wave x a,p,?_,wave_ray x d a⟩
  rw [← b,bracket,bracket]
  apply sum_congr rfl
  intro i _
  rw [wave,map_mul]
  calc
    _ = char x i i * (conj (a i)*a i) := by unfold char; ring
    _ = _ := by rw [PhaseOrbit.self,one_mul]

theorem phased_pair (x : Signs I) {B C : Obs I} (h : Pair B C) :
    Pair (phased x B) (phased x C) := by
  refine ⟨phased_ray x h.1,phased_ray x h.2.1,?_⟩
  ext i j : 1
  rw [Matrix.mul_apply]
  have g : (∑ k, B i k * C k j) = 0 := by rw [← Matrix.mul_apply,h.2.2,zero_apply]
  calc
    _ = ∑ k, B i k * C k j * char x i j := by
      apply sum_congr rfl
      intro k _
      simp only [phased,of_apply]
      rw [mul_mul_mul_comm,char_cancel]
    _ = 0 := by rw [← sum_mul,g,zero_mul]
    _ = _ := rfl

theorem phased_flux (x : Signs I) (A : Edge I) (B C : Obs I) :
    flux A (phased x B) (phased x C) = flux A B C := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [angle,phased,of_apply]
  rw [mul_mul_mul_comm (B i j),char_cancel,PhaseOrbit.self,mul_one]

def term (W : Double I) (B C : Obs I) (u v : I × I) (x : Signs I) : ℝ :=
  (diff W u v * (B v.1 u.1 * C v.2 u.2) * factor x (v.1,u.1) (u.2,v.2)).re

theorem term_sum (W : Double I) (B C : Obs I) (x : Signs I) :
    imbalance W (phased x B) (phased x C) = ∑ u, ∑ v, term W B C u v x := by
  rw [net_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  simp only [term,phased,Matrix.of_apply,factor,char,map_mul,starRingEnd_apply,star_star]
  congr 1
  ring

end ClockFlow.Flux.Record
