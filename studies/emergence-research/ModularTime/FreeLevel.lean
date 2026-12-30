import ModularTime.AmbientPrice

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Ambient
variable {p B s : ℝ} {x q u d : I → ℝ}

def gaps : Fin 3 → ℝ := ![0,π,0]
def root : Fin 3 → ℝ := ![√2/2,√2/2,0]
def price (b s : ℝ) := 2*b^2*((1+s/π)^2+(s/π)^2)
def seed (b s : ℝ) : Fin 3 → ℝ :=
  ![√2*b*(1+s/π),-(√2*b*(s/π)),√(1-price b s)]

theorem norm_root : unit root := by
  rw [unit,Fin.sum_univ_three]
  simp [root,div_pow]
  norm_num

theorem cancellation : null gaps (pops root) := by
  rw [null,Fin.sum_univ_three]
  simp [root,gaps,pops,Complex.exp_pi_mul_I]

theorem used (b s : ℝ) (k : price b s < 1) : unit (seed b s) := by
  rw [unit,Fin.sum_univ_three]
  simp [seed,mul_pow,sq_sqrt (sub_pos.mpr k).le]
  unfold price
  ring

def mix (b s : ℝ) (i : Fin 3) := root i * seed b s i

theorem entries (b s : ℝ) :
    mix b s 0 = b*(1+s/π) ∧ mix b s 1 = -(b*(s/π)) ∧ mix b s 2 = 0 := by
  have z := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp [mix,root,seed]
  constructor
  · linear_combination b*(1+s/π)/2*z
  linear_combination b*(s/π)/2*z

theorem linear (b s : ℝ) :
    Extra.prefixMatch (energy gaps s) (mix b s) b 2 := by
  obtain ⟨i,j,k⟩ := entries b s
  intro n h
  rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
  · rw [Fin.sum_univ_three,i,j,k]
    ring
  rw [Fin.sum_univ_three,i,j,k]
  simp [gaps,energy]
  have t := pi_pos
  field_simp
  ring

theorem leaves {b : ℝ} (v : 0 < b) (k : 0 < s) :
    ¬Extra.prefixMatch (energy gaps s) (mix b s) b (2+1) := by
  obtain ⟨t,u,r⟩ := entries b s
  intro e
  have o := e 2 (by decide)
  rw [Fin.sum_univ_three,t,u,r] at o
  simp [gaps,energy] at o
  have j := pi_pos
  field_simp at o
  nlinarith [mul_pos (mul_pos (mul_pos k j) v) (add_pos k j)]

end Ambient

end Bandwidth

end ModularTime.Krylov
end
