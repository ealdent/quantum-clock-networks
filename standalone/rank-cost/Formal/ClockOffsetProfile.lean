import Formal.ClockOffsetTransport

/-!
Positive mode of the five-vertex flag Laplacian with
one unit of extra potential at its first vertex.
A rational interval fixes its energy to twelve places.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

structure Profile where
  level : ℝ
  r : ℝ
  a : ℝ
  c : ℝ
  e : ℝ
  low : 133801737490/10^12 ≤ level
  high : level ≤ 133801737491/10^12
  root : 3*r-2*a = level*r
  side : 2*a-r-c = level*a
  join : 3*c-2*a-e = level*c
  endpt : e-c = level*e
  root_pos : 0 < r
  side_pos : 0 < a
  join_pos : 0 < c
  end_pos : 0 < e

def cubic (x : ℝ) := x^3-8*x^2+16*x-2

theorem bracket : ∃ t : ℝ, 133801737490/10^12 ≤ t ∧
    t ≤ 133801737491/10^12 ∧ cubic t = 0 := by
  have h := intermediate_value_Icc (a:=(133801737490:ℝ)/10^12)
    (b:=133801737491/10^12) (f:=cubic) (by norm_num) (by unfold cubic; fun_prop)
  obtain ⟨t,⟨a,b⟩,e⟩ := h (show (0:ℝ) ∈ Set.Icc _ _ by
    constructor <;> norm_num [cubic])
  exact ⟨t,a,b,e⟩

theorem profile_exists : Nonempty Profile := by
  obtain ⟨t,h,k,g⟩ := bracket
  have h₁ : 0 < 1-t := by linarith
  have h₂ : 2 < 3-t := by linarith
  have h₃ : 0 < (2-t)*(3-t)-2 := by nlinarith
  have h₄ : 0 < ((2-t)*(3-t)-2)/(1-t) := div_pos h₃ h₁
  refine ⟨⟨t,2,3-t,(2-t)*(3-t)-2,((2-t)*(3-t)-2)/(1-t),h,k,?_,?_,?_,?_,
    by norm_num,by linarith,h₃,h₄⟩⟩
  · ring
  · ring
  · field_simp
    unfold cubic at g
    linear_combination (t-1)*g
  field_simp
  ring

namespace Profile
variable (p : Profile)
theorem positive : 0 < p.level := by linarith [p.low]
theorem below : p.level < 1 := by linarith [p.high]
theorem root_id : 1 + (1-p.a/p.r) + (1-p.a/p.r) = p.level := by
  have := p.root_pos
  field_simp
  linarith [p.root]
theorem side_id : (1-p.r/p.a) + (1-p.c/p.a) = p.level := by
  have := p.side_pos
  field_simp
  linarith [p.side]
theorem join_id : (1-p.a/p.c) + (1-p.a/p.c) + (1-p.e/p.c) = p.level := by
  have := p.join_pos
  field_simp
  linarith [p.join]
theorem end_id : 1-p.c/p.e = p.level := by
  have := p.end_pos
  field_simp
  linarith [p.endpt]
end Profile

end ClockNetwork.Offset
