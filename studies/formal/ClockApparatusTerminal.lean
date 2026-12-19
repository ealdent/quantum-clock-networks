import Formal.ClockApparatusShared

/-!
Use either just the comparison word or a superposition
including both adjacent words. The two probes have the
same bank vector and the dials remain at zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Offset

def branch (g : ℝ) (a b : Bool) : ℂ :=
  if a && b then 1 else if a || b then g else 0

variable (A B : Family (ZMod d) X) (i : ZMod d) (g : ℝ) (v : Flag.Window d → ℂ)
def terminal (t : Space d X) :=
  if t.1=(0,0) then
    branch g t.2.1.1 t.2.1.2.1 * (offsets A B).vec i t.2.2.1 * v (t.2.1.2.2,t.2.2.2)
  else 0

def layer (c : Bool) := attach ((offsets A B).vec i) (fun j => v (c,j))

theorem terminal_row (p : Choice d) (l : Flags) :
    row (terminal A B i g v) p l =
    if p=(0,0) then branch g l.1 l.2.1 • layer A B i v l.2.2 else 0 := by
  funext x
  by_cases h : p = (0,0) <;> simp [row,terminal,h,layer,Offset.attach,mul_assoc]

theorem last_blocks (p : Choice d) (a b : Bool) (z : X × X) :
    Flag.part (terminal A B i g v) p a b z =
      if p=(0,0) then (branch g a b * (offsets A B).vec i z) • v else 0 := by
  funext j
  simp only [Flag.part,terminal]
  split <;> rfl

theorem on_terminal (M : Operator (Flag.Window d)) :
    Flag.lift M X (terminal A B i g v) = terminal A B i g (M v) := by
  funext t
  rcases t with ⟨p,⟨a,b,c⟩,z,j⟩
  change M (Flag.part (terminal A B i g v) p a b z) (c,j) =
    Flag.part (terminal A B i g (M v)) p a b z (c,j)
  rw [last_blocks,last_blocks]
  split
  · rw [map_smul]
  rw [map_zero]

theorem terminal_mass :
    weight (terminal A B i g v) = (1+2*g^2)*weight v := by
  have w : ∑ z, Complex.normSq ((offsets A B).vec i z) = 1 := by
    apply Complex.ofReal_injective
    exact (dot_self _).symm.trans (((offsets A B).orth i i).trans (by simp))
  rw [← Flag.norm_partition,Flag.localSum,sum_eq_single (0,0)]
  · simp only [last_blocks,if_true,smul_mass,map_mul,← sum_mul,← mul_sum,w]
    simp [branch,Complex.normSq_ofReal]
    left
    ring
  · intro p _ h
    simp [last_blocks,h,weight]
  simp

end ClockNetwork.Apparatus
