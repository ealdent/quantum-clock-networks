import Formal.ClockSpectrumCharacteristic

/-!
A block mode lifts to the physical space. The edge form can be
transposed without changing its two endpoint signs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

open Universal
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (f : Flags → ℂ) (g : Flags → V)

theorem transpose_edge (x y : Flags) :
    (∑ l, f l • Universal.difference g l x y) =
      ∑ l, Universal.difference f l x y • g l := by
  simp only [Universal.difference,smul_add,add_smul,smul_ite,ite_smul,
    smul_zero,zero_smul,sum_add_distrib]
  simp only [sum_ite_eq,mem_univ,if_true,sub_smul,smul_sub]
  abel

theorem transpose_block (a b r : ℝ) :
    (∑ l, f l • reduce a b r g l) = ∑ l, reduce a b r f l • g l := by
  simp only [reduce,graphForm,smul_add,add_smul,sum_add_distrib,transpose_edge]
  congr 1
  exact sum_congr rfl fun i _ => by rw [smul_comm (f i),smul_smul]; rfl

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (A B : Family (ZMod d) X) (φ ψ : Source d)
variable {α β : Source d} {w : Device d X → ℂ} {a b r : ℝ}

def mode (α β : Source d) (w : Device d X → ℂ) (q : Flags → ℂ) :=
  ∑ l, q l • sheet A B α β w l

theorem lift (h : weight φ=1) (k : weight ψ=1)
    (s : Rate φ α a) (m : Rate ψ β b) (p : Rate (initialState A B) w r)
    (e : ℝ) (v : Solves a b r e f) :
    Eigen (Offset.law A B φ ψ) e (mode A B α β w f) := by
  simp only [Eigen,mode,map_sum,map_smul,invariant A B φ ψ h k s m p,
    transpose_block,v _,smul_sum,mul_smul]

end ClockNetwork.Spectrum
