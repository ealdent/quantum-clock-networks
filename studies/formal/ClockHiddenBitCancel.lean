import Formal.ClockHiddenBitPhysicalPart

/-!
One prepared vector lies entirely in the yes subspace. The second
differs by two phases and lies entirely in the no subspace. Use the
same two phases for every nonzero coupling, of either sign.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {F K : Operator X} {e t : ℝ}

open Spectrum
namespace Block
variable (D : Block F K P e)

def other (a b : ℂ) :=
  turn (turn D.bright (D.component r2.value) a) (D.component r8.value) b

omit [Fintype X] in
theorem off : ∃ a b : ℂ, Complex.normSq a = 1 ∧ Complex.normSq b = 1 ∧
    P (D.other a b) = 0 := by
  obtain ⟨a,b,h,k,d⟩ := phases
  refine ⟨a,b,h,k,?_⟩
  have y : P D.bright = D.bright := D.yes
  rw [other,turn,turn,map_add,map_add,map_smul,map_smul,D.response_at,
    D.response_at,y,smul_smul,smul_smul]
  have m := congrArg (fun z : ℂ => z • D.bright) d
  simpa only [add_smul,one_smul,zero_smul] using m

omit [Fintype X] in
theorem other_free (a b : ℂ) : Eigen F e (D.other a b) := by
  have k (t : ℝ) : Eigen F e (D.component t) := D.at_free _ _
  have g : Eigen F e D.bright := D.free _
  rw [Eigen,other,turn,turn,map_add,map_add,g,map_smul,map_smul,k,k,
    smul_add,smul_add,smul_comm (a-1),smul_comm (b-1)]

theorem same_k (s : SymmetricOp K) {a b : ℂ}
    (h : Complex.normSq a = 1) (j : Complex.normSq b = 1) :
    Same K D.bright (D.other a b) :=
  together s (D.part r2.zero first.1.ne') (D.part r8.zero second.1.ne)
    (earlier r2 r8 (by decide)).ne h j

theorem same_full (s : SymmetricOp F) (r : SymmetricOp K) {c : ℝ} (l : c ≠ 0)
    {a b : ℂ} (h : Complex.normSq a = 1) (j : Complex.normSq b = 1) :
    Same (F+(c:ℂ) • K) D.bright (D.other a b) :=
  together (Stationary.combined s r c) (D.full l r2.zero first.1.ne')
    (D.full l r8.zero second.1.ne) (fun m => (earlier r2 r8 (by decide)).ne
      (mul_left_cancel₀ l (add_left_cancel m))) h j
end Block

end ClockNetwork.HiddenBit
