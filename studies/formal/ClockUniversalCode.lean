import Formal.ClockUniversalCommon

/-!
Expand arbitrary superpositions of valid cells.
This includes all prepared histories as well as states
with different amplitudes at each flag word.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (L : Model d X Y)
abbrev Index (d : ℕ) := Choice d × Flags
def vector (i : Index d) := cell L.A L.B i.1 i.2
def code := expand (vector L)
def Within (u : Space d X → ℂ) := ∃ a, code L a = u
def wordWeights (z : Offset.Policy d) (i : Index d) := amp 5 * z i.1

theorem special (z : Offset.Policy d) : code L (wordWeights z) = encode L.A L.B z := by
  funext t
  rcases t with ⟨p,m,k⟩
  rw [code,expand,Fintype.sum_prod_type,sum_eq_single p]
  · rw [sum_eq_single m]
    · simp [wordWeights,vector,cell,encode]
    · intro i _ h
      simp [vector,cell,Ne.symm h]
    simp
  · intro q _ h
    simp [vector,cell,Ne.symm h]
  simp

theorem code_product (c : Index d → ℂ) (r : Y → ℂ) :
    Apparatus.product (code L c) r = expand (fun i : Index d => col L i.1 i.2 r) c := by
  funext t
  simp only [code,expand,Apparatus.product,vector,col,sum_mul,mul_assoc]

theorem inner_expansion {K D : Type} [Fintype K] [Fintype D]
    (A : Operator D) (f g : K → D → ℂ) (u v : K → ℂ) :
    dot (expand f u) (A (expand g v)) =
      ∑ i, conj (u i) * ∑ j, v j * dot (f i) (A (g j)) := by
  have e : A (expand g v) = expand (fun j => A (g j)) v := by
    simp only [expand_eq,map_sum,map_smul]
  rw [e,left_sum]
  simp only [right_sum]

end ClockNetwork.Universal
