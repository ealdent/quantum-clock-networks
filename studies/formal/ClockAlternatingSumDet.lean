import Formal.ClockGridRadiusFinite

/-!
On a batch whose length equals the state rank, the signed sum over all orders of a fixed list is a determinant. Its action on the column space factors into a row scalar and a common functional.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.AlternatingSum
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open SumCapacity (Can Alphabet word)
open GridRadius (Hidden Feasible Best Fits)
attribute [-instance] Fintype.decidablePiFintype
variable {v : Fin d → ℤ} {R D : ℕ} {u : Fin d → Z}
variable {S : Finset (I → Z)} {X Y : I → Z}
variable {P Q : Finset (Fin d)} {U : Matrix Z I ℂ} {V : Matrix I Z ℂ}


def alt (X : I → Z) (w : (I → Z) → ℂ) :=
  ∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : ℂ) * w (X ∘ σ)

def select (U : Matrix Z I ℂ) (X : I → Z) := U.submatrix X id
def functional (V : Matrix I Z ℂ) (w : (I → Z) → ℂ) :=
  ∑ Y, (V.submatrix id Y).det * w Y

omit [Fintype Z] in
theorem determinant (X Y : I → Z) (ρ : Mat Z) :
    alt X (fun x => plain ρ I x Y) = (ρ.submatrix X Y).det := by
  rw [Matrix.det_apply']
  rfl

omit [Fintype Z] in
theorem separate (U : Matrix Z I ℂ) (V : Matrix I Z ℂ) (X Y : I → Z) :
    alt X (fun x => plain (U*V) I x Y) =
      (select U X).det * (V.submatrix id Y).det := by
  rw [determinant,← Matrix.det_mul]
  rfl

theorem factor (U : Matrix Z I ℂ) (V : Matrix I Z ℂ) (X : I → Z) (w : (I → Z) → ℂ) :
    alt X (op (plain (U*V) I) w) = (select U X).det * functional V w := by
  unfold functional
  rw [mul_sum]
  calc
    _ = ∑ Y, alt X (fun x => plain (U*V) I x Y) * w Y := by
      simp only [alt,BinarySign.apply,mul_sum,sum_mul,mul_assoc]
      exact sum_comm
    _ = _ := sum_congr rfl fun Y _ => by rw [separate,mul_assoc]

end ClockNetwork.AlternatingSum
