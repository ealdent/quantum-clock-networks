import Formal.ClockTwoReadOpposite

/-!
The missing central Fourier component gives a linear constraint on every reachable vector. A unit spike at any one central word violates it.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwoRead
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

open SumCapacity (Can)
attribute [-instance] Fintype.decidablePiFintype

variable {S T : Finset (Bool → Site d)} {X Y : Bool → Site d} {z : ℝ}


def coeff (r : ℕ) (y : Site d) (k : Fin r) :=
  (amount d r : ℂ) * conj (atom d k.val y)

theorem entry (i : Fin d) (y : Site d) (r : ℕ) :
    band d r (i,i) y = ∑ k : Fin r, coeff r y k * node i ^ k.val := by
  simp only [band,Matrix.sum_apply,Matrix.smul_apply,ray,Matrix.vecMulVec_apply,Pi.star_apply,
    Complex.star_def,Complex.real_smul,BandClock.diagonal,coeff]
  exact sum_congr rfl fun _ _ => by ring

theorem column (a : 2*r ≤ d) (Y : Bool → Site d) :
    ∑ i : Fin d, node i ^ r * plain (band d r) Bool (central i) Y = 0 := by
  simp only [Batch.plain,Fintype.prod_bool,central,Bool.false_eq_true,if_false,if_true,entry,
    sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun l _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  calc
    _ = coeff r (Y true) k * coeff r (Y false) l *
        ∑ i : Fin d, node i ^ r * (node i ^ k.val * node (opposite i) ^ l.val) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [absent a,mul_zero]

theorem missing (a : 2*r ≤ d) (w : (Bool → Site d) → ℂ) :
    ∑ i : Fin d, node i ^ r * op (plain (band d r) Bool) w (central i) = 0 := by
  simp only [BinarySign.apply,mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_eq_zero fun Y _ => by rw [← sum_mul,column a,zero_mul]

theorem deficient (p : 0 < r) (a : 2*r ≤ d) :
    ¬Covers (plain (band d r) Bool) (group (FlatClock.first d) r ((d:ℝ)-1)) := by
  intro c
  let j : Fin d := ⟨0,by omega⟩
  obtain ⟨w,b⟩ := c (fun X => if key true X = j then 1 else 0)
  have e := missing a w
  simp only [fun i => b _ (inside p i),key,central,if_true,mul_ite,mul_one,
    mul_zero,sum_ite_eq',mem_univ] at e
  exact (left_ne_zero_of_mul_eq_one (BandClock.cancel j r)) e

end ClockNetwork.TwoRead
