import Formal.ClockBandClockRoot

/-!
Use the first r orthogonal Fourier modes on the matched
labels. Each mode is left unnormalized, with squared
length d.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandClock
open Readout Resonance Register Offset Apparatus Grouped

open OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}

abbrev Site (d : ℕ) := Fin d × Fin d
def atom (d : ℕ) (k : ℕ) (x : Site d) :=
  if x.1 = x.2 then node x.1 ^ k else 0

theorem diagonal (i : Fin d) (k : ℕ) : atom d k (i,i) = node i ^ k := if_pos rfl

theorem cross (i j : Fin d) (k : ℕ) (n : i ≠ j) : atom d k (i,j) = 0 := if_neg n

theorem characters {k l : ℕ} (u : k < d) (v : l < d) :
    ∑ i : Fin d, conj (node i ^ k) * node i ^ l = if k = l then (d:ℂ) else 0 := by
  by_cases e : k=l
  · subst l
    simp only [mul_comm (conj _),cancel,if_true,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one]
  rw [if_neg e]
  let z := conj (root d ^ k) * root d ^ l
  have p := primitive (Nat.zero_lt_of_lt u)
  have a : z ≠ 1 := by
    intro h
    have g := congrArg (fun t => root d ^ k * t) h
    dsimp only [z] at g
    rw [← mul_assoc,root_cancel,one_mul,mul_one] at g
    exact e (p.pow_inj u v g.symm)
  have c : z ^ d = 1 := by
    simp only [z,mul_pow,← map_pow,pow_right_comm _ _ d,p.pow_eq_one,one_pow,map_one,one_mul]
  have b (i : Fin d) : conj (node i ^ k) * node i ^ l = z ^ i.val := by
    simp only [node,z,mul_pow,← map_pow,pow_right_comm _ i.val]
  simp only [b]
  rw [Fin.sum_univ_eq_sum_range (fun t => z ^ t)]
  apply mul_left_cancel₀ (sub_ne_zero.mpr a)
  rw [mul_geom_sum,mul_zero,c,sub_self]

theorem orthogonal {k l : ℕ} (u : k < d) (v : l < d) :
    dot (atom d k) (atom d l) = if k = l then (d:ℂ) else 0 := by
  rw [dot,Fintype.sum_prod_type,← characters u v]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem i (mem_univ _),diagonal,diagonal]
  exact fun j _ h => by rw [cross i j _ (Ne.symm h),map_zero,zero_mul]

end ClockNetwork.BandClock
