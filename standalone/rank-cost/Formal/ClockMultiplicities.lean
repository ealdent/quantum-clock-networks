import Formal.ClockProducts
import Formal.ClockExpansion

/-!
Group all binary product states by the number of excited
rings. The full two-level product space has 2^m vectors and
at most m+1 distinct energies, even for entangled inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X]

variable {G : Operator X} {δ : ℝ} (P : Pair G δ) {m : ℕ}

abbrev Bits (m : ℕ) := Fin m → Bool
def basisBits (m : ℕ) : Family (Bits m) (Fin m → X) where
  vec := word P
  orth := word_dot P

def number (a : Bits m) : Fin (m+1) :=
  ⟨count a,by
    have p : count a ≤ ∑ _ : Fin m, 1 := sum_le_sum fun _ _ => by split <;> omega
    simp at p
    exact Nat.lt_succ_of_le p⟩

def blockCoeffs (c : Bits m → ℂ) (k : Fin (m+1)) (a : Bits m) :=
  if number a = k then c a else 0

def levelWave (c : Bits m → ℂ) (k : Fin (m+1)) :=
  expand (basisBits P m).vec (blockCoeffs c k)

def frequency (m : ℕ) (δ : ℝ) (k : Fin (m+1)) := (m:ℝ) + k.val*δ

variable (c : Bits m → ℂ)
theorem eigen_block (k : Fin (m+1)) :
    Eigen (copies G (Fin m)) (frequency m δ k) (levelWave P c k) := by
  have p (a : Bits m) : Eigen (copies G (Fin m)) (frequency m δ (number a))
      ((basisBits P m).vec a) := by
    simpa only [frequency,number,basisBits,Fintype.card_fin] using word_energy P a
  rw [Eigen,levelWave,apply_expansion _ _ _ (fun a => frequency m δ (number a)) p]
  funext x
  rw [Pi.smul_apply,smul_eq_mul,expand,expand,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases b : number i = k
  · simp only [blockCoeffs,b,if_true]; ring
  simp [blockCoeffs,b]

theorem combine_blocks :
    expand (levelWave P c) (fun _ => 1) = expand (basisBits P m).vec c := by
  funext x
  simp only [expand,levelWave,one_mul]
  rw [sum_comm]
  simp [blockCoeffs]

theorem block_mass :
    (∑ k, weight (levelWave P c k)) = weight (expand (basisBits P m).vec c) := by
  have e (a : Bits m → ℂ) : weight (expand (basisBits P m).vec a) = weight a := by
    apply Complex.ofReal_injective
    rw [← dot_self,Family.coordinates,dot_self]
  simp only [levelWave,e]
  simp only [weight]
  rw [sum_comm]
  simp [blockCoeffs,apply_ite Complex.normSq]

end ClockNetwork.Register
