import ColouredCubicPlane
import ColouredCubicCount

/-! # The three-particle Gram matrix with all bosonic multiplicities -/
noncomputable section
namespace ADM.Quantum.HalfFock.ColouredCubic
open DensityCov.Momentum (Label cosine sine)
open TorusSpace Filter Axis WhiteCubic
open scoped Topology InnerProductSpace ComplexConjugate
open Classical
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000


def turn (p : Pair) : Pair := (p.2,last p)

theorem last_turn (p : Pair) : last (turn p) = p.1 := by
  simp only [turn,last]
  abel

theorem last_swap (p : Pair) : last p.swap = last p := by
  simp only [last,Prod.fst_swap,Prod.snd_swap,add_comm p.2 p.1]

/-- Symmetry under a 3-cycle and one transposition. -/
def Bose {α : Type*} (A : Pair → α) : Prop :=
  (∀ p, A (turn p) = A p) ∧ (∀ p, A p.swap = A p)

theorem shell_bose : Bose shell := by
  constructor
  · intro p
    rw [shell,last_turn,shell]
    change max (max (level p.2) (level (last p))) (level p.1) = _
    omega
  · intro p
    rw [shell,last_swap,shell,Prod.fst_swap,Prod.snd_swap,max_comm (level p.2)]

private theorem pair_kr (p q : Pair) : kr p q =
    kr p.1 q.1 * kr p.2 q.2 * kr (last p) (last q) := by
  by_cases h : p.1 = q.1
  · by_cases g : p.2 = q.2
    · rw [Prod.ext h g]
      simp [kr]
    · have u : p ≠ q := fun e => g (congrArg Prod.snd e)
      simp [kr,g,u]
  · have u : p ≠ q := fun e => h (congrArg Prod.fst e)
    simp [kr,h,u]

/-- Repeated momenta are counted with their stabilizer, not discarded. -/
theorem gram (p q : Pair) :
    ⟪ket p,ket q⟫_ℂ = kr p q + kr (turn p) q + kr (turn (turn p)) q +
      kr p.swap q + kr (turn p).swap q + kr (turn (turn p)).swap q := by
  rw [ket_pair]
  simp only [pair_kr,last_swap,last_turn,Prod.fst_swap,Prod.snd_swap]
  simp only [turn]
  rw [show last (p.2,last p) = p.1 from last_turn p]
  ring

def band (n : ℕ) : Finset Pair :=
  (cap n ×ˢ cap n).filter fun p => shell p ≤ n

theorem mem_band (p : Pair) (n : ℕ) : p ∈ band n ↔ shell p ≤ n := by
  rw [band,Finset.mem_filter]
  exact and_iff_right_of_imp fun h => Finset.mem_product.mpr
    ⟨mem_cap ((shell_bounds _ _).mp h).1.1,mem_cap ((shell_bounds _ _).mp h).1.2⟩

theorem band_tendsto : Tendsto band atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  filter_upwards [eventually_ge_atTop (s.sup shell)] with n hn
  exact fun p hp => (mem_band _ _).mpr ((Finset.le_sup hp).trans hn)

def partialWave (A : Pair → ℂ) (n : ℕ) : Space := ∑ p ∈ band n, A p • ket p

private theorem sum_kr (A : Pair → ℂ) (n : ℕ) (p : Pair) :
    ∑ q ∈ band n, A q * kr p q = if shell p ≤ n then A p else 0 := by
  simp only [kr,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,mem_band]

theorem partialWave_read {A : Pair → ℂ} (ha : Bose A) (n : ℕ) (p : Pair) :
    ⟪ket p,partialWave A n⟫_ℂ = if shell p ≤ n then 6 * A p else 0 := by
  simp only [partialWave,inner_sum,inner_smul_right,gram,mul_add,Finset.sum_add_distrib,
    sum_kr,shell_bose.1,shell_bose.2,ha.1,ha.2]
  split <;> ring

#print axioms gram
#print axioms band_tendsto
#print axioms partialWave_read
end ADM.Quantum.HalfFock.ColouredCubic
