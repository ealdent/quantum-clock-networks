import ClockFlow.PairConnected
import ClockFlow.WordPermute

/-! Transport the joint operations from the word basis back to the
original cost matrices. -/
noncomputable section
namespace ClockFlow.TwoSite
open Matrix Rungs Cells Finset
open scoped ComplexConjugate
variable {n : ℕ}

def embed (U : Table n) : Op (2^n) := Matrix.of fun i j =>
  ((2:ℂ)^n)⁻¹ * ∑ t, ∑ s, word t i * U t s * conj (word s j)

theorem embed_action (U : Table n) (s : Word n) :
    embed U *ᵥ word s = ∑ t, U t s • word t := by
  funext i
  simp only [mulVec,dotProduct,embed,of_apply,mul_assoc,sum_mul,← mul_sum,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  conv_lhs =>
    rhs; arg 2; ext t
    rw [← mul_sum,sum_comm]
  simp only [← mul_sum,word_dual,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  simp only [mul_sum]
  exact sum_congr rfl fun t _ => by
    have z : (2:ℂ)^n ≠ 0 := by exact pow_ne_zero _ (by norm_num)
    field_simp

theorem embed_one : embed (1 : Table n) = 1 := by
  apply word_ext
  intro s
  simp [embed_action,one_apply,ite_smul]

theorem embed_mul (U V : Table n) : embed (U*V) = embed U * embed V := by
  apply word_ext
  intro s
  rw [← mulVec_mulVec,embed_action,embed_action,mulVec_sum]
  simp only [mulVec_smul,embed_action,Finset.smul_sum,smul_smul,mul_apply,Finset.sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun r _ => by rw [mul_comm]

theorem embed_star (U : Table n) : embed Uᴴ = (embed U)ᴴ := by
  apply Matrix.ext
  intro i j
  simp only [embed,of_apply,conjTranspose_apply,← starRingEnd_apply,map_mul,map_sum,
    map_inv₀,map_pow,map_ofNat,starRingEnd_self_apply]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by ring

theorem embed_reversible {U : Table n} (u : Reversible U) : Reversible (embed U) := by
  rw [Reversible,← embed_star,← embed_mul,← embed_mul,u.1,u.2,embed_one]
  exact ⟨rfl,rfl⟩

theorem embed_forbidden : embed (forbidden n) = flat (2^n) := by
  apply word_ext
  intro s
  rw [embed_action,word_sector]
  simp only [forbidden,diagonal_apply,ite_smul,zero_smul,sum_ite_eq',mem_univ,if_true,one_smul]

theorem inverse_action (A : Op (2^n)) :
    embed (Matrix.of fun t s : Word n => ((2:ℂ)^n)⁻¹*entry A t s) = A := by
  apply word_ext
  intro s
  rw [embed_action]
  simp only [of_apply,MulAction.mul_smul,← Finset.smul_sum]
  change ((2:ℂ)^n)⁻¹ • (∑ t, overlap t (A *ᵥ word s) • word t) = _
  rw [resolution,inv_smul_smul₀ (pow_ne_zero _ (by norm_num : (2:ℂ)≠0))]

theorem entry_embed (U : Table n) (t s : Word n) :
    entry (embed U) t s = U t s * (2:ℂ)^n := by
  change (fun i => conj (word t i)) ⬝ᵥ (embed U *ᵥ word s) = _
  rw [embed_action,dotProduct_sum]
  simp only [dotProduct_smul,smul_eq_mul]
  simp only [dotProduct,word_dual,mul_ite,mul_zero,
    sum_ite_eq,mem_univ,if_true]

theorem embed_injective : Function.Injective (embed (n := n)) := by
  intro U V h
  apply Matrix.ext
  intro t s
  apply mul_right_cancel₀ (pow_ne_zero n (by norm_num : (2:ℂ) ≠ 0))
  rw [← entry_embed,← entry_embed,h]

end ClockFlow.TwoSite
