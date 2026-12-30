import ModularTime.DistantSlot

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Probing
open Finset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Free phase at the same positive time π/3. -/
def tick (x : ℝ) : ℂ := Complex.exp ((↑(-Real.pi*x/3) : ℂ)*Complex.I)

theorem tick_norm (x : ℝ) : ‖tick x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem opposite (x : ℝ) : tick (4+x) = -tick (1+x) := by
  have e : tick (4+x) * Complex.exp (↑Real.pi*Complex.I) = tick (1+x) := by
    rw [tick,tick,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [Complex.exp_pi_mul_I,mul_neg_one] at e
  rw [←e,neg_neg]

def evolved (x : ℝ) (z : H) : H × H :=
   (first (tick (1+x) • first z 0) (tick (4+x) • second z 0),
    second (tick (1+x) • first z 0) (tick (4+x) • second z 0))

theorem moves_entirely (x : ℝ) (z : H) : evolved x z = (0,tick (1+x) • z) := by
  rw [evolved,opposite]
  simp only [first,second,add_zero,sub_zero,neg_smul,add_neg_cancel,smul_zero,
     sub_neg_eq_add]
  have h : c • (tick (1+x) • (c • z)) = (1/2 : ℂ) • (tick (1+x) • z) := by
    rw [smul_comm (tick (1+x)) c,← mul_smul,c_sq]
  rw [smul_add,h,← add_smul,show (1/2 : ℂ)+1/2 = 1 by norm_num,one_smul]

/-- Perfect distinction at finite bandwidth. The true evolution stays
in the original slot and the rival sends it to the orthogonal one. -/
theorem perfect (x : ℝ) (z : H) (hz : ‖z‖ = 1) :
    ‖tick (2+x) • z‖ = 1 ∧ (evolved x z).1 = 0 ∧ ‖(evolved x z).2‖ = 1 := by
  simp [moves_entirely,norm_smul,tick_norm,hz]

end ModularTime.Comparison.Probing
end
