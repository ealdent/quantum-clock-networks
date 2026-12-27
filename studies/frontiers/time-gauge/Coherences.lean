import Frontiers.time_gauge.extensions.Density

/-! The central coherence of a product and its two exchange coherences.
A shared phase coin erases the former while keeping the latter. -/
namespace SizeTest
open Complex Matrix SizeRead
noncomputable section

def side (j : Fin 3) : Pair := (1,j)

theorem central (ρ : LocalState) : gain (iid ρ) = 2 * (ρ 1 0 * ρ 1 2) := by
  simp [gain,iid,mid,hi,back]
  ring

theorem exchange {ρ : LocalState} (h : ρ.IsHermitian) (j : Fin 3) :
    iid ρ (side j) (side j).swap = ((‖ρ 1 j‖^2 : ℝ):ℂ) := by
  change ρ 1 j * ρ j 1 = _
  rw [← h.apply j 1,star_def,mul_conj',ofReal_pow]

theorem pure_exchange (a : Triple) (j : Fin 3) :
    iid (ket a) (side j) (side j).swap = ((pop a 1 * pop a j : ℝ):ℂ) := by
  have h : joint a (side j).swap = joint a (side j) := mul_comm _ _
  rw [iid_ket,smul_apply,smul_eq_mul,vecMulVec_apply,Pi.star_apply,h,star_def,mul_conj',
    joint,side,norm_mul]
  simp only [pop,ofReal_mul,ofReal_div,ofReal_pow]
  ring

theorem pure_central (a : Triple) : gain (iid (ket a)) = star (fringe a) := by
  simp only [gain,iid_ket,smul_apply,smul_eq_mul,vecMulVec_apply,Pi.star_apply,joint,mid,
    hi,back,fringe,cross,star_div₀,star_pow,star_mul',star_star]
  simp only [star_def,map_ofNat,conj_ofReal]
  ring

theorem erased (a : Triple) : gain (middle a) = 0 := by
  have z : fringe (tune Real.pi a) = -fringe a := by
    rw [(tuned _ _).2,rotor,mul_comm I,exp_pi_mul_I,neg_one_mul]
  have p : gain (middle a) =
      (gain (iid (ket a)) + gain (iid (ket (tune Real.pi a)))) / 2 := by
    simp only [gain,middle,smul_apply,smul_eq_mul,add_apply]
    ring
  rw [p,pure_central,pure_central,z,star_neg,add_neg_cancel,zero_div]

theorem retained (a : Triple) (j : Fin 3) :
    middle a (side j) (side j).swap = ((pop a 1 * pop a j : ℝ):ℂ) := by
  rw [middle,smul_apply,smul_eq_mul,add_apply,pure_exchange,pure_exchange,(tuned _ _).1]
  ring

def residue (ρ : LocalState) (a : Triple) : Test := iid ρ - middle a

theorem residue_gain (ρ : LocalState) (a : Triple) :
    gain (residue ρ a) = 2 * (ρ 1 0 * ρ 1 2) := by
  rw [← central]
  have e := erased a
  simp only [gain,residue,sub_apply] at e ⊢
  linear_combination -e

theorem residue_side {ρ : LocalState} (h : ρ.IsHermitian) (a : Triple) (j : Fin 3) :
    (residue ρ a (side j) (side j).swap).re = ‖ρ 1 j‖^2 - pop a 1 * pop a j := by
  rw [residue,sub_apply,exchange h,retained,sub_re,ofReal_re,ofReal_re]

end
end SizeTest
