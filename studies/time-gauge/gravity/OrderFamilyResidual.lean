import OrderFamilyGraph

/-! # Pointwise estimates on measured residuals for all nonempty constraint words -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace Family
variable {B : Theory} {S : Sector B} {n k l : ℤ} {p q : E}

namespace Lifted

variable (P : Lifted B) (i : ℕ) (b d : ℂ) {z : Q}

def equations (B : Theory) (xs : List Op) := ∀ A ∈ xs, Generator B A

theorem equations.adm {xs : List Op} (h : equations B xs) : Mellin.ADMword xs := by
  intro A a
  rcases h A a with ⟨N,e⟩|d
  · exact Or.inl ⟨_,_,N,e⟩
  · exact Or.inr d

theorem weighted_bound {w : ℝ → ℂ} {a : ℂ} (h : Tendsto w atTop (𝓝 a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ‖w t‖ ≤ C :=
  ⟨‖a‖+1,by positivity,(h.norm.eventually (gt_mem_nhds (lt_add_one _))).mono
    (fun _ e => le_of_lt e)⟩

theorem residual {xs : List Op} (h : equations B xs) (ne : xs ≠ []) (hz : ShapeTime.Regular z) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop,
      ‖amp (-(degree i)) t * P.answer i b d xs (path z t)‖ ≤ C := by
  have e := (P.base.solves i).words ne h
  have u := (P.tick.solves i).words ne h
  obtain ⟨v,hv⟩ := e.coefficient (vacuumRead B z)
  obtain ⟨w,hw⟩ := u.coefficient (clockRead B hz)
  obtain ⟨C,hC,k⟩ := weighted_bound hv
  obtain ⟨D,hD,l⟩ := weighted_bound hw
  refine ⟨‖factor B z‖ * (‖b‖ * C + ‖d‖ * D) + 1,by positivity,?_⟩
  filter_upwards [k,l] with t ht hd
  rw [vacuum_at,act_at] at ht
  rw [clock_at B hz u.mem,norm_mul,norm_mul,rotate_norm,one_mul] at hd
  rw [norm_mul] at ht
  rw [answer,envelope,norm_mul,norm_mul,factor_norm]
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [mul_add,norm_mul,norm_mul,mul_left_comm _ ‖b‖,mul_left_comm _ ‖d‖]
  exact add_le_add (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _))

#print axioms equations.adm
#print axioms residual

end Lifted
end Family
end Order

end ADM.Quantum.Response
