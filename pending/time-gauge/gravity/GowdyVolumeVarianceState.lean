import GowdyVolumeVarianceProjection

/-! # A one-dimensional joint range

The tent is nonzero at the origin for every real field spacing. A
vector fixed at every site is consequently determined by its value
at the zero configuration, including when the tent vanishes away
from that configuration. -/

noncomputable section
namespace ADM.Gowdy.VolumeVariance
open VolumeRotor VolumeGraph VolumeTrial
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200

variable {N m : ℕ} [NeZero N] [NeZero m]
variable (δ η hbar : ℝ)

omit [NeZero m] in
theorem rest_update (i : ZMod N) (c : Config N m) (u : ZMod m × ZMod m) :
    rest δ η (Function.update c i u) i = rest δ η c i := by
  refine Finset.prod_congr rfl ?_
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem Q_state (i : ZMod N) :
    Q N m δ η i (state N m δ η hbar).val = (state N m δ η hbar).val := by
  refine (Q_fixed δ η i _).mpr fun c => ?_
  refine ⟨(‖product N m δ η‖ : ℂ)⁻¹ * (rest δ η c i : ℂ),fun u => ?_⟩
  rw [state_apply,amplitude_at δ η _ i,Function.update_self,rest_update,Complex.ofReal_mul,
    mul_left_comm]

theorem state_unit (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    ‖(state N m δ η hbar).val‖ = 1 := state_norm N m δ η hbar

theorem origin_unique (x : Space N m) (hx : ∀ i, Q N m δ η i x = x) (h₀ : x 0 = 0) :
    x = 0 := by
  have he (S : Finset (ZMod N)) (c : Config N m) (hc : ∀ i, i ∉ S → c i = 0) :
      x c = 0 := by
    induction S using Finset.induction_on generalizing c with
    | empty =>
      have h : c = 0 := funext fun i => hc i (Finset.notMem_empty i)
      rw [h,h₀]
    | @insert i S _ ih =>
      have h : x (Function.update c i 0) = 0 := by
        apply ih
        intro j hj
        by_cases hji : j = i
        · rw [hji,Function.update_self]
        rw [Function.update_of_ne hji]
        exact hc j (by simp [hji,hj])
      obtain ⟨a,ha⟩ := (Q_fixed δ η i x).mp (hx i) c
      rw [ha,profile_zero] at h
      have hz : a = 0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
      have hz' := ha (c i)
      rw [Function.update_eq_self,hz,mul_zero] at hz'
      exact hz'
  ext c
  exact he Finset.univ c (fun i hi => False.elim (hi (Finset.mem_univ i)))

theorem origin_ne (N m : ℕ) [NeZero N] [NeZero m] (δ η hbar : ℝ) :
    (state N m δ η hbar).val 0 ≠ 0 := by
  intro h
  have hz := origin_unique δ η (state N m δ η hbar).val (Q_state δ η hbar) h
  have he := state_unit N m δ η hbar
  rw [hz,norm_zero] at he
  exact zero_ne_one he

theorem joint_range (x : Space N m) (hx : ∀ i, Q N m δ η i x = x) :
    ∃ a : ℂ, x = a • (state N m δ η hbar).val := by
  let v := (state N m δ η hbar).val
  let a := x 0 / v 0
  refine ⟨a,sub_eq_zero.mp (origin_unique δ η (x-a • v) ?_ ?_)⟩
  · intro i
    rw [map_sub,map_smul,hx]
    unfold v
    rw [Q_state]
  rw [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ (x 0) (origin_ne N m δ η hbar)).symm

#print axioms rest_update
#print axioms Q_state
#print axioms state_unit
#print axioms origin_unique
#print axioms origin_ne
#print axioms joint_range

end ADM.Gowdy.VolumeVariance
