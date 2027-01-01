import SlicePacketSpectrum
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Translation on the Hilbert direct sum over nonzero spatial characters. -/
noncomputable section
namespace ADM.Slice.Packet
open Filter Set WaveSharp
open scoped Topology Real ComplexConjugate InnerProductSpace
open LocalAction.Torus (chord chord_gt_iff chord_symm)
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 920000
variable {R : ℝ} {x y : X}

abbrev Space (E : Type) [NormedAddCommGroup E] := lp (fun _ : Mode => E) 2
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A single scalar unitary on each fiber. Its definition does not use the radius. -/
def U (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (d : X) :
    Space E →ₗᵢ[ℂ] Space E where
  toFun v := ⟨fun k => phase (angle k.val d) • v k,by
    apply memℓp_gen
    simpa only [norm_smul,phase_norm,one_mul] using
      ((memℓp_gen_iff (p:=2) (by norm_num)).mp (lp.memℓp v))⟩
  map_add' v w := by
    apply lp.ext
    funext k
    exact smul_add (phase (angle k.val d)) (v k) (w k)
  map_smul' z v := by
    apply lp.ext
    funext k
    exact smul_comm (phase (angle k.val d)) z (v k)
  norm_map' v := by
    rw [lp.norm_eq_tsum_rpow (by norm_num),lp.norm_eq_tsum_rpow (by norm_num) v]
    apply congrArg (fun s : ℝ => s ^ (1 / ENNReal.toReal 2))
    apply tsum_congr
    intro i
    change ‖phase (angle i.val d) • v i‖ ^ ENNReal.toReal 2 = _
    rw [norm_smul,phase_norm,one_mul]

theorem U_apply (d : X) (v : Space E) (k : Mode) :
    U E d v k = phase (angle k.val d) • v k := rfl

theorem U_add (d e : X) (v : Space E) : U E (d+e) v = U E d (U E e v) := by
  apply lp.ext
  funext k
  rw [U_apply,U_apply,U_apply,angle_add,phase_add,smul_smul]

theorem U_zero (v : Space E) : U E 0 v = v := by
  apply lp.ext
  funext k
  simp [U_apply,angle,phase]

theorem U_cancel (d : X) (v : Space E) : U E d (U E (-d) v) = v := by
  rw [← U_add,add_neg_cancel,U_zero]

theorem U_fixed {v : Space E} (hv : ∀ d, U E d v = v) : v = 0 := by
  apply lp.ext
  funext k
  obtain ⟨j,hj⟩ := Function.ne_iff.mp k.property
  change k.val j ≠ 0 at hj
  have hj' : (k.val j : ℝ) ≠ 0 := by exact_mod_cast hj
  let d : X := Pi.single j (π / (k.val j : ℝ))
  have he : angle k.val d = π := by
    rw [angle,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [d,mul_div_cancel₀ _ hj']
    · intro i _ hi
      simp [d,hi]
  have h := congrArg (fun u : Space E => u k) (hv d)
  change U E d v k = v k at h
  rw [U_apply,he,phase,Complex.exp_pi_mul_I,neg_one_smul] at h
  change v k = 0
  exact (neg_eq_self ℂ E).mp h

theorem U_period (j : Fin 3) (d : X) (v : Space E) :
    U E (d + Pi.single j (2*π)) v = U E d v := by
  rw [U_add]
  apply congrArg (U E d)
  apply lp.ext
  funext k
  have he : angle k.val (Pi.single j (2*π)) = k.val j * (2*π) := by
    rw [angle,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro i _ hi
      simp [hi]
  rw [U_apply,he,phase,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_mul,
    Complex.ofReal_ofNat,mul_assoc,Complex.exp_int_mul_two_pi_mul_I,one_smul]

#print axioms U_add
#print axioms U_fixed
#print axioms U_period
end ADM.Slice.Packet
