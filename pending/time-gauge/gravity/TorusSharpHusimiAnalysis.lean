import TorusSharpBackground
import TorusSharpJoint

/-! # The physical coherent-state transform on the common shear graph -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc neutral law momentum analyze)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

open AntiWick.Infinite (analyze_sum resolution_sq)
open AntiWick.Infinite.Occupation (raised raised_analyze_ae)

variable {h : ℝ} {i : Fin 5} {x y q p : ↥neutral}

/-- Density of the centered second moment relative to the reference Gaussian. -/
def husimiError (i : Fin 5) (h : ℝ) (α : ℂ) (x : ↥neutral) (z : Labels) : ℝ :=
  ‖(Real.sqrt h : ℂ) * z (mode i) - α‖^2 * ‖analyze AllMode x.val z‖^2

namespace Husimi

/-- The creation vector from the two *unscaled* graph values. -/
def creator (h : ℝ) (q p : ↥neutral) : ↥neutral :=
  q - (1/2:ℂ) • ((-Complex.I * (h:ℂ))⁻¹ • p)

private theorem creator_test (hh : h ≠ 0) (hq : (x,q) ∈ graph (Q i))
    (hp : (x,p) ∈ graph (P h i)) (μ : Occ) :
    ⟪j (e μ),creator h q p⟫_ℂ = ⟪j (lower i (e μ)),x⟫_ℂ := by
  have hc : -Complex.I * (h:ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hh)
  have he := graph_weak (Q_sym i) hq (e μ)
  have hd := graph_weak (P_sym h i) hp (e μ)
  rw [Q,LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,
      inner_smul_left,inner_add_left,map_div₀,map_one,map_ofNat] at he
  rw [P,LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub,
      inner_smul_left,inner_sub_left,map_mul,map_neg,Complex.conj_I,
      Complex.conj_ofReal,neg_mul (-Complex.I),neg_mul (-Complex.I * (h:ℂ))] at hd
  rw [creator,inner_sub_right,inner_smul_right,inner_smul_right,← he,← hd,
    mul_neg,inv_mul_cancel_left₀ hc]
  ring

private theorem ket_coeff (μ : Occ) (x : ↥neutral) :
    ⟪j (e μ),x⟫_ℂ = x.val μ.val := by
  rw [j_e]
  exact AntiWick.basis_left μ.val x.val

theorem creator_coeff (hh : h ≠ 0) (hq : (x,q) ∈ graph (Q i))
    (hp : (x,p) ∈ graph (P h i)) (μ : AllOcc) :
    (creator h q p).val μ = amp (μ.count (mode i)) * x.val (μ.erase (mode i)) := by
  by_cases hm : momentum μ = 0
  · have e := creator_test hh hq hp ⟨μ,hm⟩
    rw [lower_e,map_smul,inner_smul_left,conj_amp,ket_coeff,ket_coeff] at e
    exact e
  rw [(creator h q p).property _ hm]
  by_cases hu : mode i ∈ μ
  · have hk : momentum (μ.erase (mode i)) ≠ 0 := by
      rwa [← momentum_mode i,Multiset.cons_erase hu]
    rw [x.property _ hk,mul_zero]
  rw [Multiset.count_eq_zero_of_notMem hu,amp_zero,zero_mul]

theorem creator_ae (hh : h ≠ 0) (hq : (x,q) ∈ graph (Q i))
    (hp : (x,p) ∈ graph (P h i)) :
    ∀ᵐ a ∂law AllMode, analyze AllMode (creator h q p).val a =
      conj (a (mode i)) * analyze AllMode x.val a := by
  letI : Countable AllMode := AntiWick.Infinite.allMode_countable
  apply raised_analyze_ae
  let g (μ : AllOcc) := mode i ::ₘ μ
  have hi : Function.Injective g := fun _ _ => (Multiset.cons_inj_right _).mp
  have hz (μ : AllOcc) (hm : μ ∉ Set.range g) :
      (creator h q p).val μ • AntiWick.Infinite.mode μ = 0 := by
    have hn : mode i ∉ μ := fun h => hm ⟨_,Multiset.cons_erase h⟩
    rw [creator_coeff hh hq hp,Multiset.count_eq_zero_of_notMem hn,amp_zero,zero_mul,zero_smul]
  refine ((hi.hasSum_iff hz).mpr (analyze_sum (creator h q p).val)).congr_fun fun μ => ?_
  simp only [Function.comp_apply,g,creator_coeff hh hq hp,Multiset.erase_cons_head,
    Multiset.count_cons_self,amp,Nat.cast_add,Nat.cast_one,raised]

/-- Integrability and exact identity for any complex center on the common graph. -/
theorem integrated (hh : h ≠ 0) (hq : (x,q) ∈ graph (Q i))
    (hp : (x,p) ∈ graph (P h i)) (α : ℂ) :
    Integrable (husimiError i h α x) (law AllMode) ∧
    (∫ a, husimiError i h α x a ∂law AllMode) =
      ‖(Real.sqrt h:ℂ) • creator h q p - conj α • x‖^2 := by
  let v := (Real.sqrt h:ℂ) • creator h q p - conj α • x
  have ha : (fun a => ‖analyze AllMode v.val a‖^2) =ᵐ[law AllMode]
      husimiError i h α x := by
    change (fun a => ‖analyze AllMode ((Real.sqrt h:ℂ) • (creator h q p).val -
      conj α • x.val) a‖^2) =ᵐ[law AllMode] _
    rw [map_sub,map_smul,map_smul]
    filter_upwards [creator_ae hh hq hp,
      Lp.coeFn_sub ((Real.sqrt h:ℂ) • analyze AllMode (creator h q p).val)
        (conj α • analyze AllMode x.val),
      Lp.coeFn_smul (Real.sqrt h:ℂ) (analyze AllMode (creator h q p).val),
      Lp.coeFn_smul (conj α) (analyze AllMode x.val)] with a e e' ea eb
    simp only [husimiError,e',Pi.sub_apply,ea,eb,Pi.smul_apply,smul_eq_mul,e]
    rw [← mul_assoc,← sub_mul,← Complex.conj_ofReal (Real.sqrt h),← map_mul,← map_sub,
      norm_mul,Complex.norm_conj,mul_pow,Complex.conj_ofReal]
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
    (analyze AllMode v.val))).mp (Lp.memLp _)
  refine ⟨hi.congr ha,(integral_congr_ae ha.symm).trans ?_⟩
  rw [resolution_sq]
  rfl

#print axioms creator_coeff
#print axioms creator_ae
#print axioms integrated
end Husimi

end ADM.Quantum.Sharp.Free
