import TorusSharpLaunchPacket

/-! # Exact centered Husimi moment of a sharp shear eigenstate -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc Space neutral ket law matrix coeff momentum analyze)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

open AntiWick.Infinite (analyze_sum resolution_sq)
open AntiWick.Infinite.Occupation (raised raised_analyze_ae)
open AntiWick.Infinite.Packet (Labels)

variable {i : Fin 5} {z : ℂ} {x y : ↥neutral}

private theorem creator_ae (hy : ∀ μ : AllOcc,
    y.val μ = amp (μ.count (mode i)) * x.val (μ.erase (mode i))) :
    ∀ᵐ a ∂law AllMode, analyze AllMode y.val a =
      conj (a (mode i)) * analyze AllMode x.val a := by
  letI : Countable AllMode := AntiWick.Infinite.allMode_countable
  apply raised_analyze_ae
  let g (μ : AllOcc) := mode i ::ₘ μ
  have hi : Function.Injective g := fun _ _ => (Multiset.cons_inj_right _).mp
  have hz (μ : AllOcc) (hm : μ ∉ Set.range g) :
      y.val μ • AntiWick.Infinite.mode μ = 0 := by
    have hn : mode i ∉ μ := fun h => hm ⟨_,Multiset.cons_erase h⟩
    simp [hy,Multiset.count_eq_zero_of_notMem hn]
  refine ((hi.hasSum_iff hz).mpr (analyze_sum y.val)).congr_fun fun μ => ?_
  simp only [Function.comp_apply,g,hy,Multiset.erase_cons_head,Multiset.count_cons_self,
    amp,Nat.cast_add,Nat.cast_one,raised]

/-- The excess unit in this anti-Wick moment is exact. It is therefore
possible to compare localization to the actual coherent center with no
assumption about any other modes or the total particle number. -/
theorem EigenSlot.husimi_variance (he : EigenSlot i z x) (hx : ‖x‖ = 1) :
    Integrable (fun a : Labels => ‖a (mode i) - z‖^2 * ‖analyze AllMode x.val a‖^2)
      (law AllMode) ∧
    (∫ a, ‖a (mode i) - z‖^2 * ‖analyze AllMode x.val a‖^2 ∂law AllMode) = 1 := by
  obtain ⟨y,hn,hy⟩ := he.creator hx
  have hv := (he.centered hx hy hn).1
  let v := y - conj z • x
  have hv' : ‖v.val‖ = 1 := hv
  have ha : (fun a => ‖analyze AllMode v.val a‖^2) =ᵐ[law AllMode]
      (fun a => ‖a (mode i) - z‖^2 * ‖analyze AllMode x.val a‖^2) := by
    change (fun a => ‖analyze AllMode (y.val - conj z • x.val) a‖^2) =ᵐ[law AllMode] _
    rw [map_sub,map_smul]
    filter_upwards [creator_ae hy,Lp.coeFn_sub (analyze AllMode y.val)
      (conj z • analyze AllMode x.val),Lp.coeFn_smul (conj z) (analyze AllMode x.val)]
      with a e e' e''
    rw [e',Pi.sub_apply,e'',Pi.smul_apply,smul_eq_mul,e,← sub_mul,← map_sub,
      norm_mul,Complex.norm_conj,mul_pow]
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable
    (analyze AllMode v.val))).mp (Lp.memLp _)
  refine ⟨hi.congr ha,(integral_congr_ae ha.symm).trans ?_⟩
  rw [resolution_sq,hv',one_pow]

#print axioms EigenSlot.husimi_variance
end ADM.Quantum.Sharp.Free
