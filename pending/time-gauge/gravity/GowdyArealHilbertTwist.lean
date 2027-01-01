import GowdyArealSum
import GowdyArealFree

/-! # Endpoint phases are detected by translations of quantum log scale -/
noncomputable section
namespace ADM.Gowdy.ArealHilbert
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Weyl
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def rotate (t : ℝ) : Op E where
  toFun x := phase t • x
  invFun x := phase (-t) • x
  left_inv x := by dsimp only; rw [← mul_smul,← phase_add,neg_add_cancel,phase_zero,one_smul]
  right_inv x := by dsimp only; rw [← mul_smul,← phase_add,add_neg_cancel,phase_zero,one_smul]
  map_add' x y := smul_add _ x y
  map_smul' c x := smul_comm _ c x
  norm_map' x := by change ‖phase t • x‖ = ‖x‖; rw [norm_smul,phase_norm,one_mul]

variable (F : ArealSum.Family E) (κ : ℝ)

def offset (κ l a b : ℝ) : ℝ := κ * (b-a) * l

def twistedAt (l : ℝ) : Dynamics E where
  U a b := ((F.D l).U a b).trans (rotate (offset κ l a b))
  self a x := by
    change phase (offset κ l a a) • (F.D l).U a a x = x
    rw [(F.D l).self,show offset κ l a a = 0 by simp [offset],phase_zero,one_smul]
  comp a b c x := by
    change phase (offset κ l b c) • (F.D l).U b c
      (phase (offset κ l a b) • (F.D l).U a b x) =
      phase (offset κ l a c) • (F.D l).U a c x
    rw [map_smul,(F.D l).comp,← mul_smul,← phase_add,
      show offset κ l b c + offset κ l a b = offset κ l a c by unfold offset; ring]
  joint := by
    have hc : Continuous (fun z : ℝ × ℝ × E => offset κ l z.1 z.2.1) := by
      unfold offset
      fun_prop
    exact (phase_cont.comp hc).smul (F.D l).joint

def twisted : ArealSum.Family E where
  D := twistedAt F κ
  joint := by
    have hc : Continuous (fun z : ℝ × ℝ × ℝ × E => offset κ z.1 z.2.1 z.2.2.1) := by
      unfold offset
      fun_prop
    exact (phase_cont.comp hc).smul F.joint

theorem twisted_ae (a b : ℝ) (x : Kin E) :
    ⇑((twisted F κ).combine.U a b x) =ᵐ[volume] fun l =>
      phase (offset κ l a b) • F.combine.U a b x l := by
  refine ((twisted F κ).combine_ae a b x).trans ?_
  filter_upwards [F.combine_ae a b x] with l h
  rw [h]
  rfl

theorem twisted_shift (a b d : ℝ) (x : Kin E) :
    (twisted F κ).combine.U b a (shift d ((twisted F κ).combine.U a b x)) =
      phase (-(κ * (b-a) * d)) • F.combine.U b a (shift d (F.combine.U a b x)) := by
  apply Lp.ext
  refine ((twisted F κ).shift_ae a b d x).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
  filter_upwards [F.shift_ae a b d x] with l h
  change phase (offset κ l b a) • (F.D l).U b a
      (phase (offset κ (l-d) a b) • (F.D (l-d)).U a b (x (l-d))) =
    phase (-(κ * (b-a) * d)) • F.combine.U b a (shift d (F.combine.U a b x)) l
  rw [h,map_smul,← mul_smul,← phase_add,
    show offset κ l b a + offset κ (l-d) a b = -(κ * (b-a) * d) by unfold offset; ring]

theorem twisted_fixed (l a b : ℝ) (A : E →L[ℂ] E) (x : E) :
    ((twisted F κ).D l).U b a (A (((twisted F κ).D l).U a b x)) =
      (F.D l).U b a (A ((F.D l).U a b x)) := by
  change phase (offset κ l b a) • (F.D l).U b a
    (A (phase (offset κ l a b) • (F.D l).U a b x)) = _
  rw [map_smul,map_smul,← mul_smul,← phase_add,
    show offset κ l b a + offset κ l a b = 0 by unfold offset; ring,phase_zero,one_smul]

theorem twisted_detected {x : Kin E} (hx : x ≠ 0) :
    (twisted F Real.pi).combine.U 1 0 (shift 1 ((twisted F Real.pi).combine.U 0 1 x)) ≠
      F.combine.U 1 0 (shift 1 (F.combine.U 0 1 x)) := by
  have hh : phase (-(Real.pi * (1-0) * 1)) = -1 := by
    simp [phase,Complex.exp_neg,Complex.exp_pi_mul_I]
  rw [twisted_shift,hh,neg_one_smul]
  intro h
  have hs : (2:ℂ) • F.combine.U 1 0 (shift 1 (F.combine.U 0 1 x)) = 0 := by
    rw [two_smul,← eq_neg_iff_add_eq_zero]
    exact h.symm
  have hz := (smul_eq_zero.mp hs).resolve_left (by norm_num)
  have hn : ‖x‖ = 0 := by
    have hn := congrArg norm hz
    simpa only [LinearIsometryEquiv.norm_map,norm_zero] using hn
  exact hx (norm_eq_zero.mp hn)

#print axioms twisted_fixed
#print axioms twisted_detected
#print axioms twistedAt
#print axioms twisted_ae
#print axioms twisted_shift

end ADM.Gowdy.ArealHilbert
