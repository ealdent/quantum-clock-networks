import SliceLocalTiltBase

/-! # Weight derivative in the true commutator on an arbitrary centered probe -/
noncomputable section
namespace ADM.Slice.Local.Slope
open Pair Filter
open LocalWeight (Dom Fixed oneGen pulseGen one_congr)
open Sample.Binary (weights site probe inclined inclined_jet inclined_good inclined_origin
  response pulse_slope coord)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Bool → Frame} {i₀ : Bool} {R A : Surface} {h : ℝ} {Q B : Jet → Op E}
  {k : Fin 3} {K L : Module.End ℂ (Dom F i₀ E)}
  {m : V →L[ℝ] ℝ} {v : E} {Φ Ψ : Dom F i₀ E}
open scoped InnerProductSpace
variable {z : Jet} {f g : Frame}

theorem Acts.advance_deriv (ha : Acts F i₀ h Q B k K L)
    (hg : Good (Multi.chart F i₀) site R)
    (hq : DifferentiableAt ℝ (fun w => Q w v) (jet R 0)) (m : V →L[ℝ] ℝ) (i : Bool) :
    let Φ := centered F i₀ R m v
    let p := weights (Q (jet R 0))
    vary (K Φ - oneGen F i₀ p h Φ).val R (advance (F i) k R) =
      (m ((F false).n (jet R 0)) - m ((F true).n (jet R 0))) •
        ((-Complex.I * (h:ℂ)) • velocity Q (F i) (jet R 0) (coord k) v) := by
  intro Φ p
  let d := advance (F i) k R
  let Z := fun t : ℝ => jet (line R d t) 0
  let D := tilt (F i) (jet R 0) (coord k)
  have hx : (0:X) ∈ site := by simp [site]
  have hd : Regular site V d := advance_reg hg i k
  have hz : Z 0 = jet R 0 := by simp [Z]
  have hZ : HasDerivAt Z D 0 := by
    change HasDerivAt Z (tilt (F i) (jet R 0) (coord k)) 0
    rw [← advance_jet hg i k]
    exact Deformation.jet_line_deriv ((hg.regular.smoothAt hx).differentiableAt (by simp))
      ((hd.smoothAt hx).differentiableAt (by simp))
  have hn (j : Bool) : HasDerivAt (fun t => m ((F j).n (Z t)))
      (m (fderiv ℝ (F j).n (jet R 0) D)) 0 :=
    m.hasFDerivAt.comp_hasDerivAt 0
      ((((F j).smoothAt (hg.mem hx j)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 hZ hz.symm)
  have hQ : HasDerivAt (fun t => Q (Z t) v) (velocity Q (F i) (jet R 0) (coord k) v) 0 :=
    hq.hasFDerivAt.comp_hasDerivAt_of_eq 0 hZ hz.symm
  have hp := ((hn false).sub (hn true)).smul
    ((hQ.sub_const (Q (jet R 0) v)).const_smul (-Complex.I * (h:ℂ)))
  simp only [Pi.sub_apply,Pi.smul_apply,hz,sub_self,smul_zero,add_zero] at hp
  unfold vary
  apply HasDerivAt.deriv
  refine hp.congr_of_eventuallyEq ?_
  have hline := Plot.line hg.regular hd 0
  filter_upwards [hline.eventually_good (f:=Multi.chart F i₀) (by simpa using hg)] with t ht
  exact ha.difference (R:=R) ht (by simp [line_apply,d,advance_zero]) m v

theorem Acts.advance_branch (ha : Acts F i₀ h Q B k K L)
    (hg : Good (Multi.chart F i₀) site R)
    (hq : DifferentiableAt ℝ (fun w => Q w v) (jet R 0)) (m : V →L[ℝ] ℝ) (i : Bool) :
    let Φ := centered F i₀ R m v
    let Ψ := K Φ - oneGen F i₀ (weights (Q (jet R 0))) h Φ
    let α := m ((F false).n (jet R 0)) - m ((F true).n (jet R 0))
    (Multi.branch F i₀ E i h (regular_pulse site (k,false)) (regular_zero site) Ψ).val R -
       (2:ℂ) • (Auto.field F i₀ E i h Ψ).val R =
       -((h:ℂ)^2 • ((α:ℂ) • velocity Q (F i) (jet R 0) (coord k) v)) := by
  have he := ha.advance_deriv hg hq m i
  dsimp only at he ⊢
  rw [branch_advance hg,he,← Complex.coe_smul]
  have hu : (-Complex.I * (h:ℂ)) * (-Complex.I * (h:ℂ)) = -(h:ℂ)^2 := by
    rw [← pow_two,mul_pow,neg_sq,Complex.I_sq,neg_one_mul]
  rw [smul_comm,← mul_smul _ _ (velocity Q (F i) (jet R 0) (coord k) v),hu]
  module

#print axioms Acts.advance_deriv
#print axioms Acts.advance_branch
end ADM.Slice.Local.Slope
