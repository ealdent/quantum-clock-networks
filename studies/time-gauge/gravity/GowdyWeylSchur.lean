import GowdyWeyl
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The commutant of the one-mode Weyl operators

Matrix coefficients against modulations detect the integrable density.
Fubini then turns all translations of that identity into a rank-one
identity, forcing every commuting unitary to be scalar.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000


private theorem inner_phase (f g : H) (p : ℝ) :
    (∫ x, phase (p*x) * ⟪f x,g x⟫_ℂ) = ⟪f,W 0 p g⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [W_ae 0 p g] with x hx
  simp only [hx,action,zero_div,sub_zero,RCLike.inner_apply']
  ring

private theorem int_phase (f g : H) (p : ℝ) :
    Integrable (fun x => phase (p*x) * ⟪f x,g x⟫_ℂ) :=
  (L2.integrable_inner f g).bdd_mul
    (phase_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    ⟨1,fun _ => (phase_norm _).le⟩

private theorem separate {f g : H}
    (hc : ∀ q p, ⟪vacuum, W 0 p (W q 0 f)⟫_ℂ = ⟪g, W 0 p (W q 0 vacuum)⟫_ℂ)
    (q : ℝ) :
    ∀ᵐ x : ℝ ∂volume,
      ⟪vacuum x, f (x+q)⟫_ℂ = ⟪g x,vacuum (x+q)⟫_ℂ := by
  have hi := (L2.integrable_inner (𝕜 := ℂ) vacuum (W (-q) 0 f)).sub
    (L2.integrable_inner (𝕜 := ℂ) g (W (-q) 0 vacuum))
  have hz : ∀ᵐ x ∂volume,
      ⟪vacuum x,W (-q) 0 f x⟫_ℂ - ⟪g x,W (-q) 0 vacuum x⟫_ℂ = 0 := by
    refine fourier_zero hi ?_
    intro p
    simp only [mul_sub]
    rw [integral_sub (int_phase _ _ _) (int_phase _ _ _),inner_phase,inner_phase,hc,sub_self]
  filter_upwards [hz,W_ae (-q) 0 f,W_ae (-q) 0 vacuum] with x hx hy hw
  simpa only [hy,hw,action,zero_mul,phase_zero,one_mul,sub_neg_eq_add,
    sub_eq_zero] using hx

private theorem rank_one {f g : H}
    (hc : ∀ q p, ⟪vacuum, W 0 p (W q 0 f)⟫_ℂ = ⟪g, W 0 p (W q 0 vacuum)⟫_ℂ) :
    ∃ c : ℂ, f = c • vacuum := by
  let P (q x : ℝ) := ⟪vacuum x, f (x+q)⟫_ℂ = ⟪g x,vacuum (x+q)⟫_ℂ
  have hh : MeasurableSet {z : ℝ × ℝ | P z.1 z.2} := by
    have hf := (Lp.stronglyMeasurable f).measurable
    have hg := (Lp.stronglyMeasurable g).measurable
    have hv := (Lp.stronglyMeasurable vacuum).measurable
    unfold P
    apply measurableSet_eq_fun <;> fun_prop
  have he : ∀ᵐ x ∂volume, ∀ᵐ q ∂volume, P q x :=
    (Measure.ae_ae_comm (p := P) hh).mp (ae_of_all _ (separate hc))
  obtain ⟨x,hx,hn⟩ := (he.and vacuum_ne).exists
  let c := (starRingEnd ℂ) (g x) / (starRingEnd ℂ) (vacuum x)
  have hz : (starRingEnd ℂ) (vacuum x) ≠ 0 := by simpa using hn
  refine ⟨c,?_⟩
  apply Lp.ext
  filter_upwards [(measurePreserving_sub_right volume x).quasiMeasurePreserving.ae hx,
    Lp.coeFn_smul c vacuum] with y hy hs
  simp only [P,add_sub_cancel,RCLike.inner_apply'] at hy
  rw [hs,Pi.smul_apply,smul_eq_mul,show c = _ from rfl,div_mul_eq_mul_div,eq_div_iff hz]
  rwa [mul_comm]

theorem schur (A : Unitary) (hc : ∀ q p f, A (W q p f) = W q p (A f)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f, A f = c • f := by
  have he (q p : ℝ) :
      ⟪vacuum, W 0 p (W q 0 (A vacuum))⟫_ℂ =
      ⟪A.symm vacuum, W 0 p (W q 0 vacuum)⟫_ℂ := by
    rw [← hc,← hc,← A.inner_map_map (A.symm vacuum),A.apply_symm_apply]
  obtain ⟨c,hc'⟩ := rank_one he
  refine ⟨c,?_,?_⟩
  · have hn := A.norm_map vacuum
    simpa only [hc',norm_smul,vacuum_norm,mul_one] using hn
  · intro f
    refine vacuum_total.induction (fun x => A x = c • x)
      (isClosed_eq A.continuous (continuous_const.smul continuous_id)) ?_ ?_ ?_ ?_ f
    · simp
    · intro x y hx hy
      rw [map_add,hx,hy,smul_add]
    · intro d x hx
      rw [map_smul,hx,smul_comm]
    · rintro ⟨q,p⟩
      dsimp only [orbit]
      rw [hc,hc',map_smul]

theorem schur_bounded (A : H →L[ℂ] H) (hc : ∀ q p f, A (W q p f) = W q p (A f)) :
    ∃ c : ℂ, ∀ f, A f = c • f := by
  have he (q p : ℝ) :
      ⟪vacuum, W 0 p (W q 0 (A vacuum))⟫_ℂ =
      ⟪A.adjoint vacuum, W 0 p (W q 0 vacuum)⟫_ℂ := by
    rw [← hc,← hc,ContinuousLinearMap.adjoint_inner_left]
  obtain ⟨c,hc'⟩ := rank_one he
  refine ⟨c,fun f => ?_⟩
  refine vacuum_total.induction (fun x => A x = c • x)
    (isClosed_eq A.continuous (continuous_const.smul continuous_id)) ?_ ?_ ?_ ?_ f
  · simp
  · intro x y hx hy
    rw [map_add,hx,hy,smul_add]
  · intro d x hx
    rw [map_smul,hx,smul_comm]
  · rintro ⟨q,p⟩
    dsimp only [orbit]
    rw [hc,hc',map_smul]

#print axioms schur_bounded
#print axioms schur
end ADM.Gowdy.Weyl
