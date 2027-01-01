import LapseMatchNextProduct
import LatticeLiftInverse

/-! # A disjoint witness for laws supported on individual plane waves -/
noncomputable section
namespace ADM.LapseShell.Dual.Split
open Filter Set Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500


namespace Single
open Quantum.LocalHessian (Lattice sine phase_axis sine_eval)

def jump (i : Fin 3) : Point := Real.pi • axis i
def lamp : R := cut (cs 0) 1 * cut (cs 1) 1
def contrast : R := lamp - translate (jump 0) lamp
def remote : R := translate (jump 1) contrast

theorem lamp_on : eval 0 lamp = 1 := by
  simp only [lamp,map_mul,cut_eval,cs_eval,Pi.zero_apply,Real.cos_zero,mul_one,
    show (2:ℝ) - 1 = 1 by norm_num,Real.smoothTransition.one_of_one_le le_rfl]

theorem lamp_patch (x : Point) (hx : eval x lamp ≠ 0) :
    1/2 < Real.cos (x 0) ∧ 1/2 < Real.cos (x 1) := by
  have he (i : Fin 3) (h : eval x (cut (cs i) 1) ≠ 0) : 1/2 < Real.cos (x i) := by
    rw [cut_eval,cs_eval] at h
    by_contra! hb
    exact h (Real.smoothTransition.zero_of_nonpos (by linarith))
  rw [lamp,map_mul] at hx
  exact ⟨he _ (left_ne_zero_of_mul hx),he _ (right_ne_zero_of_mul hx)⟩

theorem remote_patch (x : Point) (hx : eval x remote ≠ 0) : Real.cos (x 1) < -(1/2) := by
  rw [remote,eval_translate,contrast,map_sub] at hx
  by_cases ha : eval (x+jump 1) lamp = 0
  · rw [ha,zero_sub,neg_ne_zero,eval_translate] at hx
    have h := (lamp_patch _ hx).2
    simp [jump,axis,Real.cos_add_pi] at h
    linarith
  have h := (lamp_patch _ ha).2
  simp [jump,axis,Real.cos_add_pi] at h
  linarith

theorem apart : lamp * remote = 0 := by
  apply eval_ext
  intro x
  rw [map_mul,map_zero]
  by_contra hx
  linarith only [(lamp_patch x (left_ne_zero_of_mul hx)).2,remote_patch x (right_ne_zero_of_mul hx)]

theorem signal_positive : lamp * 1 * contrast = lamp*lamp := by
  rw [mul_one,contrast,mul_sub]
  have h : lamp * translate (jump 0) lamp = 0 := by
    apply eval_ext
    intro x
    rw [map_mul,map_zero,eval_translate]
    by_contra hx
    have he := (lamp_patch _ (right_ne_zero_of_mul hx)).1
    simp [jump,axis,Real.cos_add_pi] at he
    linarith only [he,(lamp_patch x (left_ne_zero_of_mul hx)).1]
  rw [h,sub_zero]

theorem zero_mean : avg contrast = 0 ∧ avg remote = 0 := by
  simp only [remote,contrast,avg_translate,map_sub,sub_self,and_self]

theorem translate_wave (k : Lattice) (θ : ℝ) :
    translate (jump 1) (sine k θ) = ((-1:ℝ) ^ k 1) • sine k θ := by
  apply eval_ext
  intro x
  rw [eval_translate,sine_eval,jump,phase_axis,add_right_comm,Real.sin_add_int_mul_pi,
    map_smul,smul_eq_mul,sine_eval]

theorem same_size (k : Lattice) (θ : ℝ) :
    |avg (contrast * sine k θ)| = |avg (remote * sine k θ)| := by
  rw [← avg_translate (jump 1) (contrast * sine k θ),translate_mul,translate_wave,
    mul_smul_comm,map_smul,smul_eq_mul,abs_mul,← Real.norm_eq_abs,norm_zpow,norm_neg,norm_one,one_zpow,one_mul]
  rfl

def Wave (A : R →ₗ[ℝ] ℝ) (a : ℝ) : Prop :=
  ∃ (k : Lattice) (θ ε : ℝ), ∀ p, A p = a*avg p + ε*avg (p*sine k θ)

theorem readings {A : R →ₗ[ℝ] ℝ} {a : ℝ} (h : Wave A a) :
    A remote * (A 1 - a) = 0 ∧ |A contrast| ≤ 1 * |A remote| := by
  obtain ⟨k,θ,ε,hk⟩ := h
  rw [hk,hk,hk,zero_mean.1,zero_mean.2,avg_one,one_mul,mul_one,mul_zero,zero_add,zero_add,
    abs_mul,abs_mul,same_size,one_mul]
  refine ⟨?_,le_rfl⟩
  by_cases he : k = 0
  · subst k
    have hz : sine 0 θ = Real.sin θ • (1:R) := by
      apply eval_ext
      intro x
      simp [sine_eval,LocalHessian.phase]
    rw [hz,mul_smul_comm,mul_one,map_smul,zero_mean.2,smul_zero,mul_zero,zero_mul]
  rw [LatticeLift.mean_sine he,mul_zero,add_zero,sub_self,mul_zero]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {d : Cap.Ensemble Ω} {κ a : ℝ}

theorem charge (d : Cap.Ensemble Ω) {x : Torus.State μ F} (hx : x ≠ 0) :
    Cap.exposure d.volume x (lamp*1*contrast) ≠ 0 := by
  rw [signal_positive]
  have hp (z : Ω) : 0 < Cap.smear (Cap.charge d.volume z) (lamp*lamp) := by
    rw [d.exact]
    apply avg_pos_of_point _ _ 0
    · rw [map_mul,map_mul,lamp_on,one_mul,one_mul]
      exact Cap.γ_positive _ _
    · intro y
      rw [map_mul,map_mul]
      exact mul_nonneg (mul_self_nonneg _) (Cap.γ_positive _ _).le
  have hn : ∀ᵐ z ∂μ, 0 ≤ Cap.smear (Cap.charge d.volume z) (lamp*lamp) * ρ x z :=
    Eventually.of_forall fun z => mul_nonneg (hp z).le (sq_nonneg _)
  intro he
  change (∫ z, Cap.smear (Cap.charge d.volume z) (lamp*lamp) * ρ x z ∂μ) = 0 at he
  rw [integral_eq_zero_iff_of_nonneg_ae hn (Cap.density_int _ _ _)] at he
  apply hx
  apply Lp.ext
  filter_upwards [he,Lp.coeFn_zero F 2 μ] with z hz h0
  rw [h0,Pi.zero_apply]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (hp z).ne'))

/-- Every realization with these scalar readings and the one contact
fails a single disjoint commutation test on an existing domain vector. -/
theorem obstruction (h : One.Readout u d.A) (hw : ∀ᵐ z ∂μ, Wave (d.A z) a)
    (hx : u.ψ.val ≠ 0) (hs : Rows u lamp) (hk : Contact u d.volume lamp κ) (hn : κ ≠ 0) :
    lamp * remote = 0 ∧ u.F remote (centered u 1 a).val = 0 ∧
      u.F remote (u.H lamp (centered u 1 a)) ≠ 0 := by
  have hz := hw.mono fun _ he => (readings he).1
  have hr := hw.mono fun _ he => (readings he).2
  have ha := annihilated h hz
  refine ⟨apart,ha,?_⟩
  obtain ⟨y,hy,he⟩ := disjoint_failure h hs hk hz zero_le_one hr hn (charge d hx)
  have hy' : y = 0 := Subtype.ext (hy.trans ha)
  rw [hy',map_zero] at he
  exact he.symm

#print axioms charge
#print axioms obstruction

#print axioms lamp_on
#print axioms lamp_patch
#print axioms remote_patch
#print axioms apart
#print axioms signal_positive
#print axioms zero_mean
#print axioms translate_wave
#print axioms same_size
#print axioms readings
end Single

end ADM.LapseShell.Dual.Split
