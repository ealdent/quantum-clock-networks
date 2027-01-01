import DeSitterTriadCircular

/-! # The physical position standard deviation and the complex one-quantum amplitude -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)


def sd (c k t : ℝ) := √((1 + u c k t ^ 2) / (k * size c t ^ 2))
def siteK (a : Site) := TensorForm.K (idx a 0)
theorem siteK_pos (a : Site) : 0 < siteK a := TensorForm.K_pos _

theorem siteK_at (e : Catalog) (a : Site) : k e (e.symm a) = siteK a := by
  rw [k,e.apply_symm_apply,siteK]

theorem sd_pos (c t : ℝ) {k : ℝ} (hk : 0 < k) : 0 < sd c k t := by
  have ha := size_pos c t
  unfold sd
  positivity

theorem sd_sq (c t : ℝ) {k : ℝ} (hk : 0 < k) :
    sd c k t ^ 2 = covarianceForm c k t 1 0 := by
  have ha := size_pos c t
  rw [sd,Real.sq_sqrt (by positivity),covarianceForm,u]
  field_simp
  ring

theorem sd_variance {c k : ℝ} (hc : c ≠ 0) (hk : 0 < k) (t : ℝ) :
    sd c k t ^ 2 = variance (tensorWave c k (datum c) t) := by
  rw [sd_sq _ _ hk,← moment_value hc hk,position_value hc hk]

namespace Triad

/-- Pullback of the unit position modulation through the preparation. -/
def Q (c k t : ℝ) := (frame 1 c k t).adj.top 0 (modulation c k t 1 0)
def P (c k t : ℝ) := (frame 1 c k t).adj.bot 0 (modulation c k t 1 0)

def delta (q p : ℝ) : ℂ := (Ladder.factor 1:ℂ) * Operator.label q p
def amp (c k t : ℝ) := -Complex.I * delta (Q c k t) (P c k t)

theorem delta_sq (q p : ℝ) : ‖delta q p‖^2 = (q^2+p^2)/2 := by
  have h : ‖Operator.label q p‖^2 = q^2 + p^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [Operator.label,pow_two]
  rw [delta,norm_mul,mul_pow,h,Complex.norm_real,Real.norm_eq_abs,sq_abs,Ladder.factor_sq]
  simp
  ring

theorem QP_sq (c t : ℝ) {k : ℝ} (hk : 0 < k) :
    Q c k t ^ 2 + P c k t ^ 2 = 2 * covarianceForm c k t 1 0 := by
  have h := form_norm hk c t 1 0
  have hz : displacement c k t 0 = 0 := by simp [displacement]
  rw [hz] at h
  exact h

theorem amp_norm (c t : ℝ) {k : ℝ} (hk : 0 < k) : ‖amp c k t‖ = sd c k t := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sd_pos c t hk).le).mp
  rw [amp,norm_mul,norm_neg,Complex.norm_I,one_mul,delta_sq,QP_sq _ _ hk,sd_sq _ _ hk]
  ring

theorem amp_ne (c t : ℝ) {k : ℝ} (hk : 0 < k) : amp c k t ≠ 0 :=
  norm_ne_zero_iff.mp ((sd_pos c t hk).ne' ∘ (amp_norm c t hk).symm.trans)

#print axioms sd_sq
#print axioms sd_variance
#print axioms delta_sq
#print axioms amp_norm
end Triad

end ADM.Quantum.HJ.Flow.DeSitter.Torus
