import YamabeFormula
import YamabeEnergy
import YamabeClass

/-! A sharp comparison with *every* normalized competitor in the class.
No spectral estimate or variational existence postulate enters the proof. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open ShapeTime
open Half (Positive)
open Filter
open scoped Topology


variable {u : R} {y z : Q} {r : ℝ}

theorem moment_bound (hu : Positive u) (hq : (g y).q = (u^4) • (g z).q)
    (hy : avg (g y).v = 1) (hz : avg (g z).v = 1) : avg (u^2 * (g z).v) ≤ 1 := by
  have h : 0 ≤ avg ((g y).v + (2:ℝ) • (g z).v - (3:ℝ) • (u^2 * (g z).v)) := by
    apply mean_nonneg
    intro x
    simp only [scale_volume hu hq,map_add,map_sub,map_smul,map_mul,map_pow,smul_eq_mul]
    have e (a v : ℝ) : a^6*v + 2*v - 3*(a^2*v) = (a^2-1)^2 * (a^2+2) * v := by ring
    rw [e]
    exact mul_nonneg (by positivity) (g_positive z x).le
  rw [map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hy,hz] at h
  linarith

theorem UnitMetric.comparison (hz : UnitMetric z r) (hu : Positive u)
    (hq : (g y).q = (u^4) • (g z).q) (hy : avg (g y).v = 1) :
    r + 8 * energy z u ≤ avg (K y) := by
  have e := moment_bound hu hq hy hz.volume
  have h := K_conformal hu hq
  rw [hz.scalar,mul_smul_comm,show (8:R)*u*lap z u = (8:ℝ) • (u*lap z u) by
    rw [Algebra.smul_def,map_ofNat,mul_assoc]] at h
  rw [h,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,green]
  linarith [mul_le_mul_of_nonpos_left e hz.sign]

theorem UnitMetric.le_total (hz : UnitMetric z r) (h : Related z y) (hy : avg (g y).v = 1) :
    r ≤ avg (K y) := by
  obtain ⟨u,hu,hq⟩ := h
  linarith [hz.comparison hu hq hy,energy_nonneg z u]

theorem UnitMetric.rigidity (hz : UnitMetric z r) (h : Related z y)
    (hy : avg (g y).v = 1) (he : avg (K y) ≤ r) : (g y).q = (g z).q := by
  obtain ⟨u,hu,hq⟩ := h
  have hz0 : energy z u = 0 := by linarith [hz.comparison hu hq hy,energy_nonneg z u]
  have hc := energy_zero hz0
  have c : 0 < avg u := avg_pos u hu
  have eq : (avg u)^6 = 1 := by
    rw [scale_volume hu hq,hc,← map_pow,← Algebra.smul_def,map_smul,smul_eq_mul,
      hz.volume,mul_one] at hy
    exact hy
  have h1 : avg u = 1 :=
    (pow_left_inj₀ c.le (by norm_num : (0:ℝ) ≤ 1) (by decide : (6:ℕ) ≠ 0)).mp
      (by rw [eq,one_pow])
  rw [hq,hc,h1,map_one,one_pow,one_smul]

theorem UnitMetric.unique {s : ℝ} (hz : UnitMetric z r) (hy : UnitMetric y s)
    (h : Related z y) : (g y).q = (g z).q := by
  apply hz.rigidity h hy.volume
  rw [hy.total,← hz.total]
  exact hy.le_total h.symm hz.volume

#print axioms UnitMetric.comparison
#print axioms UnitMetric.rigidity
#print axioms UnitMetric.unique
end ADM.Quantum.Yamabe
