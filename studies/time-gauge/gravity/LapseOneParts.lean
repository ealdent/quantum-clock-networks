import LapseOneRay
import LapseOneReadout
import LapsePhaseWindow

/-! # All inverse powers follow from the smooth spatial field -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500

open TorusSpace Quantum
open LocalHessian (Lattice sine cosine sine_eval cosine_eval)
open LatticeTT (d_sine d_cosine)
open JetWard.Regulated (Jets jet jet_step jet_smul jets_mul)
variable {p : Lattice} {m : ℕ}
open Motion (L L_cs L_nonneg)

theorem mean_bound {u v : R} (h : ∀ x, |eval x v| ≤ 1) : |avg (u*v)| ≤ L u := by
  apply (L_cs u v).trans
  apply mul_le_of_le_one_right (L_nonneg _)
  exact le_of_sq_le_sq (by rw [Motion.L_sq]; exact test_volume_sq zero_le_one h) zero_le_one

theorem parts_ray (i : I) (p : Lattice) (u : R) (n : ℕ) :
    (n:ℝ)*(p i:ℝ) * avg (u * cosRay p n) = -avg (chart.d i u * sinRay p n) ∧
    (n:ℝ)*(p i:ℝ) * avg (u * sinRay p n) = avg (chart.d i u * cosRay p n) := by
  have hs := Phase.parts i u (sinRay p n)
  have hc := Phase.parts i u (cosRay p n)
  rw [diff_s,mul_smul_comm,map_smul,smul_eq_mul] at hs
  rw [diff_c,mul_smul_comm,map_smul,smul_eq_mul,neg_mul,neg_inj] at hc
  exact ⟨hs,hc⟩

theorem powers (hp : p ≠ 0) (u : R) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      |(n:ℝ)^j * avg (u * cosRay p n)| ≤ B ∧ |(n:ℝ)^j * avg (u * sinRay p n)| ≤ B := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  have hpos := abs_pos.mpr (Int.cast_ne_zero (α:=ℝ) |>.mpr (show p i ≠ 0 from hi))
  induction j generalizing u with
  | zero =>
    exact ⟨L u,L_nonneg _,fun n => by
      simp only [pow_zero,one_mul]
      exact ⟨mean_bound (cosRay_le p n),mean_bound (sinRay_le p n)⟩⟩
  | succ j ih =>
    obtain ⟨B,hb,hB⟩ := ih (chart.d i u)
    refine ⟨B/|(p i:ℝ)|,div_nonneg hb hpos.le,fun n => ?_⟩
    have he (x : ℝ) : |(n:ℝ)^(j+1) * x| * |(p i:ℝ)| =
        |(n:ℝ)^j * ((n:ℝ)*(p i:ℝ)*x)| := by
      rw [← abs_mul]
      congr 1
      ring
    rw [le_div_iff₀ hpos,le_div_iff₀ hpos,he,he,(parts_ray i p u n).1,
      (parts_ray i p u n).2,mul_neg,abs_neg]
    exact (hB n).symm
#print axioms mean_bound
#print axioms parts_ray
#print axioms powers

end ADM.LapseShell.One
