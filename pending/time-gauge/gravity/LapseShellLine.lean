import LapseShellDirections

/-! # One directional weak derivative is enough for the two-lapse test -/
noncomputable section
namespace ADM.LapseShell
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
open TorusSpace Quantum Quantum.LocalHessian
open Quantum.LatticeTT (mean_product d_sine d_cosine phase_quarter)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
namespace Torus
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {u : Study R (State μ F)} {v : Ω → Volume} {m : Ω → Flux}

namespace Face
variable {d : ℕ} {f : Face d}

/-- A' represents v + ∂₀v. This retains a positive zeroth coefficient,
and the sine and cosine components pick up exactly 1+k² in power. -/
def Along (A A' : Volume) := ∀ p : R, A'.A p = A.A p - A.A (chart.d 0 p)

theorem along_coeff {A A' : Volume} (h : Along A A') (k : Index 1) :
    Probe.energy line 1 A k ≤ Probe.energy line 0 A' k := by
  let l := wave (line.embed k)
  have hx : (l 0 : ℝ) = (k 0 : ℝ) := by
    change ((↑(k 0) : ℤ):ℝ) = _
    rw [Int.cast_natCast]
  have ht : height k = (k 0:ℝ) + 1 := by simp [height,rank]
  have hb : height k ≤ 1 + (k 0:ℝ)^2 := by
    rw [ht]
    by_cases hz : k 0 = 0
    · simp [hz]
    have hu : (1:ℝ) ≤ k 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    nlinarith
  have hc : A'.A (cosine l 0) =
      A.A (cosine l 0) + (k 0:ℝ) * A.A (sine l 0) := by
    rw [h,d_cosine,map_smul,smul_eq_mul,hx,neg_mul,sub_neg_eq_add]
  have hs : A'.A (sine l 0) =
      A.A (sine l 0) - (k 0:ℝ) * A.A (cosine l 0) := by
    rw [h,d_sine,map_smul,smul_eq_mul,hx]
  change height k ^ 1 * (A.A (cosine l 0)^2 + A.A (sine l 0)^2) ≤
    height k ^ 0 * (A'.A (cosine l 0)^2 + A'.A (sine l 0)^2)
  rw [pow_one,pow_zero,one_mul,hc,hs]
  exact (mul_le_mul_of_nonneg_right hb (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq (by ring)

theorem along_mass (h : Probe line u v) {v' : Ω → Volume} (ha : ∀ z, Along (v z) (v' z))
    (hv : Integrable (fun z => (v' z).bound^2 * ρ u.ψ.val z) μ) :
    (line.pulses.table u).Mass 1 := by
  apply h.mass (B:=fun z => 2*(v' z).bound^2) (fun z s =>
    (Finset.sum_le_sum fun k _ => along_coeff (ha z) k).trans (Probe.unweighted _ _ s))
  simp only [mul_assoc]
  exact hv.const_mul _

open Wheeler

def firstJet (z : Q) : Volume where
  A := Smooth.density ((g z).v + chart.d 0 (g z).v)
  bound := Motion.L ((g z).v + chart.d 0 (g z).v)
  pos := by
    change 0 < avg (1 * _)
    rw [one_mul,map_add,stokes,add_zero]
    exact avg_pos _ (g_positive z)
  cs p := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (Motion.L_cs p ((g z).v + chart.d 0 (g z).v)) 2
    rw [sq_abs,mul_pow,Motion.L_sq p,mul_comm (avg _)] at h
    exact h

theorem along_ADM (z : Q) : Along (Smooth.vol z) (firstJet z) := by
  intro p
  change avg (p*((g z).v+chart.d 0 (g z).v)) =
    avg (p*(g z).v) - avg (chart.d 0 p * (g z).v)
  have he := stokes 0 (p*(g z).v)
  simp only [Derivation.leibniz,smul_eq_mul,map_add] at he
  rw [mul_add,map_add,mul_comm (chart.d 0 p)]
  linarith

theorem primary_ADM (f : Face d) (z : Q) : 0 < (Smooth.vol z).A f.primary := by
  change 0 < avg (f.primary * (g z).v)
  apply avg_pos_of_point _ _ (0 : Point)
  · rw [map_mul]
    exact mul_pos f.at_zero (g_positive z 0)
  · intro x
    rw [map_mul]
    exact mul_nonneg (f.nonneg x) (g_positive z x).le

end Face
end Torus
#print axioms Torus.Face.along_mass
#print axioms Torus.Face.along_ADM
#print axioms Torus.Face.primary_ADM
end ADM.LapseShell
