import TorusDefectAngle

/-! # The weak chart loses four derivatives while translations cost only one -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open LatticeAtlas (Sequence loss lighter lighter_apply)
open AntiWick.Infinite.Packet.Charge (ball wave mem_ball axis_le_wave wave_pos)
variable {R θ : ℝ} {S : Finset Site} {j : I} {x y : Sequence}

theorem angular_ratio (hR : 0 < R) (hS : ball R ⊆ S)
    (j : I) (θ : ℝ) (i : Site) (k : Fin 2) :
    |(i.1.val j:ℝ) * step S θ i| / loss (idx i k) ≤ |θ| / R^3 := by
  by_cases hi : i ∈ S
  · rw [step,if_pos hi,mul_zero,abs_zero,zero_div]
    positivity
  have hri : R < AntiWick.Infinite.Packet.Charge.wave i := lt_of_not_ge (fun h => hi (hS (mem_ball.mpr h)))
  have hk := wave_pos i
  rw [step,if_neg hi,abs_mul]
  change _ / AntiWick.Infinite.Packet.Charge.wave i^4 ≤ _
  calc
    _ ≤ (AntiWick.Infinite.Packet.Charge.wave i * |θ|) / AntiWick.Infinite.Packet.Charge.wave i^4 := by
      gcongr
      exact axis_le_wave i j
    _ = |θ| / AntiWick.Infinite.Packet.Charge.wave i^3 := by field_simp
    _ ≤ _ := by gcongr

theorem weak_motion (hR : 0 < R) (hS : ball R ⊆ S)
    (hx : ‖x‖ ≤ a) (hy : Spins S j θ x y) :
    ‖lighter y - lighter x‖ ≤ 2*a*(|θ|/R^3) := by
  have ha := (norm_nonneg _).trans hx
  apply (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ 2*a*(|θ|/R^3))).mpr
  intro n
  let i := LatticeAtlas.site n
  let k := n.2.2
  change ‖(lighter y - lighter x) (idx i k)‖ ≤ _
  have hb (m : Fin 2) : |x (idx i m)| ≤ a := by
    rw [← Real.norm_eq_abs]
    exact (x.norm_coe_le_norm _).trans hx
  have h1 := change_spin ((i.1.val j:ℝ) * step S θ i) (fun m => x (idx i m)) hb k
  rw [← hy i] at h1
  rw [BoundedContinuousFunction.sub_apply,lighter_apply,lighter_apply,← sub_div,Real.norm_eq_abs,
    abs_div,abs_of_pos (LatticeAtlas.loss_pos _)]
  refine (div_le_div_of_nonneg_right h1 (LatticeAtlas.loss_pos _).le).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (angular_ratio hR hS j θ i k) (by positivity)

#print axioms angular_ratio
#print axioms weak_motion

end ADM.Quantum.TorusAtlas.Clip.Defect
