import TorusOrbitEnergyUniform

/-! # Canonical rays and dyadic scaling in the physical size -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {a s c : ℝ} {u : Atlas s c} {w : Window u a}
  {m n k : ℕ} {f g h : ChartState → R}


variable {t r : ℝ} {d : ChartState}

def ttRay (t : ℝ) (d : ChartState) : ChartState := (d.1, t • d.2.1,t • d.2.2)

theorem ttRay_center (d : ChartState) : ttRay 0 d = (d.1,0,0) := by simp [ttRay]
theorem ttRay_one (d : ChartState) : ttRay 1 d = d := by simp [ttRay]
theorem ttRay_mul (t r : ℝ) (d : ChartState) : ttRay t (ttRay r d) = ttRay (t*r) d := by
  simp only [ttRay,smul_smul]

theorem ttRay_mem (ht : t ∈ Icc (0:ℝ) 1) (hd : d ∈ domain s a) :
    ttRay t d ∈ domain s a := by
  have hn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E} (hv : ‖v‖ ≤ a) :
      ‖t • v‖ ≤ a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans hv
  obtain ⟨h,⟨h₁,h₂⟩,h₃,h₄⟩ := domain_iff.mp hd
  exact domain_iff.mpr ⟨h,⟨hn h₁,hn h₂⟩,hn h₃,hn h₄⟩

theorem mass_scale (t : ℝ) (x : Coord) :
    physicalMass (weakCoord (t • x)) = t^2 * physicalMass (weakCoord x) := by
  rw [mass_frame,mass_frame,map_smul,LatticeLift.rate_pair,LatticeLift.pair_rate,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem size_scale (ht : 0 ≤ t) (d : ChartState) :
    sizeTT (ttRay t d) = t * sizeTT d := by
  rw [sizeTT,comovingSq,ttRay,mass_scale,mass_scale,← mul_add,Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_sq ht]
  rfl

theorem radiusTT_ten (d : ChartState) : radiusTT d ^ 10 = sizeTT d ^ ((5:ℝ)/4) := by
  rw [radiusTT,← Real.rpow_mul_natCast (sizeTT_nonneg _)]
  norm_num

theorem radiusTT_ray (ht : t ∈ Icc (0:ℝ) 1) (d : ChartState) :
    radiusTT (ttRay t d) ≤ radiusTT d := by
  have h := sizeTT_nonneg d
  refine Real.rpow_le_rpow (sizeTT_nonneg _) ?_ (by norm_num)
  rw [size_scale ht.1]
  exact mul_le_of_le_one_left h ht.2

theorem JetBound.ray (hf : JetBound s a n f) (ht : t ∈ Icc (0:ℝ) 1) :
    JetBound s a n (fun d => f (ttRay t d)) := by
  intro js
  obtain ⟨C,hC,h⟩ := hf js
  refine ⟨C,hC,fun d hd x => (h _ (ttRay_mem ht hd) x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (radiusTT_nonneg _) (radiusTT_ray ht _) _) hC)⟩

#print axioms size_scale
#print axioms radiusTT_ten
#print axioms JetBound.ray
end ADM.Quantum.Osgood
