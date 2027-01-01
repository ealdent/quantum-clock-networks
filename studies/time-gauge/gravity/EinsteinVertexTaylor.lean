import EinsteinVertexConnection

/-! The coefficient of order three in the spatial Einstein action,
as an ordinary two-sided limit along actual smooth metrics. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

theorem contract_jet {D : ℝ → Tensor R} {G : ℝ → Connection R}
    {d : Tensor R} {u : Connection R}
    (hd : ∀ i j, JetVariation (fun t => D t i j) (d i j))
    (hg : ∀ k i j, JetVariation (fun t => G t k i j) (u k i j)) :
    JetVariation (fun t => contract (D t) (G t) (G t))
      (contract d (G 0) (G 0) + contract (D 0) u (G 0) + contract (D 0) (G 0) u) := by
  simp only [contract_eq,← sum_add_distrib]
  apply jet_sum
  intro k
  apply jet_sum
  intro i
  apply jet_sum
  intro j
  apply jet_sum
  intro l
  convert (hd i j).mul (((hg k i l).mul (hg l k j)).sub ((hg l k l).mul (hg k i j))) using 1
  ring

def quadratic (h : Tensor R) : ℝ :=
  avg (contract delta (first (half R) (gradient h)) (first (half R) (gradient h)))

def reduced (η : ℝ → Tensor R) (t : ℝ) : ℝ :=
  avg (contract (g (curve η t)).dens (slope η t) (slope η t))

theorem flat_density : (g (flat 0)).dens = delta := by
  rw [Metric.dens,HJ.origin_inverse,HJ.origin_volume,one_smul]

theorem reduced_zero (η : ℝ → Tensor R) : reduced η 0 = quadratic (η 0) := by
  rw [reduced,slope_zero,curve_zero,flat_density,quadratic]

theorem action_factor {η : ℝ → Tensor R} {t : ℝ} (ha : Admissible (metricPath η t)) :
    action (curve η t) = t^2 * reduced η t := by
  rw [gamma_gamma,connection_factor ha,contract_mul₂,contract_mul₃,
    ← Algebra.smul_def,← Algebra.smul_def,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    pow_two,mul_assoc,reduced]

namespace ExpJet
variable {h : Tensor R} {η : ℝ → Tensor R} (j : ExpJet h η)
include j

theorem derivative : HasDerivAt (reduced η) (cubic h) 0 := by
  have e := contract_jet (D := fun t => (g (curve η t)).dens)
    (G := slope η) (d := -h) (u := cross (half R) h (gradient h)) j.density j.slope_jet
  simp only [curve_zero,flat_density,slope_zero,j.start] at e
  exact e.base.average

/-- No extra factorial. This is the coefficient of t³ in the averaged
curvature, before any action prefactor or scale factor. -/
theorem cubic_limit :
    Tendsto (fun t : ℝ => (action (curve η t) - t^2 * quadratic h) / t^3)
      (𝓝[≠] 0) (𝓝 (cubic h)) := by
  refine (hasDerivAt_iff_tendsto_slope.mp j.derivative).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds j.admissible_near,self_mem_nhdsWithin] with t ha ht
  change t ≠ 0 at ht
  rw [slope_def_field,sub_zero,reduced_zero,j.start,action_factor ha]
  field_simp

end ExpJet

theorem polynomial_limit {h : Tensor R} (hs : Sym h) (ht : pair delta h = 0) :
    Tendsto (fun t : ℝ => (action (curve (polynomial h) t) - t^2 * quadratic h) / t^3)
      (𝓝[≠] 0) (𝓝 (cubic h)) :=
  (polynomial_jet hs ht).cubic_limit

#print axioms contract_jet
#print axioms action_factor
#print axioms ExpJet.derivative
#print axioms ExpJet.cubic_limit
#print axioms polynomial_limit
end ADM.Quantum.EinsteinVertex
