import TorusQuadraticSchrodingerBound

/-! # The cutoff Hamiltonians converge strongly on the number domain -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (Fock basis basis_left basis_right)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap raised)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c t a k ε : ℝ} {x y : Space} {n m N : ℕ} {A : Finset Site} {i : Site}
open AntiWick.Infinite.Occupation (fock_mass)
open Essential (hamiltonian Weak stop stop_tendsto stop_cap)
namespace Schrodinger

theorem core_cauchy (s c : ℝ) (A : Finset Site) (a : ℝ) (hx : regular x)
    (he : 0 < ε) :
    ∃ n : ℕ, ∀ M ≥ n, ∀ N ≥ n, ∀ t : ℝ, |t| ≤ a →
      dist (core s c A M t x) (core s c A N t x) < ε := by
  obtain ⟨C,hC,h⟩ := core_W s c A a
  obtain ⟨n,hn⟩ := ((Metric.tendsto_nhds.mp (stop_tendsto (weighted x hx)))
    (ε/2/C) (by positivity)).exists
  rw [dist_comm,dist_eq_norm] at hn
  have hl (N : ℕ) (t : ℝ) (ht : |t| ≤ a) :
      dist (core s c A N t x) (core s c A N t (stop n x)) < ε/2 := by
    rw [dist_eq_norm,← map_sub]
    exact (h N t ht _).trans_lt ((mul_le_mul_of_nonneg_left (tail_bound hx n N) hC.le).trans_lt
      ((lt_div_iff₀' hC).mp hn))
  refine ⟨2*n+2,fun M hM N hN t ht => ?_⟩
  have hm := hl M t ht
  have hn' := hl N t ht
  rw [core_stable s c A t (stop_cap n x) hM] at hm
  rw [core_stable s c A t (stop_cap n x) hN,dist_comm] at hn'
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hm hn').trans_eq (add_halves ε))

theorem graph_limit (s c : ℝ) (A : Finset Site) (t : ℝ) (hx : regular x) :
    ∃ y : Space, Weak s c A t x y ∧ Tendsto (fun N => core s c A N t x) atTop (𝓝 y) := by
  have h : CauchySeq (fun N => core s c A N t x) := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨n,hn⟩ := core_cauchy s c A |t| hx he
    exact ⟨n,fun M hm N hn' => hn M hm N hn' t le_rfl⟩
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete h
  refine ⟨y,?_,hy⟩
  intro n v hv
  refine tendsto_nhds_unique ?_ ((tendsto_const_nhds (x:=v)).inner hy)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (n+2)] with N hN
  rw [← Essential.core_swap,core_stable s c A t hv hN]

end Schrodinger

/-- Every regular vector belongs to the domain of the self-adjoint closure
at every time. No assertion that these domains coincide is needed. -/
theorem regular_mem (s c : ℝ) (A : Finset Site) (t : ℝ) (hx : regular x) :
    x ∈ (hamiltonian s c A t).D := by
  obtain ⟨y,hy,_⟩ := Schrodinger.graph_limit s c A t hx
  exact ⟨y,hy⟩

namespace Schrodinger

/-- Actual closed Hamiltonian on a regular input. -/
def H (s c : ℝ) (A : Finset Site) (x : Space) (hx : regular x) (t : ℝ) : Space :=
  (hamiltonian s c A t).H ⟨x,regular_mem s c A t hx⟩

theorem core_tendsto (s c : ℝ) (A : Finset Site) (hx : regular x) (t : ℝ) :
    Tendsto (fun N => core s c A N t x) atTop (𝓝 (H s c A x hx t)) := by
  obtain ⟨y,hy,hl⟩ := graph_limit s c A t hx
  have hu : y = H s c A x hx t :=
    hy.unique (Essential.operator_weak ⟨x,regular_mem s c A t hx⟩)
  rwa [hu] at hl

theorem core_uniform (s c : ℝ) (A : Finset Site) (hx : regular x) (a : ℝ) :
    TendstoUniformlyOn (fun N t => core s c A N t x) (H s c A x hx) atTop (Icc (-a) a) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  obtain ⟨n,hn⟩ := core_cauchy s c A a hx (half_pos he)
  filter_upwards [eventually_ge_atTop n] with N hN t ht
  refine lt_of_le_of_lt (le_of_tendsto
    ((core_tendsto s c A hx t).dist (tendsto_const_nhds (x:=core s c A N t x))) ?_)
    (half_lt_self he)
  filter_upwards [eventually_ge_atTop n] with M hM
  exact (hn M hM N hN t (abs_le.mpr ht)).le

theorem H_continuous (s c : ℝ) (A : Finset Site) (hx : regular x) :
    Continuous (H s c A x hx) := by
  have hu : TendstoLocallyUniformly (fun N t => core s c A N t x) (H s c A x hx) atTop := by
    refine Metric.tendstoLocallyUniformly_iff.mpr fun ε he r => ?_
    refine ⟨Icc (-(|r|+1)) (|r|+1),?_,
      Metric.tendstoUniformlyOn_iff.mp (core_uniform s c A hx (|r|+1)) _ he⟩
    exact Icc_mem_nhds (abs_lt.mp (lt_add_one |r|)).1 (abs_lt.mp (lt_add_one |r|)).2
  exact hu.continuous (Eventually.of_forall fun N =>
    (core_continuous s c A N).clm_apply continuous_const)

#print axioms regular_mem
#print axioms core_tendsto
#print axioms core_uniform
#print axioms H_continuous

end Schrodinger

end ADM.Quantum.Osgood.Quadratic
