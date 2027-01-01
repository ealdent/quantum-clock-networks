import TorusCanonicalFactor

/-! # Strong continuity of the global free rotation. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}


open AntiWick (basis)
variable {T : Type} [TopologicalSpace T] {θ : T → Site → ℝ}

theorem energy_continuous (h : ∀ i, Continuous (fun t => θ t i)) (μ : AllOcc) :
    Continuous (fun t => energy (θ t) μ) := by
  induction μ using Multiset.induction_on with
  | empty => simp [energy]; exact continuous_const
  | cons j μ ih =>
    simp only [energy_cons]
    apply Continuous.add _ ih
    rcases j with j|⟨i,d⟩
    · exact continuous_const
    exact h i

theorem rotate_continuous (h : ∀ i, Continuous (fun t => θ t i)) (x : Space) :
    Continuous (fun t => rotate (θ t) x) := by
  let R := Set.range (basis AllMode)
  have hr : ∀ y ∈ Submodule.span ℂ R, Continuous (fun t => rotate (θ t) y) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨μ,rfl⟩ := hy
      simp only [rotate_basis]
      exact (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (energy_continuous h μ)))).smul continuous_const
    | zero => simp; exact continuous_const
    | add y z _ _ hy hz => simp only [map_add]; exact hy.add hz
    | smul c y _ hy => simp only [map_smul]; exact continuous_const.smul hy
  have hx : x ∈ closure (↑(Submodule.span ℂ R) : Set Space) := by
    change x ∈ (Submodule.span ℂ (Set.range (basis AllMode))).topologicalClosure
    rw [(basis AllMode).dense_span]
    trivial

  refine continuous_iff_continuousAt.mpr fun t => Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp ((hr y hy).tendsto t) (ε/3) (by positivity)]
    with z hz
  have hh := (dist_triangle (rotate (θ z) x) (rotate (θ z) y) (rotate (θ t) x)).trans
    (add_le_add le_rfl (dist_triangle _ (rotate (θ t) y) _))
  rw [(rotate _).isometry.dist_eq,(rotate _).isometry.dist_eq,dist_comm y x] at hh
  exact hh.trans_lt (by linarith only [hd,hz])

theorem light_continuous (s c : ℝ) (x : ↥neutral) :
    Continuous (fun t => light s c t x) := by
  have h : ∀ i, Continuous (fun t => wave s c t i) := by
    intro i
    unfold wave waveAngle
    fun_prop
  exact (rotate_continuous h x.val).subtype_mk
    (fun t => ((rotate_admissible _).charge _).mpr x.property)

theorem move {U : T → Physical}
    (h : ∀ x, Continuous (fun t => U t x)) {f : T → ↥neutral} (hf : Continuous f) :
    Continuous (fun t => U t (f t)) := by
  refine continuous_iff_continuousAt.mpr fun t => Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp (hf.tendsto t) _ (half_pos he),
    Metric.tendsto_nhds.mp ((h (f t)).tendsto t) _ (half_pos he)] with z hz hv
  refine (dist_triangle _ (U z (f t)) _).trans_lt ?_
  rw [(U z).isometry.dist_eq]
  exact (add_lt_add hz hv).trans_eq (add_halves _)

theorem reverse {U : T → Physical}
    (h : ∀ x, Continuous (fun t => U t x)) (x : ↥neutral) :
    Continuous (fun t => (U t).symm x) := by
  refine continuous_iff_continuousAt.mpr fun t => Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp ((h ((U t).symm x)).tendsto t) ε he]
    with z hz
  rw [← (U z).isometry.dist_eq,LinearIsometryEquiv.apply_symm_apply,dist_comm]
  rwa [LinearIsometryEquiv.apply_symm_apply] at hz

#print axioms energy_continuous
#print axioms rotate_continuous
#print axioms light_continuous
#print axioms move
#print axioms reverse

end ADM.Quantum.Osgood.Quadratic.Canonical
