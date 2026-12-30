import LatticeCompatibilityFreeze
import LatticeCompatibilityEmbed
import LatticeChartAnalytic
import LatticeChartPullback

/-! # Regulator compatibility of the analytic ADM Hamiltonian

The charts need share neither their centers nor the choice of a box,
bounds, or Fourier records. The comparison holds on their full common
domain, including data with nonzero spatial charges.
-/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open scoped Topology
open LatticeLift
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeCharge (Site)

variable {S T : Finset Site} {s t c : ℝ} (u : Chart S s c) (v : Chart T t c)
  {d : Input S} {e : Input T}

theorem Chart.core_eq_of_field (hu : Inside s u.t d) (hv : Inside t v.t e)
    (hx : field d.2.1 = field e.2.1) : u.core d = v.core e := by
  apply Subtype.ext
  rw [← data_eq (u.core d),← data_eq (v.core e),u.phi,v.phi,u.metric hu,v.metric hv,hx]

/-- Even unrelated regulators give the same correction for the same
scale and physical input fields. -/
theorem Chart.Z_eq_of_fields (hu : Inside s u.t d) (hv : Inside t v.t e)
    (hr : d.1 = e.1) (hx : field d.2.1 = field e.2.1) (hp : field d.2.2 = field e.2.2) :
    u.Z d = v.Z e := by
  refine u.bounds.compare v.bounds u.regular v.regular u.solves v.solves
    (s := bind s u.t d) (t := bind t v.t e) (u.core_eq_of_field v hu hv hx) ?_ ?_
  · rw [boxD,boxD,hu.amount,hv.amount,hr]
  · rw [boxP,boxP,hu.prepare,hv.prepare,hr,hp]

theorem Chart.H_eq_of_fields (hu : Inside s u.t d) (hv : Inside t v.t e)
    (hr : d.1 = e.1) (hx : field d.2.1 = field e.2.1) (hp : field d.2.2 = field e.2.2) :
    u.H d = v.H e := by
  rw [u.coefficient hu,v.coefficient hv,Chart.scaleMomentum,Chart.scaleMomentum,
    u.physical_metric hu,v.physical_metric hv,Chart.P,Chart.P,
    u.Z_eq_of_fields v hu hv hr hx hp,hr,hx,hp]

variable (h : S ⊆ T)

/-- Pointwise equality of the entire non-TT momentum correction. -/
theorem Chart.Z_embed (hu : Inside s u.t d) (hv : Inside t v.t (embed h d)) :
    u.Z d = v.Z (embed h d) :=
  u.Z_eq_of_fields v hu hv rfl (field_embedCoord h _).symm (field_embedCoord h _).symm

theorem Chart.P_embed (hu : Inside s u.t d) (hv : Inside t v.t (embed h d)) :
    u.P d = v.P (embed h d) := by
  rw [Chart.P,Chart.P,u.Z_embed v h hu hv,embed_apply,field_embedCoord]

theorem Chart.q_embed (hu : Inside s u.t d) (hv : Inside t v.t (embed h d)) :
    u.q d = v.q (embed h d) := by
  rw [u.physical_metric hu,v.physical_metric hv,embed_apply,field_embedCoord]

theorem Chart.z_embed (hu : Inside s u.t d) (hv : Inside t v.t (embed h d)) :
    u.z d = v.z (embed h d) := by
  rw [Chart.z,Chart.z,u.core_eq_of_field v hu hv (field_embedCoord h _).symm]
  rfl

/-- Equality includes the restored volume covector in the ADM state. -/
theorem Chart.W_embed (hu : Inside s u.t d) (hv : Inside t v.t (embed h d)) :
    u.W d = v.W (embed h d) := by
  have eq {p q : Q} {X Y : Tensor R} (hp : p = q) (hx : X = Y) (hs : Sym X) (ht : Sym Y) :
      initial p c X hs = initial q c Y ht := by
    subst q Y
    rfl
  exact eq (u.z_embed v h hu hv) (u.P_embed v h hu hv) (u.sym _) (v.sym _)

/-- The full ADM one-form restricts along the same linear embedding. -/
theorem Chart.liouville_embed (hu : Inside s u.t d) (hv : Inside t v.t (embed h d))
    (p : Input S) : u.liouville d p = v.liouville (embed h d) (embed h p) := by
  rw [Chart.liouville,Chart.liouville,Chart.tangent,Chart.tangent,u.W_embed v h hu hv,
    u.q_embed v h hu hv,embed_apply h p,field_embedCoord]
  rfl

/-- Pointwise regulator compatibility, allowing different base scales. -/
theorem Chart.H_embed (hu : Inside s u.t d) (hv : Inside t v.t (embed h d)) :
    u.H d = v.H (embed h d) :=
  u.H_eq_of_fields v hu hv rfl (field_embedCoord h _).symm (field_embedCoord h _).symm

theorem Chart.Z_germ_at (hu : Inside s u.t d) (hv : Inside t v.t (embed h d)) :
    u.Z =ᶠ[𝓝 d] v.Z ∘ embed h := by
  filter_upwards [hu.nhds,((embed h).continuous.tendsto d).eventually hv.nhds] with y hy hy'
  exact u.Z_embed v h hy hy'

theorem Chart.H_germ_at (hu : Inside s u.t d) (hv : Inside t v.t (embed h d)) :
    u.H =ᶠ[𝓝 d] v.H ∘ embed h := by
  filter_upwards [hu.nhds,((embed h).continuous.tendsto d).eventually hv.nhds] with y hy hy'
  exact u.H_embed v h hy hy'

theorem Chart.Z_germ (w : Chart T s c) (k : S ⊆ T) :
    u.Z =ᶠ[𝓝 (s,0,0)] w.Z ∘ embed k :=
  u.Z_germ_at w k u.near.self_of_nhds (by rw [embed_base]; exact w.near.self_of_nhds)

/-- Restriction of any larger chart gives precisely this Hamiltonian germ. -/
theorem Chart.H_germ (w : Chart T s c) (k : S ⊆ T) :
    u.H =ᶠ[𝓝 (s,0,0)] w.H ∘ embed k :=
  u.H_germ_at w k u.near.self_of_nhds (by rw [embed_base]; exact w.near.self_of_nhds)

theorem Chart.Z_independent (w : Chart S s c) : u.Z =ᶠ[𝓝 (s,0,0)] w.Z := by
  simpa only [Function.comp_def,embed_refl] using u.Z_germ w (Finset.Subset.refl S)

theorem Chart.H_independent (w : Chart S s c) : u.H =ᶠ[𝓝 (s,0,0)] w.H := by
  simpa only [Function.comp_def,embed_refl] using u.H_germ w (Finset.Subset.refl S)

/-- The Hamiltonian differential restricts on every direction, including scale. -/
theorem Chart.fderiv_embed (hu : Inside s u.t d) (hv : Inside t v.t (embed h d)) :
    fderiv ℝ u.H d = (fderiv ℝ v.H (embed h d)).comp (embed h) := by
  rw [(u.H_germ_at v h hu hv).fderiv_eq]
  exact ((v.analytic_at hv).differentiableAt.hasFDerivAt.comp d
    (embed h).hasFDerivAt).fderiv

/-- All mixed derivatives agree after extending each argument by zero. -/
theorem Chart.iteratedFDeriv_embed (hu : Inside s u.t d) (hv : Inside t v.t (embed h d))
    (n : ℕ) : iteratedFDeriv ℝ n u.H d =
      (iteratedFDeriv ℝ n v.H (embed h d)).compContinuousLinearMap (fun _ => embed h) := by
  have hc : ContDiffAt ℝ n v.H (embed h d) := (v.analytic_at hv).contDiffAt
  obtain ⟨U,ho,hm,hd⟩ := hc.contDiffOn' le_rfl (by simp)
  have hp := ho.preimage (embed h).continuous
  have hU : ContDiffOn ℝ n v.H U := by simpa using hd
  have e := (embed h).iteratedFDerivWithin_comp_right hU ho.uniqueDiffOn
    hp.uniqueDiffOn hm (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hp (show d ∈ embed h ⁻¹' U from hm),
    iteratedFDerivWithin_of_isOpen n ho hm] at e
  exact ((u.H_germ_at v h hu hv).iteratedFDeriv ℝ n).self_of_nhds.trans e

/-- For a nonzero branch one can choose all regulators at once. Each choice
agrees as a germ with every compatible witness in every larger regulator. -/
theorem compatible_family (s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∃ charts : (S : Finset Site) → Chart S s c,
      (∀ S, AnalyticAt ℝ (charts S).H (s,0,0)) ∧
      ∀ (S T : Finset Site) (k : S ⊆ T) (w : Chart T s c),
        (charts S).H =ᶠ[𝓝 (s,0,0)] w.H ∘ embed k ∧
        (charts S).Z =ᶠ[𝓝 (s,0,0)] w.Z ∘ embed k := by
  let charts := fun S => Classical.choice (chart_exists S s hc)
  exact ⟨charts,fun S => (charts S).analytic.self_of_nhds,
    fun S _ k w => ⟨(charts S).H_germ w k,(charts S).Z_germ w k⟩⟩

#print axioms Chart.Z_eq_of_fields
#print axioms Chart.W_embed
#print axioms Chart.liouville_embed
#print axioms Chart.H_embed
#print axioms Chart.Z_germ
#print axioms Chart.H_germ
#print axioms Chart.H_independent
#print axioms Chart.fderiv_embed
#print axioms Chart.iteratedFDeriv_embed
#print axioms compatible_family
end ADM.Quantum.LatticeChart
