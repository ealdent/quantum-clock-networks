import TorusModuliAnalytic
import TorusModuliPullback
import TorusModuliRead
import LatticeCompatibilityFreeze

/-! # Restriction of the torus moduli chart to the original wave chart

The charts can use different centers, Fourier records and radii. The comparison
requires just the common branch parameter and membership in both open boxes.
-/
noncomputable section
namespace ADM.Quantum.TorusModuli
open TorusSpace Wheeler Filter LatticeLift
open LatticeCharge (Site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000

variable {S : Finset Site} {s t c : ℝ}

/-- Linear inclusion of the original finite wave chart at zero homogeneous
position and momentum. -/
def embed : LatticeChart.Input S →L[ℝ] Input S :=
  (LatticeChart.lengthAngle S).prod
    (((0 : LatticeChart.Input S →L[ℝ] Hom).prod (LatticeChart.xAngle S)).prod
      ((0 : LatticeChart.Input S →L[ℝ] Hom).prod (LatticeChart.pAngle S)))

theorem embed_apply (d : LatticeChart.Input S) :
    embed d = (d.1,(0,d.2.1),(0,d.2.2)) := rfl

@[simp] theorem waves_embed (d : LatticeChart.Input S) : waves S (embed d) = d := rfl

@[simp] theorem inside_embed_iff {d : LatticeChart.Input S} :
    Inside s t (embed d) ↔ LatticeChart.Inside s t d := by
  refine ⟨fun h => h.old,fun h => ⟨h,?_,?_⟩⟩ <;>
    intro i <;> change |(0:ℝ)| < t <;> rw [abs_zero] <;> exact h.radius

variable (u : Chart S s c) (v : LatticeChart.Chart S t c) {d : LatticeChart.Input S}

theorem Chart.core_embed (hu : Inside s u.t (embed d)) (hv : LatticeChart.Inside t v.t d) :
    u.core (embed d) = v.core d := by
  apply Subtype.ext
  rw [← data_eq (u.core _),← data_eq (v.core _),u.phi,v.phi,u.metric hu,v.metric hv,
    embed_apply,field_wave]

/-- Freeze both records at the desired points and use uniqueness of the
nonlinear system in the larger of the two allowed balls. -/
theorem Chart.Z_embed (hu : Inside s u.t (embed d)) (hv : LatticeChart.Inside t v.t d) :
    u.Z (embed d) = v.Z d := by
  refine u.bounds.compare v.bounds u.regular v.regular u.solves v.solves
    (s := bind s u.t (embed d)) (t := LatticeChart.bind t v.t d)
    (u.core_embed v hu hv) ?_ ?_
  · rw [hu.amount,LatticeChart.boxD,hv.amount]; rfl
  · rw [hu.prepare,LatticeChart.boxP,hv.prepare,embed_apply,field_wave]

theorem Chart.H_embed (hu : Inside s u.t (embed d)) (hv : LatticeChart.Inside t v.t d) :
    u.H (embed d) = v.H d := by
  rw [Chart.H,u.Z_embed v hu hv]
  simp [coordPair,embed_apply,LatticeChart.Chart.H,LatticeChart.ham]

theorem Chart.P_embed (hu : Inside s u.t (embed d)) (hv : LatticeChart.Inside t v.t d) :
    u.P (embed d) = v.P d := by
  rw [Chart.P,u.Z_embed v hu hv,embed_apply,field_wave]
  rfl

theorem Chart.z_embed (hu : Inside s u.t (embed d)) (hv : LatticeChart.Inside t v.t d) :
    u.z (embed d) = v.z d := by
  rw [Chart.z,u.core_embed v hu hv]
  rfl

theorem Chart.q_embed (hu : Inside s u.t (embed d)) (hv : LatticeChart.Inside t v.t d) :
    u.q (embed d) = v.q d := congrArg (fun z => (g z).q) (u.z_embed v hu hv)

theorem Chart.W_embed (hu : Inside s u.t (embed d)) (hv : LatticeChart.Inside t v.t d) :
    u.W (embed d) = v.W d := by
  unfold Chart.W LatticeChart.Chart.W
  congr 1
  · exact u.z_embed v hu hv
  · exact u.P_embed v hu hv

theorem Chart.liouville_embed (hu : Inside s u.t (embed d)) (hv : LatticeChart.Inside t v.t d)
    (w : LatticeChart.Input S) : u.liouville (embed d) (embed w) = v.liouville d w := by
  rw [Chart.liouville,Chart.tangent,u.W_embed v hu hv,u.q_embed v hu hv,embed_apply w,field_wave]
  rfl

theorem Chart.Z_germ_at (hu : Inside s u.t (embed d)) (hv : LatticeChart.Inside t v.t d) :
    u.Z ∘ embed =ᶠ[𝓝 d] v.Z := by
  filter_upwards [(embed.continuous.tendsto d).eventually hu.nhds,hv.nhds] with y hy hy'
  exact u.Z_embed v hy hy'

theorem Chart.H_germ_at (hu : Inside s u.t (embed d)) (hv : LatticeChart.Inside t v.t d) :
    u.H ∘ embed =ᶠ[𝓝 d] v.H := by
  filter_upwards [(embed.continuous.tendsto d).eventually hu.nhds,hv.nhds] with y hy hy'
  exact u.H_embed v hy hy'

theorem Chart.Z_germ (w : LatticeChart.Chart S s c) :
    u.Z ∘ embed =ᶠ[𝓝 (s,0,0)] w.Z :=
  u.Z_germ_at w u.near.self_of_nhds w.near.self_of_nhds

theorem Chart.H_germ (w : LatticeChart.Chart S s c) :
    u.H ∘ embed =ᶠ[𝓝 (s,0,0)] w.H :=
  u.H_germ_at w u.near.self_of_nhds w.near.self_of_nhds

/-- Only the derivative along the embedded directions is identified here.
Transverse derivatives may generate homogeneous motion. -/
theorem Chart.fderiv_embed (hu : Inside s u.t (embed d)) (hv : LatticeChart.Inside t v.t d) :
    (fderiv ℝ u.H (embed d)).comp embed = fderiv ℝ v.H d := by
  rw [← (u.H_germ_at v hu hv).fderiv_eq]
  exact ((u.analytic_at hu).differentiableAt.hasFDerivAt.comp d embed.hasFDerivAt).fderiv.symm

#print axioms Chart.Z_embed
#print axioms Chart.H_embed
#print axioms Chart.W_embed
#print axioms Chart.liouville_embed
#print axioms Chart.Z_germ
#print axioms Chart.H_germ
#print axioms Chart.fderiv_embed
end ADM.Quantum.TorusModuli
