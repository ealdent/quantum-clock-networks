import TorusResponseReading

/-! # Exact translation charges in the enlarged Hamiltonian system

At each instant, holding the two homogeneous coordinates fixed gives the
wave projection of the vector field. The homogeneous coordinates can evolve
along the path. Conservation follows pointwise from the Noether identity.
-/
noncomputable section
namespace ADM.Quantum.TorusModuli.Response
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open LatticeShear (Probe shear shear_probe bending unit_norm unit_planar)
open LatticeChart (unitCoord)
open LatticeLift

variable {S : Finset Site} {s c r : ℝ}

open LatticeChart (orbit action shifted shifted_add shifted_scale shifted_delta)

/-- Section at specified homogeneous shape and comoving momentum. -/
def sectionData (a b : Hom) (d : LatticeChart.Input S) : Input S :=
  (d.1,(a,d.2.1),(b,d.2.2))

theorem section_derivative (a b : Hom) (d : LatticeChart.Input S) :
    HasFDerivAt (sectionData a b) embed d := by
  have eq : sectionData (S := S) a b =
      fun y => ((0,(a,0),(b,0)) : Input S) + embed y := by
    funext y
    simp [sectionData,embed_apply,Prod.mk_add_mk]
  rw [eq]
  exact embed.hasFDerivAt.const_add _

theorem wave_projection {H : Input S → ℝ} {K : LatticeChart.Input S → ℝ} (d : Input S)
    (κ : ℝ) (h : (fderiv ℝ H d).comp embed = fderiv ℝ K (waves S d)) :
    waves S (canonicalField κ H d) = LatticeChart.canonicalField κ K (waves S d) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i b
    change κ * fderiv ℝ H d (0,0,(0,unitCoord i b)) =
      κ * fderiv ℝ K (waves S d) (0,0,unitCoord i b)
    rw [← h]
    rfl
  · funext i b
    change -κ * fderiv ℝ H d (0,(0,unitCoord i b),0) =
      -(κ * fderiv ℝ K (waves S d) (0,unitCoord i b,0))
    rw [← h,neg_mul]
    rfl

/-- Exact tangential projection at the embedded wave chart. -/
theorem wave_restriction (u : Chart S s c) (v : LatticeChart.Chart S r c)
    {d : LatticeChart.Input S} (hu : Inside s u.t (embed d)) (hv : LatticeChart.Inside r v.t d) :
    waves S (flow u (embed d)) = LatticeChart.canonicalField (-4/c) v.H d :=
  wave_projection (embed d) (-4/c) (K := v.H) (u.fderiv_embed v hu hv)

theorem orbit_field (z : Point) (a : Hom) (x : LatticeChart.Coord S) :
    field (a,orbit z x) = shifted z (field (a,x)) := by
  have e : shifted z (uniform a) = uniform a := by
    funext i j
    rw [shifted,uniform,translate_smul]
    rfl
  rw [field,field,LatticeChart.field_orbit,shifted_add,e]

theorem section_invariant (u : Chart S s c) (a b : Hom) (d : LatticeChart.Input S)
    (h : Inside s u.t (sectionData a b d)) (z : Point)
    (hz : Inside s u.t (sectionData a b (action z d))) :
    u.H (sectionData a b (action z d)) = u.H (sectionData a b d) := by
  have he : u.Z (sectionData a b (action z d)) = shifted z (u.Z (sectionData a b d)) := by
    apply u.regular.aligned.eqv
    constructor
    · change (g (u.core (sectionData a b (action z d)))).q =
        shifted z (g (u.core (sectionData a b d))).q
      rw [u.metric hz,u.metric h,shifted_add,shifted_delta]
      exact congrArg (delta + ·) (orbit_field z a d.2.1)
    · constructor
      · rw [hz.amount,h.amount]; rfl
      · rw [hz.prepare,h.prepare,shifted_scale]
        exact congrArg (Real.exp (-(2*d.1)) • ·) (orbit_field z b d.2.2)
  rw [Chart.H,Chart.H,he,LatticeChart.avg_diag_shift]
  simp only [coordPair,sectionData,action,LatticeChart.orbit_coordinates]

theorem moment_derivative (u : Chart S s c) {γ : ℝ → Input S}
    (hd : Inside s u.t (γ r)) (h : HasDerivAt γ (flow u (γ r)) r) (j : I) :
    HasDerivAt (fun t => moment (γ t) j) 0 r := by
  let a := (γ r).2.1.1
  let b := (γ r).2.2.1
  let K := u.H ∘ sectionData (S := S) a b
  let η := fun t => waves S (γ t)
  have hf : HasFDerivAt K ((fderiv ℝ u.H (γ r)).comp embed) (η r) :=
    (u.analytic_at hd).differentiableAt.hasFDerivAt.comp (η r) (section_derivative a b (η r))
  have hv : HasDerivAt η (LatticeChart.canonicalField (-4/c) K (η r)) r := by
    rw [show LatticeChart.canonicalField (-4/c) K (η r) = waves S (flow u (γ r)) from
      (wave_projection (γ r) (-4/c) (H := u.H) (K := K) hf.fderiv.symm).symm]
    exact (waves S).hasFDerivAt.comp_hasDerivAt r h
  have hi := LatticeChart.invariant_germ_of_neighborhood (H := K) (d₀ := η r)
    (U := {d | Inside s u.t (sectionData a b d)})
    ((section_derivative a b (η r)).continuousAt.preimage_mem_nhds hd.nhds)
    (fun d h z hz => section_invariant u a b d h z hz)
  exact LatticeChart.moment_hasDerivAt_zero hv hf.differentiableAt hi.self_of_nhds j

#print axioms wave_restriction
#print axioms section_invariant
#print axioms moment_derivative
end ADM.Quantum.TorusModuli.Response
