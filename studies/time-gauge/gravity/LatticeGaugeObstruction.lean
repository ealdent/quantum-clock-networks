import LatticeGaugeFrozen

/-! # No nonzero smooth lapse keeps the wave chart invariant -/
noncomputable section
namespace ADM.Quantum.LatticeGauge
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced LatticeChart
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 800000


open LatticeShear
variable {S : Finset Site} {c : ℝ} (u : LatticeChart.Chart S 0 c)

/-- The two necessary Einstein equations already conflict at the initial slice.
The force is computed with the shifted ADM generator at fixed lapse and shift. -/
theorem obstruction (i : ↥S) (b : Fin 2) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ),
      LatticeExact.Vacuum c (flat 0) (u.W (0,0,t • unitCoord i b)) ∧
      ∀ (N : R) (_ : N ≠ 0) (X : Vec R) (γ : ℝ → Input S) (r : ℝ) (v : Input S),
        γ r = (0,0,t • unitCoord i b) → HasDerivAt γ v r →
        (∀ j k x, HasDerivAt (fun w => eval x (u.q (γ w) j k))
          (eval x (qdot u (γ r) N X j k)) r) →
        ¬HasDerivAt (fun w => shearReading u (shear i.val.1.val) (γ w))
          (force c N X (shear i.val.1.val) (u.P (γ r)) (u.sym _)) r := by
  let p := unitCoord i b
  filter_upwards [forced u i b,mem_nhdsWithin_of_mem_nhds (small_ray u p),
    mem_nhdsWithin_of_mem_nhds (stationary u p)] with t hf ht hs
  refine ⟨flat_vacuum u ht,?_⟩
  intro N hn X γ r v he hg hm
  have eq : qdot u (γ r) N X = u.tangent (γ r) v := by
    funext j k
    apply eval_ext
    exact fun x => (hm j k x).unique (metric_derivative u hg (he.symm ▸ ht) j k x)
  rw [he] at eq
  have hv : v.1 ≠ 0 := fun h => hn (hs N X v h eq)
  have a := hf _ _ (normalize u ht hv eq)
  rw [response_scale u i b ht] at a
  exact shear_equation_fails u (TensorForm.forward_ne i.val.1.property)
    (right_ne_zero_of_mul a) γ r he

#print axioms obstruction

end ADM.Quantum.LatticeGauge
