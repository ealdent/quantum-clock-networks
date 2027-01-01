import EinsteinKineticRealize
import EinsteinKineticConstraints

/-! A scale-restored fixed-time cubic limit. The normalized Einstein
Lagrangian is evaluated on genuine metric and rate data. The lapse
and shift have arbitrary controlled jets after their linear terms. -/
noncomputable section
namespace ADM.Quantum.EinsteinKinetic
open EinsteinVertex TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

open HJ (rescale)

variable {h k : Tensor R} {n : ℝ → R} {n' : R} {X : ℝ → Vec R} {x : Vec R}

theorem adm_limit (s H : ℝ) (hh : PhysicalTT h) (hk : PhysicalTT k)
    (hn : JetVariation n n') (hx : VecJet X x) :
    Tendsto (fun t : ℝ =>
      (adm (3*H^2) (rescale (2*s) (lift h t)) (rate s H h k t)
        (lapse n t) (T t^2 • X t) - background s H - t^2 * free s h k) / t^3)
      (𝓝[≠] 0) (𝓝 (Real.exp s * cubic h)) := by
  simpa only [lagrangian_eq] using lagrangian_limit s H hh hk hn hx

def normalConstraint (Λ : ℝ) (z : Q) (u : Tensor R) (N : R) (Y : Vec R) :=
  (g z).ric - kinetic (recip N • normalRate z u Y) - T (2*Λ)

def spatialConstraint (z : Q) (u : Tensor R) (N : R) (Y : Vec R) (i : I) :=
  divergence (g z).G (recip N • normalRate z u Y) i

theorem constraints_linear (s H : ℝ) (hh : PhysicalTT h) (hk : PhysicalTT k)
    (hn : JetVariation n n') (hx : VecJet X x) :
    let A := fun t => normalConstraint (3*H^2) (rescale (2*s) (lift h t))
      (rate s H h k t) (lapse n t) (T t^2 • X t)
    let B := fun i t => spatialConstraint (rescale (2*s) (lift h t))
      (rate s H h k t) (lapse n t) (T t^2 • X t) i
    (A 0 = 0 ∧ JetVariation A 0) ∧ ∀ i : I, B i 0 = 0 ∧ JetVariation (B i) 0 := by
  dsimp only
  simp only [normalConstraint,spatialConstraint,rate_exact,scaled_ric,scaled_connection,
    show 2*(3*H^2) = 6*H^2 by ring]
  exact ⟨scalar_linear s H hh hk hn hx,momentum_linear H hh hk hn hx⟩

#print axioms adm_limit
#print axioms constraints_linear
#print axioms independent
#print axioms kinetic_limit
#print axioms rate_derivative
end ADM.Quantum.EinsteinKinetic
