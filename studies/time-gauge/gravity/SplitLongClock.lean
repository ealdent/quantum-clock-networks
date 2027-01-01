import SplitLongAnomaly

/-! # A transverse area rate forces a nonzero spatial bracket at finite resolution -/
noncomputable section
namespace ADM.Split.AxialLie
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
open Dispersion (Axial Nonalias cosMode sinMode cosProfile)
open NodeShift (spatial DS)
open Three.BetaTest (movedSite)
variable {n : ℕ} {z : Raw n} {u v : R}

open AxialData
variable {k : ℤ} {a b : Cell n → ℝ} {p t : ℝ}

def clock (z : Raw n) (X : Vec R) :=
  poisson meanArea ((Laplace.normalEdge 1).grid n + (spatial X).grid n) z

theorem clock_flux (hz : Flat z) (X : Vec R) : clock z X = -flux z := by
  rw [clock,hz.meanArea_with_shift,flux,←map_neg]
  simp only [hz.area_normalEdge, sample, map_one, mul_one,Pi.neg_def]

theorem identity (hz : Flat z) (X : Vec R) (k : ℤ) (δ : ℝ) :
    anomaly z k δ = -clock z X * factor n k := by
  rw [anomaly_eq hz,clock_flux hz,neg_neg]

theorem clock_iff (hz : Flat z) (hk : Nonalias n k) (hn : Odd (n+1))
    (X : Vec R) (δ : ℝ) : anomaly z k δ = 0 ↔ clock z X = 0 := by
  rw [identity hz X,mul_eq_zero,or_iff_left (factor_ne hk hn),neg_eq_zero]

theorem data_anomaly (p : ℝ) (a b : Cell n → ℝ) (t : ℝ) (k : ℤ) (δ : ℝ) :
    anomaly (data p a b t) k δ = t * p * factor n k := by
  rw [identity (flat_data p a b t) 0,clock,(meanArea_clock _ _ _ _ _).2]
  ring

/-- On this common zero of all finite-grid tests the bracket is nonzero,
independently of the shapes of the two transverse profiles. -/
theorem on_shell (hp : p ≠ 0) (ht : t ≠ 0) (ha : Axial a) (hb : Axial b)
    (hk : Nonalias n k) (hn : Odd (n+1)) (δ : ℝ) :
    OnGrid (data p a b t) ∧ (∀ X, clock (data p a b t) X ≠ 0) ∧
      anomaly (data p a b t) k δ ≠ 0 := by
  refine ⟨onGrid hp ha hb t,fun X => ?_,?_⟩
  · rw [clock,(meanArea_clock _ _ _ _ _).2]
    exact mul_ne_zero (neg_ne_zero.mpr ht) hp
  rw [data_anomaly]
  exact mul_ne_zero (mul_ne_zero ht hp) (factor_ne hk hn)

#print axioms clock_flux
#print axioms identity
#print axioms clock_iff
#print axioms data_anomaly
#print axioms on_shell

end ADM.Split.AxialLie
