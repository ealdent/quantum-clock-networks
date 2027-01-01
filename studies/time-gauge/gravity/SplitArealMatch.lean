import SplitArealDevelopment

/-! # Recover the ADM data from the four-metric and its derivative -/
noncomputable section
namespace ADM.Split.Areal
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped ContDiff
open SplitADM Repeat
open AxialData (Longitudinal)
open Gowdy (Field)
variable {p t : ℝ} {a : R}

open Gowdy (halfPlane)
variable {φ γ ψ η : Field}

def along (p t : ℝ) (φ γ : Field) (x : Point) (i j : I) (τ : ℝ) :=
  space p t φ γ i.succ j.succ (epoch p t τ,x 0)

theorem initial_metric (hp : p ≠ 0) (ht : t ≠ 0) (h : Evolved p t a φ γ) (x : Point) (i j : I) :
    along p t φ γ x i j 0 = eval x (metric (seed p a t) i j) := by
  have hs := start_pos hp ht
  have hq : metric (seed p a t) = delta := AxialData.metric_smooth _ _ _ _
  rw [along,epoch,mul_zero,add_zero,space,Gowdy.AxialSlice.spatial_metric hs (scale_start hp ht)
    (Gowdy.AxialTrace.initial hs h), hq, delta]
  split <;> simp

theorem initial_derivative (hp : p ≠ 0) (ht : t ≠ 0) (ha : Longitudinal a)
    (h : Evolved p t a φ γ) (x : Point) (i j : I) :
    HasDerivAt (along p t φ γ x i j)
      (eval x (SplitADM.slope (normal 1) (seed p a t) true i j)) 0 := by
  rw [match_velocity hp ha]
  exact Gowdy.AxialSlice.development_deriv (start_pos hp ht) h _ _ _ _ _

/-- Inverse of V = 2P - tr(P) I on the initial Euclidean slice. -/
def recover (V : Tensor ℝ) (i j : I) := (V i j - diag V * delta i j) / 2

theorem invert_flat (x : Point) (P : Tensor R) (i j : I) :
    recover (fun k l => eval x (qdot delta P 1 k l)) i j = eval x (P i j) := by
  simp only [recover,diag,flat_velocity,Fin.sum_univ_three,delta]
  simp only [↓reduceIte,map_sub,map_mul,map_ofNat,map_add,map_one]
  split <;> simp only [map_one,map_zero] <;> ring

theorem initial_momentum (hp : p ≠ 0) (ht : t ≠ 0) (ha : Longitudinal a)
    (h : Evolved p t a φ γ) (x : Point) (i j : I) :
    recover (fun k l => deriv (along p t φ γ x k l) 0) i j =
      eval x (momentum (seed p a t) i j) := by
  have hq : metric (seed p a t) = delta := AxialData.metric_smooth _ _ _ _
  simp only [(initial_derivative hp ht ha h x _ _).deriv,normal_velocity,hq]
  exact invert_flat x _ i j

#print axioms initial_metric
#print axioms initial_derivative
#print axioms invert_flat
#print axioms initial_momentum

end ADM.Split.Areal
