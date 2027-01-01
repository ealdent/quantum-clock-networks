import SplitTraceWaveBase

/-! # Independence of the two curvature stencils from the raw momentum -/
noncomputable section
namespace ADM.Split.TraceWave
open SplitLimit TorusSpace Finset Filter SplitADM Repeat
open Dispersion (Nonalias cosMode oldSq newSq Second)
open FlatPair (pol)
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {k : ℤ}

def SameMetric (z y : Raw n) : Prop :=
  ∀ (s : Cell n) (i j : I), z (s,(i,j),false) = y (s,(i,j),false)

theorem same_line (u v : Cell n → ℝ) (P : Tensor ℝ) (t : ℝ) :
    SameMetric (line (diagStep n) (withMomentum u v P) t)
      (line (diagStep n) (Dispersion.direction u v) t) := by
  intro s i j
  simp [line,withMomentum]

/-- Any second derivative expression independent of the momenta can be used. -/
def MetricSecond (L : Second) : Prop :=
  ∀ {m : ℕ} {z y : Raw m}, SameMetric z y → ∀ (x : Cell m) (a b i j : I),
    read z x (L a b i j) = read y x (L a b i j)

private theorem sub_read (z : Raw n) (x : Cell n) (e f : E) :
    read z x (.sub e f) = read z x e - read z x f := rfl

namespace SameMetric
variable {z y : Raw n} (h : SameMetric z y)

include h

theorem metric (x : Cell n) (i j : I) :
    read z x (q i j) = read y x (q i j) := by
  unfold SameMetric at h
  simp only [q,symField,read_mul,read_half,read_add,id_eq,read_letter,h]

theorem determinant (x : Cell n) : read z x deltaE = read y x deltaE := by
  simp only [deltaE,read_mul,read_add,sub_read,h.metric]

private theorem cof (x : Cell n) (i j : I) :
    read z x (cofE i j) = read y x (cofE i j) := by
  fin_cases i <;> fin_cases j <;> simp [cofE,read_mul,sub_read,h.metric]

private theorem first (x : Cell n) (r : Radius) (a i j : I) :
    read z x (dq r a i j) = read y x (dq r a i j) := by
  unfold SameMetric at h
  simp only [dq,symField,read_mul,read_half,read_add,read_diff,read_letter,h]

private theorem gamma (x : Cell n) (r : Radius) (k i j : I) :
    read z x (gammaE r k i j) = read y x (gammaE r k i j) := by
  simp only [gammaE,read_total,read_mul,h.cof,firstE,read_half,read_add,sub_read,h.first]

open Dispersion (gammaWith firstWith ricciWith potentialWith)

private theorem gamma_deriv {L : Second} (hL : MetricSecond L) (x : Cell n) (a k i j : I) :
    read z x (gammaWith L a k i j) = read y x (gammaWith L a k i j) := by
  simp only [gammaWith,read_total,read_mul,h.cof,firstWith,read_half,sub_read,read_add,hL h,
    h.determinant,h.first,h.gamma]

private theorem ricci {L : Second} (hL : MetricSecond L) (x : Cell n) (i j : I) :
    read z x (ricciWith L i j) = read y x (ricciWith L i j) := by
  simp only [ricciWith,read_total,sub_read,read_add,read_mul,h.gamma_deriv hL,h.gamma]

theorem potential {L : Second} (hL : MetricSecond L) (x : Cell n) :
    read z x (potentialWith L) = read y x (potentialWith L) := by
  simp only [potentialWith,sub_read,read_coeff,pairE,read_total,read_mul,h.cof,h.ricci hL]

end SameMetric

theorem metric_ddq : MetricSecond ddq := by
  intro m z y h x a b i j
  unfold SameMetric at h
  simp only [ddq,symField,read_mul,read_half,read_add,read_diff,read_letter,h]

theorem metric_edge : MetricSecond Laplace.secondEdge := by
  intro m z y h x a b i j
  by_cases hab : a = b
  · subst b
    simp only [Laplace.read_pure,h.metric]
  rw [Laplace.edge_mixed hab,metric_ddq h]

#print axioms SameMetric
#print axioms same_line
#print axioms MetricSecond
#print axioms SameMetric.metric
#print axioms SameMetric.determinant
#print axioms SameMetric.potential
#print axioms metric_ddq
#print axioms metric_edge
end ADM.Split.TraceWave
