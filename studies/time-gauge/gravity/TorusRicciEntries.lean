import TorusRicciMatrix
import ADMBridge

/-! # Pointwise matrix interpretation of the ADM contractions -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {q p : Tensor R}

theorem at_sym (hq : Sym q) (x : Point) : (atPoint q x)ᵀ = atPoint q x := by
  ext i j
  exact congrArg (eval x) (hq j i)

theorem at_delta (x : Point) : atPoint delta x = 1 := by
  ext i j
  simp [atPoint,delta,apply_ite,Matrix.one_apply]

theorem at_sub (q p : Tensor R) (x : Point) :
    atPoint (q - p) x = atPoint q x - atPoint p x := by
  ext i j
  exact map_sub (eval x) _ _

theorem at_smul (f : R) (q : Tensor R) (x : Point) :
    atPoint (f • q) x = eval x f • atPoint q x := by
  ext i j
  exact map_mul (eval x) _ _

theorem at_act (q p : Tensor R) (x : Point) :
    atPoint (act q p) x = atPoint q x * atPoint p x := by
  ext i j
  simp [atPoint,act,Matrix.mul_apply]

theorem at_both (hq : Sym q) (p : Tensor R) (x : Point) :
    atPoint (ADM.both q p) x = atPoint q x * (atPoint p x * atPoint q x) := by
  rw [both_act,sym_transpose hq,at_act,at_act]

theorem at_pair (q : Tensor R) (hp : Sym p) (x : Point) :
    eval x (pair q p) = (atPoint q x * atPoint p x).trace := by
  simp only [pair,map_sum,map_mul,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    atPoint,Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (_ * ·) (congrArg (eval x) (hp i j))

theorem at_inverse (z : Q) (x : Point) :
    atPoint (g z).b x * atPoint (g z).q x = 1 := by
  rw [← at_act,(g z).inverse,at_delta]

theorem at_reverse (z : Q) (x : Point) :
    atPoint (g z).q x * atPoint (g z).b x = 1 := by
  rw [← at_act,(g z).reverse,at_delta]

theorem at_kinetic (G : Metric chart) (w : ADM.State R) (Λ : ℝ) (x : Point) :
    eval x (G.kinetic w (minimal Λ)) =
      let L := atPoint w.P x * atPoint G.q x
      (L * L).trace - L.trace ^ 2 / 2 := by
  simp only [Metric.kinetic,Metric.tau,map_sub,map_mul,map_pow,at_pair _ (both_sym G.q w.sym),
    at_both G.sq,pair_comm G.q w.P,at_pair _ G.sq,Matrix.mul_assoc,
    show eval x (constR R (minimal Λ).lam) = 1/2 from rfl]
  ring

#print axioms at_pair
#print axioms at_kinetic
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
