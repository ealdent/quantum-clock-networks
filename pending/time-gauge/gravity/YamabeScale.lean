import ShapeClock
import ConformalNormalTest

/-! The actual ADM metric, scalar curvature density, and conformal
Laplacian on the smooth periodic 3-torus. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open ShapeTime
open Half (Positive)
open Filter
open scoped Topology


theorem pos_mul {u v : R} (hu : Positive u) (hv : Positive v) : Positive (u*v) := by
  intro x
  rw [map_mul]
  exact mul_pos (hu x) (hv x)

theorem pos_pow {u : R} (hu : Positive u) (n : ℕ) : Positive (u^n) := by
  intro x
  rw [map_pow]
  exact pow_pos (hu x) _

theorem pos_one : Positive (1:R) := fun x => by rw [map_one]; exact one_pos

def inv (u : R) := Two.ratio 1 u

theorem inv_eq {u : R} (hu : Positive u) (x : Point) : eval x (inv u) = (eval x u)⁻¹ := by
  rw [inv,Two.ratio_at _ hu,map_one,one_div]

theorem inv_pos_field {u : R} (hu : Positive u) : Positive (inv u) :=
  Two.ratio_pos pos_one hu

theorem times_inv {u : R} (hu : Positive u) : u * inv u = 1 := by
  apply eval_ext
  intro x
  rw [map_mul,inv_eq hu,map_one,mul_inv_cancel₀ (hu x).ne']

def fourthRoot (u : R) := Two.root (Two.root u)

theorem root_positive {u : R} (hu : Positive u) : Positive (fourthRoot u) :=
  root_pos (root_pos hu)

theorem fourthRoot_pow {u : R} (hu : Positive u) : fourthRoot u ^ 4 = u := by
  apply eval_ext
  intro x
  rw [fourthRoot,map_pow,Two.root_at (root_pos hu),Two.root_at hu,
    show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (hu x).le]

variable {y z : Q} {u : R}

theorem scale_volume (hu : Positive u) (hq : (g y).q = (u^4) • (g z).q) :
    (g y).v = u^6 * (g z).v := by
  have e : (g y).v^2 = (u^6 * (g z).v)^2 := by
    rw [sq,g_square,hq,det_mul,mul_pow,sq (g z).v,g_square]
    ring
  apply eval_ext
  intro x
  have h := congrArg (eval x) e
  rw [map_pow,map_pow] at h
  exact (sq_eq_sq₀ (g_positive y x).le (pos_mul (pos_pow hu 6) (g_positive z) x).le).mp h

theorem scale_sigma (hu : Positive u) (hq : (g y).q = (u^4) • (g z).q) :
    sigma y = u^3 * sigma z := by
  have e : sigma y ^ 2 = (u^3 * sigma z)^2 := by
    rw [sigma_square,scale_volume hu hq,mul_pow,sigma_square]
    ring
  apply eval_ext
  intro x
  have h := congrArg (eval x) e
  rw [map_pow,map_pow] at h
  exact (sq_eq_sq₀ (sigma_pos y x).le (pos_mul (pos_pow hu 3) (sigma_pos z) x).le).mp h

theorem scale_inverse (hq : (g y).q = (u^4) • (g z).q) :
    (u^4) • (g y).b = (g z).b := by
  have e := (g y).inverse
  rw [hq,act_scale,← scale_act] at e
  calc
    _ = act ((u^4) • (g y).b) (act (g z).q (g z).b) := by rw [(g z).reverse,act_delta]
    _ = _ := by rw [← act_assoc,e,delta_act]

theorem scale_dens (hu : Positive u) (hq : (g y).q = (u^4) • (g z).q) :
    (g y).dens = (u^2) • (g z).dens := by
  rw [Metric.dens,Metric.dens,scale_volume hu hq,← scale_inverse hq,smul_smul,smul_smul,
    show u^2 * (g z).v * u^4 = u^6 * (g z).v by ring]

def K (z : Q) := (g z).v * (g z).ric
def flux (z : Q) (f : R) := applyVec (g z).dens (grad chart f)
def lap (z : Q) (f : R) := chart.div (flux z f)

theorem read_lap (z : Q) (f : R) :
    region.read z (Conformal.lap (region.constant f)) = lap z f := by
  simp only [Conformal.lap,Conformal.flux,lap,flux,Electric.Chart.div,applyVec,Metric.dens,
    Pi.smul_apply,smul_eq_mul,grad,map_sum,Region.read_space,map_mul,Region.read_const,
    read_v,read_b]

theorem conformal_delta (z : Q) (f : R) :
    region.velocity z Conformal.curvature (scale z (2*f)) = f * K z - 4 * lap z f := by
  have h := Conformal.read_Z z (region.constant f) Conformal.curvature
  rw [Conformal.Z_curvature,Conformal.read_field,map_sub (region.read z),
    map_mul (region.read z),map_mul (region.read z),map_ofNat,
    read_lap,Conformal.curvature_read,Region.read_const] at h
  exact h.symm

#print axioms scale_volume
#print axioms scale_sigma
#print axioms scale_dens
#print axioms conformal_delta
end ADM.Quantum.Yamabe
