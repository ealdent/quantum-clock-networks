import EinsteinKineticScale

/-! An exact ADM formula on the rescaled positive configuration.
The time derivative is taken along a true path of metrics. -/
noncomputable section
namespace ADM.Quantum.EinsteinKinetic
open EinsteinVertex TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

open HJ (rescale)

def rate (s H : ℝ) (h k : Tensor R) (t : ℝ) :=
  size (2*s) • (T (2*H) • (g (lift h t)).q + velocity h k t)

theorem T_eval (x : Point) (c : ℝ) : eval x (T c) = c := (eval x).commutes _

theorem rate_derivative (s H : ℝ) {h k : Tensor R} (hh : PhysicalTT h) (hk : Sym k) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ (x : Point) (i j : I),
      HasDerivAt (fun u : ℝ =>
        eval x ((g (rescale (2*(s+H*u)) (lift (h + u • k) t))).q i j))
        (eval x (rate s H h k t i j)) 0 := by
  filter_upwards [physical_velocity hh k hk] with t ht
  intro x i j
  have a := ((((hasDerivAt_id' (0:ℝ)).const_mul H).const_add s).const_mul 2).exp
  have b := (ht i j).base.pointwise x
  have e := a.mul b
  simp only [mul_zero,zero_smul,add_zero,mul_one] at e
  simp only [scaled_q,rate,size,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_mul,map_add,T_eval]
  convert e using 1
  ring

/-- This definition is on arbitrary actual ADM data. The lapse is
treated separately from E, which is N times the extrinsic curvature. -/
def normalRate (z : Q) (u : Tensor R) (Y : Vec R) :=
  half R • act (g z).b (u - lie chart Y (g z).q)

theorem rate_exact (s H : ℝ) (h k : Tensor R) (X : ℝ → Vec R) (t : ℝ) :
    normalRate (rescale (2*s) (lift h t)) (rate s H h k t) (T t^2 • X t) = E H h k X t := by
  have p : half R * T (2*H) = T H := by
    rw [T,T,half,← map_mul]
    congr 1
    ring
  have sub (A B : Tensor R) : size (2*s) • A - size (2*s) • B = size (2*s) • (A-B) :=
    (smul_sub (size (2*s)) A B).symm
  rw [normalRate,rate,scaled_q,scaled_b,lie_size,sub,scale_act,act_scale,
    ← mul_smul (size (-(2*s))) (size (2*s)),
    size_cancel,one_smul,add_sub_assoc,act_add,act_scale,(g (lift h t)).inverse,smul_add,
    ← mul_smul,p,E]

/-- Vacuum Einstein–Hilbert Lagrangian in ADM form, before the overall
coupling constant, per unit comoving volume. For positive N, recip N is
the actual pointwise inverse, as proved by recip_mul. -/
def adm (Λ : ℝ) (z : Q) (u : Tensor R) (N : R) (Y : Vec R) : ℝ :=
  avg ((g z).v * (N * ((g z).ric - T (2*Λ)) + recip N * kinetic (normalRate z u Y)))

theorem lagrangian_eq (s H : ℝ) (h k : Tensor R) (n : ℝ → R)
    (X : ℝ → Vec R) (t : ℝ) :
    lagrangian s H h k n X t = adm (3*H^2) (rescale (2*s) (lift h t))
      (rate s H h k t) (lapse n t) (T t^2 • X t) := by
  rw [lagrangian,spatial,← avg_T,← avg_T,← map_add,adm,rate_exact,scaled_ric,scaled_v,
    show 2*(3*H^2) = 6*H^2 by ring]
  have e : size (3*s) * size (-(2*s)) = T (Real.exp s) := by
    rw [size_mul,show 3*s + -(2*s) = s by ring,size]
  apply congrArg avg
  rw [density,invLapse,← e]
  change _ + size (3*s) * _ = _
  ring

#print axioms rate_derivative
#print axioms rate_exact
#print axioms lagrangian_eq
end ADM.Quantum.EinsteinKinetic
