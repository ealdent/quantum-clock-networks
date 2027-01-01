import RetardedProperLocal

/-! # The full gradient and curvature response at nonzero scalar profile

The homogeneous parts are grouped by scalar degree for the fixed
half-density channel along the large-volume curve.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


theorem B_const (t : ℝ) (a : L) : B a (constR L t) = 0 := by
  simp only [B,Electric.Chart.dir,d_const,mul_zero,Finset.sum_const_zero]

theorem B_const_mul (t : ℝ) (a b : L) : B (constR L t*a) b = constR L t*B a b := by
  rw [B_mul_l,B_symm (constR L t),B_const,mul_zero,add_zero]

theorem B_chi (f k : R) : B (chi f) (chi k) =
    constR L (-1/8) * (constR L (-1/8) *
      (psi f * (psi k * B scalar scalar + scalar * B (psi k) scalar) +
       scalar * (psi k * B (psi f) scalar + scalar * B (psi f) (psi k)))) := by
  rw [chi_exact,chi_exact,B_const_mul,B_symm,B_const_mul,B_symm,B_mul_l,
    B_mul_r,B_mul_r,B_symm scalar (psi k)]

theorem B_psi (f k : R) :
    B (V k (psi f)) scalar =
      constR L (3/8) * (scalar * (psi f * B (psi k) scalar + psi k * B (psi f) scalar) +
        psi f * psi k * B scalar scalar) := by
  have he : V k (psi f) = constR L (3/8) * (scalar * (psi f * psi k)) := by
    rw [V_displacement,coeff,show (3/8:ℝ) = 2*(3/16) by norm_num,
        constR,constR,map_mul,map_ofNat]
    ring
  rw [he,B_const_mul,B_mul_l,B_mul_l]

def energy (z : Q) (a b : R) : R :=
  chart.dir (applyVec (g z).dens (grad chart a)) b

theorem read_energy (z : Q) (a b : L) :
    region.read z (B a b) = energy z (region.read z a) (region.read z b) := by
  simp only [B,energy,Electric.Chart.dir,flux,Metric.dens,applyVec,grad,Pi.smul_apply,
    smul_eq_mul,map_mul,map_sum,read_b,read_v,Region.read_space]

def zeroth (z : Q) (a b : R) : R :=
  energy z a b - (1/16:ℝ) • (a*b*((g z).v*(g z).ric))

def quadratic (z : Q) (a b p : R) : R :=
  (1/8:ℝ) • (p^2 * energy z a b) +
  (9/16:ℝ) • (p * (a * energy z b p + b * energy z a p)) +
  (17/32:ℝ) • (a*b * energy z p p) -
  (7/256:ℝ) • (p^2 * a*b*((g z).v*(g z).ric))

def quartic (z : Q) (a b p : R) : R :=
  (7/512:ℝ) • (p^2 * a*b * energy z p p)

theorem core_read (z : Q) (f k : R) :
    region.read z (gravityCore f k + matterCore f k) =
      (2:ℝ) • (zeroth z (region.read z (psi f)) (region.read z (psi k)) +
        quadratic z (region.read z (psi f)) (region.read z (psi k)) (phi z) +
        quartic z (region.read z (psi f)) (region.read z (psi k)) (phi z)) := by
  rw [gravityCore,matterCore,B_chi,B_psi,rho_exact,chi_exact,chi_exact]
  apply eval_ext
  intro x
  simp only [zeroth,quadratic,quartic,read_sub,read_neg,read_energy,read_scalar,
    Conformal.curvature_read,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,
    map_smul,smul_eq_mul,constR,AlgHom.commutes]
  rw [show algebraMap ℝ ℝ (-1/8) = -1/8 from rfl,show algebraMap ℝ ℝ (-7/128) = -7/128 from rfl,
      show algebraMap ℝ ℝ (3/8) = 3/8 from rfl,
      show eval x (region.read z (half L)) = 1/2 from rfl]
  ring

theorem geometric_exact (z : Q) (f k : R) :
    geometric z f k =
      avg (zeroth z (f*nu z) (k*nu z) + quadratic z (f*nu z) (k*nu z) (phi z) +
        quartic z (f*nu z) (k*nu z) (phi z)) := by
  have h := geometric_core z f k
  rw [core_read,read_displacement,read_displacement,map_smul,smul_eq_mul] at h
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h

#print axioms B_chi
#print axioms B_psi
#print axioms core_read
#print axioms geometric_exact
end ADM.Quantum.Retarded
