import TorusRicciMatrix

/-! # Mixed extrinsic curvature from the homogeneous canonical equations -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

namespace Slice
variable {m : Slice} {Λ t : ℝ}

namespace Canonical
variable (h : m.Canonical Λ t)
include h

theorem lower_sym : (m.lowered t)ᵀ = m.lowered t := by
  rw [lowered,K,L,Matrix.mul_smul,mul_sub,Matrix.mul_smul,mul_one,
    Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_smul,
    Matrix.transpose_mul,Matrix.transpose_mul,h.symmetric,h.symP,Matrix.mul_assoc]

theorem lower_square_sym : (m.lowered t * m.K t)ᵀ = m.lowered t * m.K t := by
  have hk : (m.K t)ᵀ * m.q t = m.q t * m.K t := by
    simpa only [lowered,Matrix.transpose_mul,h.symmetric] using h.lower_sym
  rw [Matrix.transpose_mul,h.lower_sym,lowered,← Matrix.mul_assoc,hk]

theorem hamiltonian :
    (m.K t * m.K t).trace = (m.expansion t)^2 - 2*Λ := by
  rw [m.expansion_eq,K,Matrix.smul_mul,Matrix.mul_smul,sub_mul,
    mul_sub,mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    mul_one,one_mul,one_mul]
  simp only [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
  norm_num [I]
  linear_combination (m.w t) * h.energy - (2*Λ) * h.volume

/-- The mixed momentum has purely scalar derivative. -/
theorem mixed : Step m.L ((-2*m.N t*Λ*m.v t) • (1:M)) t := by
  have e := h.momentum.mul h.metric
  rw [sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,h.inv,lowered,
    Matrix.mul_assoc (m.K t),← Matrix.mul_assoc (m.P t)] at e
  change Step m.L ((-2*m.N t) • (m.K t * m.L t) - (2*m.N t*Λ*m.v t) • (1:M)
    + (2*m.N t) • (m.L t * m.K t)) t at e
  rw [m.commute] at e
  convert e using 1
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

/-- Evolution of the mixed extrinsic curvature. This uses the original
signed lapse, so there is no reparameterization before differentiating. -/
theorem weingarten :
    Step m.K ((m.N t*Λ) • (1:M) - (m.N t*m.expansion t) • m.K t) t := by
  have e := (h.mixed.sub ((Step.const (1:M)).smul (h.mixed.trace.div_const 2))).smul h.density
  simp only [smul_zero,add_zero,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] at e
  convert e using 1
  ext i j
  simp only [K,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  norm_num [I]
  linear_combination -(m.N t*Λ*(1:M) i j) * h.volume

/-- The covariant expansion form, before the lapse factor, has one
quadratic connection term from differentiating the spatial metric. -/
theorem covariant :
    Step m.lowered ((2*m.N t) • (m.lowered t * m.K t) +
      ((m.N t*Λ) • m.q t - (m.N t*m.expansion t) • m.lowered t)) t := by
  have e := h.metric.mul h.weingarten
  rw [Matrix.smul_mul,mul_sub,Matrix.mul_smul,Matrix.mul_smul,mul_one] at e
  exact e

end Canonical
end Slice

#print axioms Slice.Canonical.hamiltonian
#print axioms Slice.Canonical.weingarten
#print axioms Slice.Canonical.covariant
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
