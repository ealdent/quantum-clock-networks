import TorusRicciExpansion

/-! # Evaluation of the time and space Ricci contractions -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

namespace Slice
variable (m : Slice) {Λ t : ℝ}

def timeTerm (t : ℝ) :=
  -(∑ i, deriv (fun r => m.D r i i) t) + m.a t * (m.D t).trace -
    (m.D t * m.D t).trace

def spaceTerm (t : ℝ) (i j : I) :=
  deriv (fun r => m.E r i j) t + m.a t * m.E t i j - (m.E t * m.D t) j i +
    (m.E t i j * (m.D t).trace - (m.E t * m.D t) i j)

namespace Canonical
variable {m} (h : m.Canonical Λ t)
include h

theorem time_eq : m.timeTerm t = Λ * (-(m.N t)^2) := by
  let T := deriv m.N t • m.K t +
    m.N t • ((m.N t*Λ) • (1:M) - (m.N t*m.expansion t) • m.K t)
  have hD : Step m.D T t := h.weingarten.smul h.diff.hasDerivAt
  have hd : (∑ i, deriv (fun r => m.D r i i) t) = T.trace :=
    Finset.sum_congr rfl fun i _ => (hD i i).deriv
  rw [timeTerm,hd,D,Matrix.smul_mul,Matrix.mul_smul]
  simp only [T,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,
    smul_eq_mul,h.hamiltonian,expansion,a]
  norm_num [I]
  field_simp [h.sign]
  ring

theorem space_eq (i j : I) : m.spaceTerm t i j = Λ * m.q t i j := by
  have he := h.covariant.smul (h.diff.hasDerivAt.inv h.sign)
  have hs : (m.lowered t * m.K t) j i = (m.lowered t * m.K t) i j :=
    congrArg (fun A : M => A i j) h.lower_square_sym
  unfold spaceTerm E D a
  have hd := (he i j).deriv
  simp only [Pi.inv_apply] at hd
  rw [hd,Matrix.smul_mul,Matrix.mul_smul]
  simp only [Matrix.trace_smul,expansion,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,hs]
  field_simp [h.sign]
  ring

end Canonical
end Slice
#print axioms Slice.Canonical.time_eq
#print axioms Slice.Canonical.space_eq
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
