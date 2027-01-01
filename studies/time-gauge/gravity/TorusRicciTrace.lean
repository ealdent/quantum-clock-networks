import TorusRicciExpansion
import Mathlib.Analysis.Matrix.Order

/-! # A strict expansion gap for nonisotropic homogeneous Einstein data -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

open scoped MatrixOrder

/-- A nonzero endomorphism self-adjoint for the spatial metric has
strictly positive trace of its square. We pass to a Euclidean frame
without making a smooth choice of that frame along the trajectory. -/
private theorem trace_positive {q b A : M} (hq : q.PosDef) (hi : b*q=1) (hi' : q*b=1)
    (hs : Aᵀ*q = q*A) (hn : A ≠ 0) : 0 < (A*A).trace := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hq.posSemidef.nonneg
  have hb : q = Bᴴ * B := hB
  have sq : qᵀ = q := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hq.isHermitian
  have sb : bᵀ = b :=
    left_inv_eq_right_inv (by
      simpa only [Matrix.transpose_mul,sq,Matrix.transpose_one] using congrArg Matrix.transpose hi') hi'
  let T := A*b
  have ht : Tᴴ = T := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    unfold T
    rw [Matrix.transpose_mul,sb]
    calc
      b*Aᵀ = b*(Aᵀ*q)*b := by simp only [Matrix.mul_assoc,hi',mul_one]
      _ = _ := by rw [hs,← Matrix.mul_assoc,hi,one_mul]
  have he : T*q = A := by simp only [T,Matrix.mul_assoc,hi,mul_one]
  let Z := B*T*Bᴴ
  have hZ : Zᴴ = Z := by
    simp only [Z,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,ht,Matrix.mul_assoc]
  have hnZ : Z ≠ 0 := by
    intro e
    apply hn
    calc
      A = b*(Bᴴ*B)*T*(Bᴴ*B) := by rw [← hb,hi,one_mul,he]
      _ = b*Bᴴ*Z*B := by simp only [Z,Matrix.mul_assoc]
      _ = 0 := by rw [e,mul_zero,zero_mul]
  have htr : (Zᴴ * Z).trace = (A*A).trace := by
    rw [hZ]
    calc
      _ = (B*(T*q*T*Bᴴ)).trace := by simp only [Z,hb,Matrix.mul_assoc]
      _ = ((T*q*T*Bᴴ)*B).trace := Matrix.trace_mul_comm _ _
      _ = _ := by rw [Matrix.mul_assoc,← hb,Matrix.mul_assoc (T*q),he]
  rw [← htr]
  exact lt_of_le_of_ne (Matrix.posSemidef_conjTranspose_mul_self Z).trace_nonneg
    (Ne.symm (mt Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hnZ))

namespace Slice.Canonical
variable {m : Slice} {Λ t : ℝ}

theorem expansion_rate (h : m.Canonical Λ t) :
    HasDerivAt m.expansion (m.N t * (3*Λ - (m.expansion t)^2)) t := by
  have he := h.weingarten.trace
  rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_one,
    smul_eq_mul,smul_eq_mul] at he
  convert he using 1
  norm_num [I,Slice.expansion]
  ring

theorem expansion_gap (h : m.Canonical Λ t) (hp : (m.q t).PosDef)
    (hn : ∀ r : ℝ, m.K t ≠ r • (1:M)) : 3*Λ < (m.expansion t)^2 := by
  let A := m.K t - (m.expansion t / 3) • (1:M)
  have h1 : (m.K t)ᵀ * m.q t = m.q t * m.K t := by
    simpa only [lowered,Matrix.transpose_mul,h.symmetric] using h.lower_sym
  have hA : Aᵀ * m.q t = m.q t * A := by
    unfold A
    rw [Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one,sub_mul,
      mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,h1]
  have hpos := trace_positive hp h.inv h.reverse hA (sub_ne_zero.mpr (hn _))
  simp only [A,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_one,h.hamiltonian,
    smul_eq_mul,Slice.expansion] at hpos
  norm_num [I] at hpos
  unfold Slice.expansion
  linarith

end Slice.Canonical

#print axioms Slice.Canonical.expansion_gap
#print axioms Slice.Canonical.expansion_rate
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
