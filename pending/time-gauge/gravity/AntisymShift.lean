import AntisymShiftPush

/-! # Exact scaled shift, normal-normal bracket and shift-normal bracket on all waves -/
noncomputable section
namespace ADM.Quantum.Response.Antisym
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

theorem shift_conj (t : ℝ) (r s : R) :
    conj t (Calculus.D (Half.shiftBy metric.w r s)) =
      ex (-10/3*t) • Calculus.D (Half.shiftBy metric.w r s) :=
  shift_pullback _ _ _ (fun z => shift_scale z r s t)

theorem spatial_conj (t : ℝ) (X : Vec R) :
    conj t (D X) = D X := by
  have e (z : Q) : (tangent X).X (path z t) = (1:ℝ) • jac t ((tangent X).X z) := by
    simpa only [one_smul] using tangent_scale z X t 1
  simpa only [Complex.ofReal_one,one_smul] using shift_pullback (tangent X) t 1 e

theorem scaled_HH (t : ℝ) (u : Interaction) (Λ : ℝ) (r s : R) :
    br (scaled t u Λ r) (scaled t u Λ s) =
      ex (-4/3*t) • (Complex.I • Calculus.D (Half.shiftBy metric.w r s)) := by
  have h : br (Half.halfH u Λ r) (Half.halfH u Λ s) =
      Complex.I • Calculus.D (Half.shiftBy metric.w r s) := Half.half_HH _ _ _ _
  rw [scaled,scaled,left_smul,right_smul,← conj_br,h,conj_smul,shift_conj,
    smul_comm Complex.I (ex _),smul_smul (ex t) (ex t),smul_smul (ex (t) * ex (t)) (ex _),
    ex_add,ex_add,show t+t + -10/3*t = -4/3*t by ring]

theorem scaled_DH (t : ℝ) (u : Interaction) (Λ : ℝ) (X : Vec R) (r : R) :
    br (D X) (scaled t u Λ r) =
      Complex.I • scaled t u Λ (HalfFock.transport X r) := by
  have h : br (D X) (Half.halfH u Λ r) =
      Complex.I • Half.halfH u Λ (HalfFock.transport X r) := Half.half_DH _ _ _ _
  rw [scaled,scaled,right_smul,← spatial_conj t X,← conj_br,h,conj_smul,smul_comm (ex t)]

#print axioms shift_conj
#print axioms spatial_conj
#print axioms scaled_HH
#print axioms scaled_DH
end ADM.Quantum.Response.Antisym
