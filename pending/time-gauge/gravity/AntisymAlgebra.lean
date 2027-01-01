import AntisymField

/-! # Exact antisymmetrization and the third commutator -/
noncomputable section
namespace ADM.Quantum.Response.Antisym
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

def delta (H : R → Op) (r s f : R) : Op :=
  act (H s) (act (H r) (mult (probe f))) - act (H r) (act (H s) (mult (probe f)))

def cross (H : R → Op) (r s f n a : R) : Op :=
  br (delta H r s f) (act (H n) (mult (probe a)))

theorem delta_comm (H : R → Op) (r s f : R) :
    delta H r s f = br (br (H r) (H s)) (mult (probe f)) := by
  rw [delta,act,act,act,act,right_smul,right_smul,smul_smul,smul_smul,
    Complex.I_mul_I,neg_one_smul ℂ (br (H s) (br (H r) (mult (probe f)))),
    neg_one_smul ℂ (br (H r) (br (H s) (mult (probe f)))),jacobi,skew (br (H r) (mult (probe f)))]
  abel

theorem delta_base (u : Interaction) (Λ : ℝ) (r s f : R) :
    delta (Half.halfH u Λ) r s f = -position (lie (xi r s) f) := by
  have e : br (Half.halfH u Λ r) (Half.halfH u Λ s) =
      Complex.I • Calculus.D (Half.shiftBy metric.w r s) := Half.half_HH _ _ _ _
  rw [delta_comm,e,left_smul,HJ.Oscillation.shift_mult,smul_smul,
    mul_neg,Complex.I_mul_I,neg_neg,one_smul,shift_probe]

theorem delta_conj (t : ℝ) (u : Interaction) (Λ : ℝ) (r s f : R) :
    delta (scaled t u Λ) r s f =
      ex (2*t) • conj t (delta (Half.halfH u Λ) r s f) := by
  rw [delta_comm,delta_comm,scaled,scaled,left_smul,right_smul,left_smul,left_smul,
    smul_smul,ex_add,← two_mul,conj_br,conj_br,probe_fixed]

theorem velocity_conj (t : ℝ) (u : Interaction) (Λ : ℝ) (n a : R) :
    act (scaled t u Λ n) (mult (probe a)) =
      ex t • conj t (act (Half.halfH u Λ n) (mult (probe a))) := by
  rw [act,scaled,left_smul,smul_comm,act,conj_smul,conj_br,probe_fixed]

theorem cross_conj (t : ℝ) (u : Interaction) (Λ : ℝ) (r s f n a : R) :
    cross (scaled t u Λ) r s f n a =
      ex (3*t) • conj t (cross (Half.halfH u Λ) r s f n a) := by
  rw [cross,cross,delta_conj,velocity_conj,left_smul,right_smul,smul_smul,ex_add,
    show 2*t+t=3*t by ring,conj_br]

theorem right_neg (A B : Op) : br A (-B) = -br A B := by
  rw [← neg_one_smul ℂ B,right_smul,neg_one_smul ℂ (br A B)]

theorem left_neg (A B : Op) : br (-A) B = -br A B := by
  rw [← neg_one_smul ℂ A,left_smul,neg_one_smul ℂ (br A B)]

theorem position_commute (a b : L) : br (mult a) (mult b) = 0 :=
  sub_eq_zero.mpr (mult_comm a b)

/-- No assumption on interaction, cosmological term or test wave. -/
theorem velocity_br (u : Interaction) (Λ : ℝ) (n a : R) (h : L) :
    br (act (Half.halfH u Λ n) (mult (probe a))) (mult h) =
      -Complex.I • mult (V (n*a) h) := by
  have e : mult (V (n*a) h) = (2:ℂ) • mult (Half.halfGamma n (probe a) h) := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    funext z
    simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
      mult_apply,Retarded.rate,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc]
  rw [act,Half.halfH_base,left_add,position_commute,add_zero,left_smul,Half.halfK_double,
    e,smul_smul,smul_smul,mul_neg,neg_mul]

theorem cross_base (u : Interaction) (Λ : ℝ) (r s f n a : R) :
    cross (Half.halfH u Λ) r s f n a =
      -Complex.I • mult (V (n*a) (field (lie (xi r s) f))) := by
  rw [cross,delta_base,position,left_neg,skew,velocity_br,neg_neg (-Complex.I • mult (V (n*a) (field (lie (xi r s) f))))]

#print axioms delta_comm
#print axioms delta_base
#print axioms delta_conj
#print axioms cross_conj
#print axioms cross_base
end ADM.Quantum.Response.Antisym
