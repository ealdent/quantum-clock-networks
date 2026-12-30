import GowdyOperatorEnergy
import GowdyBack

/-!
# Finite-frame normalization in an arbitrary real algebra
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Renorm
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

open UV (y v launch)

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- No commutativity or equations of motion are imposed on Q and P. -/
def ordered (F : Form) (Q P : A) :=
  F.xx • (Q*Q) + F.sym • (Q*P + P*Q) + F.pp • (P*P)

def linearPair (a b : ℝ) (Q P : A) := a • Q + b • P

def position (k s t : ℝ) (Q P : A) :=
  linearPair ((launch k s 1 0).q t / √k) ((launch k s 0 1).q t / √k) Q P

def velocity (k s t : ℝ) (Q P : A) :=
  linearPair ((launch k s 1 0).p t / (t * √k)) ((launch k s 0 1).p t / (t * √k)) Q P

def canonical (k s t : ℝ) (Q P : A) :=
  linearPair ((launch k s 1 0).p t / √k) ((launch k s 0 1).p t / √k) Q P

variable {k s t : ℝ}

theorem normalized_launch (hk : 0 < k) (hs : 0 < s) (Q P : A) :
    √k • (√s • position k s s Q P) = Q ∧
    √k • ((k*√s)⁻¹ • (canonical k s s Q P + (1/2:ℝ) • position k s s Q P)) = P := by
  have hq (a b : ℝ) : √s * (launch k s a b).q s = a := (UV.launch_data hk hs a b).1
  have hp (a b : ℝ) : (launch k s a b).p s + (launch k s a b).q s / 2 = b * (k*√s) := by
    have h := (UV.launch_data hk hs a b).2
    rw [v,UV.momentum,div_div,mul_comm (√s)] at h
    exact (div_eq_iff (by positivity)).mp h
  constructor
  · simp only [position,linearPair,smul_add,smul_smul]
    rw [show √k * (√s * ((launch k s 1 0).q s / √k)) = 1 by
      rw [←mul_div_assoc,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hk).ne',hq],
      show √k * (√s * ((launch k s 0 1).q s / √k)) = 0 by
        rw [←mul_div_assoc,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hk).ne',hq]]
    rw [one_smul,zero_smul,add_zero]
  · have aux (a b : ℝ) :
        √k * ((k*√s)⁻¹ * ((launch k s a b).p s / √k + 1/2 * ((launch k s a b).q s / √k))) = b := by
      rw [←mul_div_assoc,←add_div,show (1:ℝ)/2 * (launch k s a b).q s =
        (launch k s a b).q s / 2 by ring,hp]
      field_simp
    rw [canonical,position,linearPair,linearPair,smul_add (1/2:ℝ),smul_smul (1/2:ℝ),
      smul_smul (1/2:ℝ),add_add_add_comm,←add_smul,←add_smul,smul_add ((k*√s)⁻¹),
      smul_add (√k),smul_smul ((k*√s)⁻¹),smul_smul ((k*√s)⁻¹),smul_smul,smul_smul,aux,aux,
      zero_smul,one_smul,zero_add]

theorem unshear (hk : 0 < k) (ht : 0 < t) (f : Mode k) :
    v f t - y f t/(2*k*t) = f.p t/(k * √t) := by
  rw [v,UV.momentum,y]
  field_simp
  rw [Real.sq_sqrt ht.le]
  ring

theorem column (hk : 0 < k) (ht : 0 < t) (f g : Mode k) :
    k/2 * ((v f t - y f t/(2*k*t))*(v g t - y g t/(2*k*t)) + y f t * y g t) =
    t/2 * (f.p t/(t*√k) * (g.p t/(t*√k)) + k^2 * (f.q t/√k * (g.q t/√k))) := by
  rw [unshear hk ht,unshear hk ht,y,y]
  field_simp
  simp only [Real.sq_sqrt ht.le,Real.sq_sqrt hk.le]
  ring_nf
  rw [show √t ^ 4 = t^2 by rw [show (4:ℕ) = 2*2 by rfl,pow_mul,Real.sq_sqrt ht.le]]
  ring

def slopeForm (k t a b c d : ℝ) : Form :=
  ⟨t/2*(c*c+k^2*(a*a)),t/2*(c*d+k^2*(a*b)),t/2*(d*d+k^2*(b*b))⟩

theorem slopeForm_order (k t a b c d : ℝ) (Q P : A) :
    ordered (slopeForm k t a b c d) Q P =
      (t/2) • (linearPair c d Q P * linearPair c d Q P +
        k^2 • (linearPair a b Q P * linearPair a b Q P)) := by
  simp only [ordered,slopeForm,linearPair,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    smul_add,smul_smul]
  module

theorem ordered_energy (hk : 0 < k) (s : ℝ) (ht : 0 < t) (Q P : A) :
    ordered (raw k s t) Q P =
      (t/2) • (velocity k s t Q P * velocity k s t Q P +
        k^2 • (position k s t Q P * position k s t Q P)) := by
  rw [position,velocity,←slopeForm_order]
  apply congrArg (fun F => ordered F Q P)
  simp only [slopeForm,raw,quadratic,UV.scaled,Form.mk.injEq]
  exact ⟨by simpa only [sq] using column hk ht (launch k s 1 0) (launch k s 1 0),
    column hk ht _ _,by simpa only [sq] using column hk ht (launch k s 0 1) (launch k s 0 1)⟩

#print axioms normalized_launch
#print axioms unshear
#print axioms column
#print axioms slopeForm_order
#print axioms ordered_energy
end ADM.Gowdy.Operator
