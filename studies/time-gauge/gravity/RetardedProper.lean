import RetardedTrace
import HalfDomain

/-! # Proper-lapse normalization and finite metric weights

The three prescribed profiles are chosen at the point of evaluation.
Their field-dependent lapse coefficient still varies under commutation.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Weight

def sigma (z : Q) : R := region.read z halfDensity
def nu (z : Q) : R := region.read z Half.factor
def piece (s f k : R) (p : L) : L := V (s*k) (V (s*f) p)
def geometric (z : Q) (f k : R) : ℝ :=
  region.calculus.value z (piece (sigma z) f k (Half.subleading (sigma z)))
def coupling (u : Interaction) (z : Q) (f k : R) : ℝ :=
  region.calculus.value z (piece (sigma z) f k (Half.generator u (sigma z)))

def proper (u : Interaction) (Λ : ℝ) (z : Q) (f k : R) : ℂ :=
  (word u Λ (sigma z) (sigma z) (sigma z) f k).val z

theorem proper_eq (u : Interaction) (Λ : ℝ) (z : Q) (f k : R) :
    proper u Λ z f k = ((geometric z f k + coupling (Half.effective u Λ) z f k : ℝ) : ℂ) := by
  rw [proper,word_eq,atom_apply,Half.split_halfU,map_add,map_add,HJ.value_add]
  rfl

theorem nu_sigma (z : Q) : nu z * sigma z = 1 := by
  rw [nu,sigma,← map_mul,Half.factor_half,map_one]

theorem sigma_sq (z : Q) : sigma z ^ 2 = (g z).v := by
  rw [sigma,← map_pow,Half.half_sq,read_v]

theorem nu_sq (z : Q) : nu z ^ 2 = (g z).w := by
  rw [nu,← map_pow,Half.factor_sq,read_w]

theorem lapse_unit (z : Q) : region.read z (Half.lapse (sigma z)) = 1 := by
  rw [Half.read_lapse,mul_comm]
  exact nu_sigma z

theorem sigma_rescale (z : Q) (t : ℝ) :
    sigma (rescale (4/3*t) z) = Real.exp t • sigma z := by
  apply detect_field
  intro k
  have e := finite_weight (4/3*t) z (Half.pure_half k)
  change avg (region.read _ (region.constant k * halfDensity)) =
    Real.exp (3/4*(4/3*t)) * avg (region.read z (region.constant k * halfDensity)) at e
  rw [map_mul (region.read _),map_mul (region.read z),Region.read_const,
    Region.read_const,show (3:ℝ)/4*(4/3*t)=t by ring] at e
  rw [mul_smul_comm,map_smul,smul_eq_mul]
  exact e

theorem V_smul (m : ℝ) (f : R) (a : L) : V (m • f) a = m • V f a := by
  have e : direction (m • f) = m • direction f := by
    have ec : c (m • f) = m • c f := map_smul region.constant m f
    funext j
    rcases j with _ | ⟨i,k⟩
    · change c (m • f) * metric.w = m • (c f * metric.w)
      rw [ec,Algebra.smul_def,Algebra.smul_def]
      ring
    · change 2 * (c (m • f) * weight) * metric.q i k =
        m • (2 * (c f * weight) * metric.q i k)
      rw [ec,Algebra.smul_def,Algebra.smul_def]
      ring
  apply region.extForm
  intro z
  have h : region.atPoint z (m • direction f) = m • region.atPoint z (direction f) :=
    funext fun j => map_smul (region.read z) m (direction f j)
  rw [read_V,e,h,map_smul,map_smul,read_V]

theorem piece_smul (m : ℝ) (s f k : R) (a : L) :
    piece (m • s) f k (m • a) = (m^3) • piece s f k a := by
  rw [piece,piece,smul_mul_assoc,smul_mul_assoc,V_smul,V_smul,
    Derivation.map_smul,Derivation.map_smul,Derivation.map_smul,
    smul_smul,smul_smul,show m*m*m = m^3 by ring]

theorem V_weight (f : R) {a : L} {d : ℝ} (h : Eigen a d) :
    Eigen (V f a) (d-3/2) := by
  have eq : ofLabel (V f a) = ofLabel (Half.halfGamma 1 (probe f) a) +
      ofLabel (Half.halfGamma 1 (probe f) a) := by
    apply Subtype.ext
    funext z
    have e := rate z 1 f a
    rw [one_mul,two_mul] at e
    exact e
  have he : Eigen (probe f) (3/4) := Half.generator_weight Interaction.variableField f
  have k := Half.gamma_weight he h 1
  rw [show (3:ℝ)/4+d-9/4=d-3/2 by ring] at k
  unfold Eigen at k ⊢
  rw [eq,map_add,k,smul_add]

theorem piece_weight (s f k : R) {a : L} {d : ℝ} (h : Eigen a d) :
    Eigen (piece s f k a) (d-3) := by
  rw [show d-3=d-3/2-3/2 by ring]
  exact V_weight _ (V_weight _ h)

#print axioms proper_eq
#print axioms sigma_rescale
#print axioms piece_smul
#print axioms piece_weight
end ADM.Quantum.Retarded
