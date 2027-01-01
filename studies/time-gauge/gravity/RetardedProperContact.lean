import RetardedProperLimit
import HalfSymContact

/-! # A normalized double commutator on the full polynomial domain -/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


open Filter
open scoped Topology

private theorem neg_bracket {A : Type} [Ring A] (x y : A) :
    -x * y - y * -x = -(x*y-y*x) := by
  rw [neg_mul,mul_neg]
  abel

private theorem scaled_bracket {A : Type} [Ring A] [Algebra ℂ A] (x y : A) (a : ℂ) :
    (a • x) * y - y * (a • x) = a • (x*y-y*x) := by
  rw [smul_mul_assoc,mul_smul_comm,smul_sub]

private theorem neg_twice {A : Type} [Ring A] [Algebra ℂ A] (x : A) :
    -Complex.I • -x = Complex.I • x := by
  rw [neg_smul,smul_neg,neg_neg]

/-- Interaction-independent response to any integrated local multiplier. -/
theorem response_br (u : Interaction) (Λ : ℝ) (r f : R) (a : L) :
    br (response u Λ r f) (mult a) = mult (V (r*f) a) := by
  have h (A B : Module.End ℂ Wave) : br (-A) B = -br A B := neg_bracket A B
  rw [response,h,Half.halfH_br,Half.halfK_double]
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext z
  simp only [LinearMap.neg_apply,LinearMap.smul_apply,Submodule.coe_neg,Pi.neg_apply,
    Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mult_apply,rate,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem weighted_probe (r k : R) : V r (probe k) = c r * (c k * contact) := by
  rw [← V_probe]
  change V r (c k * halfDensity * scalar) = c r * V 1 (c k * halfDensity * scalar)
  simp only [V_mul,V_c,V_half,V_scalar,psi,chi,c_one]
  ring

theorem contact_field (z : Q) (N f k : R) :
    region.read z (V (sigma z*N*f) (probe k)) =
      N*f*k - (3/16:ℝ) • (N*f*k * phi z^2) := by
  rw [weighted_probe,map_mul,map_mul,read_c,read_c,contact,map_mul,
    read_sub,map_one,map_mul,map_mul,read_scalar]
  have e : sigma z * region.read z Half.factor = 1 := by
    rw [mul_comm]; exact nu_sigma z
  have e' : region.read z (constR L (3/16)) = constR R (3/16) := (region.read z).commutes _
  rw [e',Algebra.smul_def]
  calc
    _ = sigma z * region.read z Half.factor *
        (N*f*k - constR R (3/16) * (N*f*k * phi z^2)) := by ring
    _ = _ := by rw [e,one_mul]; rfl

/-- The prescribed profile is selected at the evaluation metric. -/
def kick (u : Interaction) (Λ : ℝ) (z : Q) (N f : R) : Module.End ℂ Wave :=
  (-Complex.I) • response u Λ (sigma z*N) f

theorem kick_is (u : Interaction) (Λ : ℝ) (z : Q) (N f : R) :
    kick u Λ z N f = Complex.I • br (Half.halfH u Λ (sigma z*N)) (mult (probe f)) := by
  rw [kick,response]
  exact neg_twice (br (Half.halfH u Λ (sigma z*N)) (mult (probe f)))

theorem kick_exact (u : Interaction) (Λ : ℝ) (z : Q) (N f k : R) (t : ℝ) (p : Wave) :
    (br (kick u Λ (path z t) N f) (mult (probe k)) p).val (path z t) =
      -Complex.I * ((avg (N*f*k) -
        3/16 * (Real.exp (-t)^2 * avg (N*f*k*phi z^2)) : ℝ) : ℂ) * p.val (path z t) := by
  have h (A B : Module.End ℂ Wave) (a : ℂ) : br (a • A) B = a • br A B :=
    scaled_bracket A B a
  rw [kick,h,response_br,LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul,mult_apply,← mul_assoc]
  have he : region.calculus.value (path z t) (V (sigma (path z t)*N*f) (probe k)) =
      avg (N*f*k) - 3/16 * (Real.exp (-t)^2 * avg (N*f*k*phi z^2)) := by
    change avg (region.read (path z t) _) = _
    rw [contact_field,path_phi,smul_pow,mul_smul_comm,map_sub,map_smul,map_smul,smul_eq_mul,
      smul_eq_mul]
  rw [he]

theorem kick_limit (u : Interaction) (Λ : ℝ) (z : Q) (N f k : R)
    (p : ℝ → Wave) (a : ℂ) (hp : Tendsto (fun t => (p t).val (path z t)) atTop (𝓝 a)) :
    Tendsto (fun t => (br (kick u Λ (path z t) N f) (mult (probe k)) (p t)).val (path z t))
      atTop (𝓝 (-Complex.I * (avg (N*f*k) : ℂ) * a)) := by
  simp only [kick_exact]
  have h := ((((small.pow 2).mul_const (avg (N*f*k*phi z^2))).const_mul (3/16)
    ).const_sub (avg (N*f*k))).ofReal
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,mul_zero,sub_zero] using
    (h.const_mul (-Complex.I)).mul hp

#print axioms response_br
#print axioms kick_is
#print axioms kick_exact
#print axioms kick_limit
end ADM.Quantum.Retarded
