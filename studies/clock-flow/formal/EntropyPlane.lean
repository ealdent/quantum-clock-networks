import ClockFlow.TwinClock
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! For smooth local unitary excitations, differentiate a translated
boost, in rapidity units. The Araki formula relating this derivative to
relative entropy is used in the accompanying text. -/
noncomputable section
namespace ClockFlow.Wedge
variable {u v x y r : ℝ}

open Real
variable {G : Type*} [Group G] {U V D : ℝ → G}

def modular (U V D : ℝ → G) (u v t : ℝ) :=
  moves U V u v * D t * moves U V (-u) (-v)

theorem covariance (u v t : ℝ)
    (ua : ∀ a b, U (a+b) = U a*U b) (va : ∀ a b, V (a+b) = V a*V b)
    (p : Flat U V)
    (d : ∀ x y, D t*moves U V x y = moves U V (exp t*x) (exp (-t)*y) * D t) :
    modular U V D u v t = moves U V (u*(1-exp t)) (v*(1-exp (-t))) * D t := by
  rw [modular,mul_assoc,d,← mul_assoc,
    show u*(1-exp t)=u+exp t*(-u) by ring,show v*(1-exp (-t))=v+exp (-t)*(-v) by ring]
  unfold moves
  rw [ua,va,← mul_assoc (U u * V v),mul_assoc (U u) (V v),(p _ _).symm.eq]
  simp only [mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {f : E →L[ℝ] ℝ} {a b k : E}

def sweep (a b k : E) (u v t : ℝ) :=
  (u*(1-exp t)) • a + (v*(1-exp (-t))) • b + t • k

def weight (F : E → ℝ) (a b k : E) (u v : ℝ) :=
  2*π*deriv (F ∘ sweep a b k u v) 0

theorem affine (d : HasFDerivAt F f 0) (a b k : E) (u v : ℝ) :
    weight F a b k u v = 2*π*(f k-u*f a+v*f b) := by
  have j := hasDerivAt_id' (0:ℝ)
  have m : HasDerivAt (sweep a b k u v) ((-u) • a + v • b + k) 0 := by
    simpa [sweep] using ((((j.exp.const_sub 1).const_mul u).smul_const a).add
      (((j.neg.exp.const_sub 1).const_mul v).smul_const b)).add (j.smul_const k)
  have g : sweep a b k u v 0 = 0 := by simp [sweep]
  have q : HasFDerivAt F f (sweep a b k u v 0) := g.symm ▸ d
  rw [weight,(q.comp_hasDerivAt 0 m).deriv,map_add,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  ring

def loss (S : ℝ → ℝ → ℝ) (u v : ℝ) := S 0 0-S u v

theorem reading (d : HasFDerivAt F f 0) (a b k : E) (u v : ℝ) :
    loss (weight F a b k) u v = 2*π*(u*f a-v*f b) := by
  rw [loss,affine d,affine d]
  ring

def calibrated (S : ℝ → ℝ → ℝ) (u v : ℝ) :=
  (loss S u 0/loss S 1 0)*(loss S 0 v/loss S 0 1)

theorem state_free (d : HasFDerivAt F f 0) (A : 0 < f a) (B : f b < 0) (k : E) (u v : ℝ) :
    calibrated (weight F a b k) u v = u*v := by
  simp only [calibrated,reading d,zero_mul,sub_zero,one_mul,zero_sub]
  have ha := A.ne'
  have hb := B.ne
  have hp := pi_pos
  field_simp

end ClockFlow.Wedge
