import GowdyCrossVolumeForm

/-! # Moving wave variable and exact split of the classical radiation density -/
noncomputable section
namespace ADM.Gowdy.Cross.VolumeMovingForm
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Real Cauchy Canonical VolumeForm
open ArealForm (u)
open ArealReduction (piAt)
open ArealCanonical (Q P)

variable {ε L t : ℝ} {φ ψ γ : Field}
variable {l T : ℝ → ℝ} {f h g : ℝ → Field} {a dl dT : ℝ}

def movingQ (φ : Field) (z : ℝ × ℝ) := φ z - log z.1

def kinetic (r p m : ℝ) := p^2 + exp (-(2*r)) * m^2

def gradient (r a w : ℝ) := a^2 + exp (2*r) * w^2

theorem position_eq (hL : 0 < L) (ht : 0 < t) (φ : Field) (x : ℝ) :
    shiftedQ L φ (t,x) - log (L*t) = movingQ φ (t,x) := by
  rw [shiftedQ,movingQ,log_mul hL.ne' ht.ne']
  ring

theorem split (b r p a m w : ℝ) :
    radiation (exp b) (r+b) p a m w =
      kinetic r p m + exp b ^ 2 * gradient r a w := by
  unfold radiation kinetic gradient
  rw [show -(2*(r+b)) = -(2*r) - (b+b) by ring,exp_sub,exp_add,
    show 2*(r+b) = 2*r + (b+b) by ring,exp_add,exp_add]
  have hb := exp_pos b
  field_simp
  ring

theorem split_term (hL : 0 < L) (ht : 0 < t) (ε : ℝ) (φ ψ : Field) (x : ℝ) :
    let r := movingQ φ (t,x)
    waveTerm ε L φ ψ t x =
      kinetic r (shiftedP ε L φ (t,x)) (M ε L φ ψ (t,x)) +
      exp (log (L*t)) ^ 2 * gradient r (dx φ (t,x)) (dx ψ (t,x)) := by
  dsimp only [waveTerm]
  rw [← split,exp_log (mul_pos hL ht)]
  rw [← position_eq hL ht,sub_add_cancel]

def rate (T : ℝ → ℝ) (f : ℝ → Field) (a x : ℝ) :=
  deriv (fun b => movingQ (f b) (T b,x)) a

theorem moving_rate (hl : HasDerivAt l dl a) (hT : HasDerivAt T dT a)
    (hL : 0 < l a) (ht : 0 < T a) (x : ℝ)
    (hf : DifferentiableAt ℝ (fun b => f b (T b,x)) a) :
    rate T f a x = qRate l T f a x - deriv (fun b => log (l b*T b)) a := by
  have he : (fun b => movingQ (f b) (T b,x)) =ᶠ[𝓝 a]
      fun b => shiftedQ (l b) (f b) (T b,x) - log (l b*T b) := by
    filter_upwards [hl.continuousAt.eventually (lt_mem_nhds hL),
      hT.continuousAt.eventually (lt_mem_nhds ht)] with b hb hb'
    exact (position_eq hb hb' (f b) x).symm
  have hq : DifferentiableAt ℝ (fun b => shiftedQ (l b) (f b) (T b,x)) a :=
    hf.add (hl.log hL.ne').differentiableAt
  rw [rate,he.deriv_eq]
  exact deriv_sub hq ((hl.mul hT).log (mul_pos hL ht).ne').differentiableAt

#print axioms movingQ
#print axioms kinetic
#print axioms gradient
#print axioms position_eq
#print axioms split
#print axioms split_term
#print axioms rate
#print axioms moving_rate

end ADM.Gowdy.Cross.VolumeMovingForm
