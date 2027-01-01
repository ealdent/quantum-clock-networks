import GowdyCrossRicci
import GowdyArealActionRates
import GowdyArealCanonicalBase

/-! # Spatial ADM data of the scaled two-polarization metric

The lapse is positive. The sign ε chooses a time orientation. K is a
covariant two-tensor and the ADM momentum has both indices raised.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Real Finset
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 3000

def spatial (L : ℝ) (φ ψ γ : Field) (p : ℝ × ℝ) : Tensor ℝ :=
  fun i j => Scale.metric L φ ψ γ i.succ j.succ p

def reciprocal (L : ℝ) (φ ψ γ : Field) (p : ℝ × ℝ) : Tensor ℝ :=
  fun i j => Scale.inverse L φ ψ γ i.succ j.succ p

def lapse (L : ℝ) (φ ψ γ : Field) (p : ℝ × ℝ) :=
  √(Scale.metric L φ ψ γ 1 1 p)

def volume (L : ℝ) (φ ψ γ : Field) (p : ℝ × ℝ) :=
  √(det (spatial L φ ψ γ p))

def velocity (L : ℝ) (φ ψ γ : Field) (p : ℝ × ℝ) : Tensor ℝ :=
  fun i j => dt (Scale.metric L φ ψ γ i.succ j.succ) p

def K (ε L : ℝ) (φ ψ γ : Field) (p : ℝ × ℝ) : Tensor ℝ :=
  (ε / (2 * lapse L φ ψ γ p)) • velocity L φ ψ γ p

def momentum (ε L : ℝ) (φ ψ γ : Field) (p : ℝ × ℝ) : Tensor ℝ :=
  let b := reciprocal L φ ψ γ p
  let k := K ε L φ ψ γ p
  volume L φ ψ γ p • (both b k - pair b k • b)

def variation (l T : ℝ → ℝ) (f h g : ℝ → Field) (a x : ℝ) : Tensor ℝ :=
  fun i j => deriv (fun b => spatial (l b) (f b) (h b) (g b) (T b,x) i j) a

def pull (ε : ℝ) (l T : ℝ → ℝ) (f h g : ℝ → Field) (a x : ℝ) :=
  pair (momentum ε (l a) (f a) (h a) (g a) (T a,x)) (variation l T f h g a x)

variable {L : ℝ} {p : ℝ × ℝ}

theorem zero_shift (L : ℝ) (φ ψ γ : Field) (p : ℝ × ℝ) (i : I) :
    Scale.metric L φ ψ γ 0 i.succ p = 0 := by
  fin_cases i <;> simp [Scale.metric,Cross.metric]

theorem spatial_sym (L : ℝ) (φ ψ γ : Field) (p : ℝ × ℝ) :
    Sym (spatial L φ ψ γ p) := by
  intro i j
  simp only [spatial,Scale.metric,Pi.smul_apply,Cross.symmetric φ ψ γ i.succ j.succ]

theorem reciprocal_sym (L : ℝ) (φ ψ γ : Field) (p : ℝ × ℝ) :
    Sym (reciprocal L φ ψ γ p) := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem K_sym (ε L : ℝ) (φ ψ γ : Field) (p : ℝ × ℝ) : Sym (K ε L φ ψ γ p) := by
  intro i j
  simp only [K,velocity,Scale.metric,Pi.smul_apply,Cross.symmetric φ ψ γ i.succ j.succ]

theorem momentum_sym (ε L : ℝ) (φ ψ γ : Field) (p : ℝ × ℝ) :
    Sym (momentum ε L φ ψ γ p) := by
  intro i j
  have h := both_sym (reciprocal L φ ψ γ p) (K_sym ε L φ ψ γ p)
  simp only [momentum,Pi.smul_apply,Pi.sub_apply,h i j,reciprocal_sym L φ ψ γ p i j]

theorem inverse_identity (hL : 0 < L) (φ ψ γ : Field) (hp : 0 < p.1) :
    act (reciprocal L φ ψ γ p) (spatial L φ ψ γ p) = delta := by
  funext i j
  have h := Scale.inverse_identity hL φ ψ γ p hp i.succ j.succ
  rw [Fin.sum_univ_succ,zero_shift,mul_zero,zero_add] at h
  simpa only [Fin.succ_inj] using h

theorem lapse_pos (hL : 0 < L) (φ ψ γ : Field) (hp : 0 < p.1) :
    0 < lapse L φ ψ γ p := sqrt_pos.mpr (Scale.signature hL φ ψ γ p hp).2.1

theorem lapse_sq (hL : 0 < L) (φ ψ γ : Field) (hp : 0 < p.1) :
    lapse L φ ψ γ p^2 = -Scale.metric L φ ψ γ 0 0 p := by
  rw [lapse,Real.sq_sqrt (Scale.signature hL φ ψ γ p hp).2.1.le]
  change L * base φ γ p = -(L * -base φ γ p)
  ring

theorem det_eq (L : ℝ) (φ ψ γ : Field) (p : ℝ × ℝ) :
    det (spatial L φ ψ γ p) = L * base φ γ p * (L * p.1)^2 := by
  have h := orbit_det φ ψ γ p
  change yy φ ψ p * fiberZ φ p - yz φ ψ p * yz φ ψ p = _ at h
  simp [det,spatial,Scale.metric,Cross.metric]
  rw [mul_pow,← h]
  left
  ring

theorem det_pos (hL : 0 < L) (φ ψ γ : Field) (hp : 0 < p.1) :
    0 < det (spatial L φ ψ γ p) := by
  rw [det_eq]
  exact mul_pos (mul_pos hL (base_pos φ γ p)) (sq_pos_of_pos (mul_pos hL hp))

theorem volume_pos (hL : 0 < L) (φ ψ γ : Field) (hp : 0 < p.1) :
    0 < volume L φ ψ γ p := sqrt_pos.mpr (det_pos hL φ ψ γ hp)

theorem volume_eq (hL : 0 < L) (φ ψ γ : Field) (hp : 0 < p.1) :
    volume L φ ψ γ p = lapse L φ ψ γ p * (L * p.1) := by
  rw [volume,det_eq,sqrt_mul (mul_pos hL (base_pos φ γ p)).le,sqrt_sq (mul_pos hL hp).le]
  rfl

theorem momentum_pair (ε : ℝ) (hL : 0 < L) (φ ψ γ : Field) (hp : 0 < p.1) (D : Tensor ℝ) :
    let b := reciprocal L φ ψ γ p
    let v := velocity L φ ψ γ p
    pair (momentum ε L φ ψ γ p) D =
      ε * L * p.1 / 2 * (pair (both b v) D - pair b v * pair b D) := by
  dsimp only [momentum,K]
  rw [pair_comm,pair_mul,pair_sub,both_mul,pair_mul,pair_mul,pair_mul,
    pair_comm D (both _ _),pair_comm D (reciprocal _ _ _ _ _),volume_eq hL φ ψ γ hp]
  have hn := lapse_pos hL φ ψ γ hp
  field_simp

#print axioms spatial
#print axioms reciprocal
#print axioms lapse
#print axioms volume
#print axioms velocity
#print axioms K
#print axioms momentum
#print axioms variation
#print axioms pull
#print axioms zero_shift
#print axioms spatial_sym
#print axioms reciprocal_sym
#print axioms K_sym
#print axioms momentum_sym
#print axioms inverse_identity
#print axioms lapse_pos
#print axioms lapse_sq
#print axioms det_eq
#print axioms det_pos
#print axioms volume_pos
#print axioms volume_eq
#print axioms momentum_pair

end ADM.Gowdy.Cross.Canonical
