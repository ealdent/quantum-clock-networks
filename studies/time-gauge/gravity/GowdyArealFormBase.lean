import GowdyAxialScale
import ADMDeterminant

/-!
# Canonical mixed momentum of the scaled polarized metric

The spatial coordinates are x, y and z. The ordinary positive lapse and
the sign of the chosen time direction are kept separate. No equation
of motion is needed for the instantaneous momentum calculation.
-/
noncomputable section
namespace ADM.Gowdy.ArealForm
open Real
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

def spatial (L : ℝ) (φ γ : Field) (p : ℝ × ℝ) : Tensor ℝ :=
  fun i j => AxialScale.metric L φ γ i.succ j.succ p

def q (L : ℝ) (φ γ : Field) (p : ℝ × ℝ) : Vec ℝ :=
  fun i => spatial L φ γ p i i

def lapse (L : ℝ) (φ γ : Field) (p : ℝ × ℝ) :=
  √(AxialScale.metric L φ γ 1 1 p)

def volume (L : ℝ) (φ γ : Field) (p : ℝ × ℝ) :=
  √(det (spatial L φ γ p))

def rate (L : ℝ) (φ γ : Field) (p : ℝ × ℝ) : Vec ℝ :=
  fun i => dt (AxialScale.metric L φ γ i.succ i.succ) p / q L φ γ p i

/-- Density with one spatial index lowered. -/
def mixed (ε L : ℝ) (φ γ : Field) (p : ℝ × ℝ) : Vec ℝ :=
  fun i => volume L φ γ p * ε / (2 * lapse L φ γ p) *
    (rate L φ γ p i - ∑ j, rate L φ γ p j)

/-- Canonical density with both indices raised. -/
def momentum (ε L : ℝ) (φ γ : Field) (p : ℝ × ℝ) : Tensor ℝ :=
  fun i j => if i = j then mixed ε L φ γ p i / q L φ γ p i else 0

def u (φ : Field) (p : ℝ × ℝ) := p.1 * dt φ p
def E (γ : Field) (p : ℝ × ℝ) := p.1 * dt γ p

variable {L : ℝ} {φ γ : Field} {p : ℝ × ℝ}

theorem spatial_eq (L : ℝ) (φ γ : Field) (p : ℝ × ℝ) (i j : I) :
    spatial L φ γ p i j = if i = j then q L φ γ p i else 0 := by
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    rfl
  rw [spatial,AxialScale.diagonal_metric _ _ _ _ _ (mt Fin.succ_inj.mp hij),if_neg hij]
  rfl

theorem spatial_sym (L : ℝ) (φ γ : Field) (p : ℝ × ℝ) : Sym (spatial L φ γ p) := by
  intro i j
  by_cases h : i = j
  · subst j; rfl
  rw [spatial_eq,spatial_eq,if_neg h,if_neg (Ne.symm h)]

theorem zero_shift (L : ℝ) (φ γ : Field) (p : ℝ × ℝ) (i : I) :
    AxialScale.metric L φ γ 0 i.succ p = 0 := by
  rw [AxialScale.diagonal_metric _ _ _ _ _ (Ne.symm (Fin.succ_ne_zero i))]
  rfl

theorem q_pos (hL : 0 < L) (φ γ : Field) (hp : 0 < p.1) (i : I) :
    0 < q L φ γ p i := by
  obtain ⟨_,hx,hy,hz⟩ := AxialScale.signature hL φ γ p hp
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

theorem lapse_pos (hL : 0 < L) (φ γ : Field) (hp : 0 < p.1) :
    0 < lapse L φ γ p := sqrt_pos.mpr (q_pos hL φ γ hp 0)

theorem lapse_sq (hL : 0 < L) (φ γ : Field) (hp : 0 < p.1) :
    lapse L φ γ p ^ 2 = -AxialScale.metric L φ γ 0 0 p := by
  rw [lapse,Real.sq_sqrt (AxialScale.signature hL φ γ p hp).2.1.le]
  change L * base φ γ p = -(L * -base φ γ p)
  ring

theorem det_eq (L : ℝ) (φ γ : Field) (p : ℝ × ℝ) :
    det (spatial L φ γ p) = q L φ γ p 0 * (L * p.1)^2 := by
  have h : q L φ γ p 1 * q L φ γ p 2 = (L * p.1)^2 := by
    change L * (p.1^2 * exp (-φ p)) * (L * exp (φ p)) = _
    rw [mul_mul_mul_comm,mul_assoc (p.1 ^ 2),← exp_add,neg_add_cancel,exp_zero]
    ring
  simp +decide [det,spatial_eq,h]

theorem det_pos (hL : 0 < L) (φ γ : Field) (hp : 0 < p.1) :
    0 < det (spatial L φ γ p) := by
  rw [det_eq]
  exact mul_pos (q_pos hL φ γ hp 0) (sq_pos_of_pos (mul_pos hL hp))

theorem volume_pos (hL : 0 < L) (φ γ : Field) (hp : 0 < p.1) :
    0 < volume L φ γ p := sqrt_pos.mpr (det_pos hL φ γ hp)

theorem volume_eq (hL : 0 < L) (φ γ : Field) (hp : 0 < p.1) :
    volume L φ γ p = lapse L φ γ p * (L * p.1) := by
  rw [volume,det_eq,sqrt_mul (q_pos hL φ γ hp 0).le,sqrt_sq (mul_pos hL hp).le]
  rfl

/-- The actual diagonal entries have these logarithmic T derivatives. -/
theorem spatial_t (L : ℝ) (hφ : Regular φ) (hγ : Regular γ) (hp : 0 < p.1) (i : I) :
    HasDerivAt (fun t => spatial L φ γ (t,p.2) i i)
      (q L φ γ p i * ![dt γ p - dt φ p,2/p.1 - dt φ p,dt φ p] i) p.1 := by
  fin_cases i
  · change HasDerivAt (fun t => L * base φ γ (t,p.2))
      (L * base φ γ p * (dt γ p - dt φ p)) p.1
    convert (base_t hφ p hp hγ).const_mul L using 1
    unfold At
    ring
  · change HasDerivAt (fun t => L * fiberY φ (t,p.2))
      (L * fiberY φ p * (2/p.1 - dt φ p)) p.1
    convert (fiberY_t hφ p hp).const_mul L using 1
    unfold Bt
    ring
  · change HasDerivAt (fun t => L * fiberZ φ (t,p.2))
      (L * fiberZ φ p * dt φ p) p.1
    convert (fiberZ_t hφ p hp).const_mul L using 1
    unfold Ct
    ring

theorem rate_eq (hL : 0 < L) (hφ : Regular φ) (hγ : Regular γ) (hp : 0 < p.1) :
    rate L φ γ p = ![dt γ p - dt φ p,2/p.1 - dt φ p,dt φ p] := by
  funext i
  change deriv (fun t => spatial L φ γ (t,p.2) i i) p.1 / q L φ γ p i = _
  rw [(spatial_t L hφ hγ hp i).deriv,mul_div_cancel_left₀ _ (q_pos hL φ γ hp i).ne']

theorem rate_trace (hL : 0 < L) (hφ : Regular φ) (hγ : Regular γ) (hp : 0 < p.1) :
    (∑ i, rate L φ γ p i) = dt γ p - dt φ p + 2/p.1 := by
  rw [rate_eq hL hφ hγ hp,Fin.sum_univ_three]
  simp
  ring

theorem mixed_eq (ε : ℝ) (hL : 0 < L) (hφ : Regular φ) (hγ : Regular γ)
    (hp : 0 < p.1) (i : I) :
    mixed ε L φ γ p i = ε * L * ![-1,-E γ p / 2,u φ p - E γ p / 2 - 1] i := by
  rw [mixed,rate_trace hL hφ hγ hp,rate_eq hL hφ hγ hp,volume_eq hL φ γ hp]
  have hn := lapse_pos hL φ γ hp
  fin_cases i <;> simp [u,E] <;> field_simp <;> ring

theorem mixed_trace (ε : ℝ) (hL : 0 < L) (hφ : Regular φ) (hγ : Regular γ)
    (hp : 0 < p.1) :
    (∑ i, mixed ε L φ γ p i) = ε * L * (u φ p - 2 - E γ p) := by
  simp [mixed_eq ε hL hφ hγ hp,Fin.sum_univ_three]
  ring

#print axioms spatial
#print axioms q
#print axioms lapse
#print axioms volume
#print axioms rate
#print axioms mixed
#print axioms momentum
#print axioms u
#print axioms E
#print axioms spatial_eq
#print axioms spatial_sym
#print axioms zero_shift
#print axioms q_pos
#print axioms lapse_pos
#print axioms lapse_sq
#print axioms det_eq
#print axioms det_pos
#print axioms volume_pos
#print axioms volume_eq
#print axioms spatial_t
#print axioms rate_eq
#print axioms rate_trace
#print axioms mixed_eq
#print axioms mixed_trace

end ADM.Gowdy.ArealForm
