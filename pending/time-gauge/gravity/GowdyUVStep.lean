import GowdyUVBase

/-!
# The real transfer matrix and its complex-linear decomposition

The complex coordinate is z = x + i r. Multiplying z by a common
positive normalization at both times leaves α and β unchanged.
-/

noncomputable section
namespace ADM.Gowdy.UV
open Complex
set_option maxHeartbeats 780000

structure Step where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Step

def det (M : Step) := M.a*M.d - M.b*M.c
def top (M : Step) (x r : ℝ) := M.a*x + M.b*r
def bot (M : Step) (x r : ℝ) := M.c*x + M.d*r
def adj (M : Step) : Step := ⟨M.d,-M.b,-M.c,M.a⟩

def alpha (M : Step) : ℂ := ⟨(M.a+M.d)/2,(M.c-M.b)/2⟩
def beta (M : Step) : ℂ := ⟨(M.a-M.d)/2,(M.c+M.b)/2⟩

theorem action (M : Step) (x r : ℝ) :
    (⟨M.top x r, M.bot x r⟩ : ℂ) =
      M.alpha * ⟨x,r⟩ + M.beta * star (⟨x,r⟩ : ℂ) := by
  apply Complex.ext <;> simp [alpha, beta, top, bot] <;> ring

theorem beta_sq (M : Step) :
    ‖M.beta‖ ^ 2 = ((M.a-M.d)^2 + (M.c+M.b)^2)/4 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [beta]
  ring

theorem canonical_relation (M : Step) : ‖M.alpha‖ ^ 2 - ‖M.beta‖ ^ 2 = M.det := by
  rw [beta_sq, Complex.sq_norm, Complex.normSq_apply]
  simp only [alpha, det]
  ring

theorem beta_energy (M : Step) :
    4 * ‖M.beta‖ ^ 2 = M.a^2 + M.c^2 + (M.b^2 + M.d^2) - 2*M.det := by
  rw [beta_sq,det]
  ring

theorem adj_beta_sq (M : Step) : ‖M.adj.beta‖ ^ 2 = ‖M.beta‖ ^ 2 := by
  rw [beta_sq,beta_sq,adj]
  dsimp
  ring

theorem beta_real (M : Step) : |M.a-M.d| ≤ 2 * ‖M.beta‖ := by
  have h := Complex.abs_re_le_norm M.beta
  change |(M.a - M.d)/2| ≤ ‖M.beta‖ at h
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith

theorem beta_imag (M : Step) : |M.c+M.b| ≤ 2 * ‖M.beta‖ := by
  have h := Complex.abs_im_le_norm M.beta
  change |(M.c + M.b)/2| ≤ ‖M.beta‖ at h
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith

end Step

def scaled (k s t : ℝ) : Step :=
  ⟨y (launch k s 1 0) t, y (launch k s 0 1) t,
   v (launch k s 1 0) t, v (launch k s 0 1) t⟩

variable {k s t : ℝ} (hk : 0 < k) (hs : 0 < s) (ht : 0 < t)
include hk hs ht

theorem scaled_det : (scaled k s t).det = 1 := by
  have h := area_preserved (launch k s 1 0) (launch k s 0 1) hs ht
  rw [(launch_data hk hs 1 0).1, (launch_data hk hs 1 0).2,
    (launch_data hk hs 0 1).1, (launch_data hk hs 0 1).2] at h
  simp only [Step.det,scaled]
  linear_combination h

/-- The transfer matrix acts on every exact solution. -/
theorem scaled_action (f : Mode k) :
    y f t = (scaled k s t).top (y f s) (v f s) ∧
    v f t = (scaled k s t).bot (y f s) (v f s) := by
  have h := area_preserved f (launch k s 0 1) hs ht
  have g := area_preserved (launch k s 1 0) f hs ht
  rw [(launch_data hk hs 0 1).1, (launch_data hk hs 0 1).2] at h
  rw [(launch_data hk hs 1 0).1, (launch_data hk hs 1 0).2] at g
  have d := scaled_det hk hs ht
  simp only [Step.det, scaled] at d
  simp only [mul_one, mul_zero, one_mul, zero_mul, sub_zero] at h g
  simp only [Step.top, Step.bot, scaled]
  rw [← h, ← g]
  constructor
  · linear_combination -y f t * d
  · linear_combination -v f t * d

theorem scaled_transfer (a b : ℝ) :
    y (launch k s a b) t = (scaled k s t).top a b ∧
    v (launch k s a b) t = (scaled k s t).bot a b := by
  have h := scaled_action hk hs ht (launch k s a b)
  rw [(launch_data hk hs a b).1, (launch_data hk hs a b).2] at h
  exact h

theorem scaled_reverse : scaled k t s = (scaled k s t).adj := by
  have h (a b : ℝ) :
      y (launch k t a b) s = (scaled k s t).d*a - (scaled k s t).b*b ∧
      v (launch k t a b) s = (scaled k s t).a*b - (scaled k s t).c*a := by
    have e := area_preserved (launch k t a b) (launch k s 0 1) ht hs
    have d := area_preserved (launch k s 1 0) (launch k t a b) ht hs
    rw [(launch_data hk ht a b).1, (launch_data hk ht a b).2,
      (launch_data hk hs 0 1).1, (launch_data hk hs 0 1).2] at e
    rw [(launch_data hk ht a b).1, (launch_data hk ht a b).2,
      (launch_data hk hs 1 0).1, (launch_data hk hs 1 0).2] at d
    simp only [scaled]
    constructor
    · linear_combination e
    · linear_combination d
  unfold scaled
  rw [(h 1 0).1, (h 1 0).2, (h 0 1).1, (h 0 1).2]
  simp [Step.adj, scaled]

#print axioms Step.action
#print axioms Step.beta_sq
#print axioms Step.canonical_relation
#print axioms Step.beta_energy
#print axioms Step.adj_beta_sq
#print axioms Step.beta_real
#print axioms Step.beta_imag
#print axioms scaled_det
#print axioms scaled_action
#print axioms scaled_transfer
#print axioms scaled_reverse

end ADM.Gowdy.UV
