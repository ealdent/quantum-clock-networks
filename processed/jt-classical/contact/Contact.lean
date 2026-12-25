import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/- Material response in dimensionless sheet units. The two arguments
   of G cannot be positive simultaneously. No external parameter. -/
noncomputable section
namespace Contact

def clamp (x : ℝ) := if x ≤ 0 then 0 else if x ≤ 1 then x else 1
def G (x : ℝ) := if x ≤ 0 then 0 else if x ≤ 1 then x^2/2 else x-1/2
def V (x s : ℝ) := s^2/2 - x*s

theorem stop (x : ℝ) : 0 ≤ clamp x ∧ clamp x ≤ 1 ∧
    V x (clamp x) = -G x := by
  unfold clamp V G
  split
  · norm_num
  · split
    · exact ⟨by linarith,by linarith,by ring⟩
    · exact ⟨by norm_num,by norm_num,by ring⟩

theorem strong (x s : ℝ) (l : 0 ≤ s) (u : s ≤ 1) :
    (s-clamp x)^2/2 ≤ V x s + G x := by
  unfold clamp V G
  split
  · next hx => nlinarith
  · split
    · linarith
    · next hx => nlinarith

theorem exclusive (h q w : ℝ) (a : 0 ≤ q) (b : 0 ≤ w) :
    clamp (h-q)*clamp (-h-w) = 0 ∧
    (G (h-q)=0 ∨ G (-h-w)=0) := by
  by_cases e : h-q ≤ 0
  · simp [G,clamp,e]
  · have f : -h-w ≤ 0 := by linarith
    simp [G,clamp,f]

def energy (h q w : ℝ) := h-1/2-G (h-q)-G (-h-w)
def cost (h q w x y : ℝ) := h-1/2 + V (h-q) x + V (-h-w) y

theorem realized (h q w : ℝ) :
    cost h q w (clamp (h-q)) (clamp (-h-w)) = energy h q w := by
  unfold cost energy
  rw [(stop _).2.2,(stop _).2.2]
  ring

theorem minimum (h q w x y : ℝ) (xl : 0 ≤ x) (xu : x ≤ 1)
    (yl : 0 ≤ y) (yu : y ≤ 1) :
    energy h q w + ((x-clamp (h-q))^2 + (y-clamp (-h-w))^2)/2 ≤
    cost h q w x y := by
  unfold energy cost
  linarith [strong (h-q) x xl xu,strong (-h-w) y yl yu]

theorem monotone (x y : ℝ) (h : x ≤ y) : G x ≤ G y ∧ G y - G x ≤ y-x := by
  have h1 := strong y (clamp x) (stop x).1 (stop x).2.1
  have h2 := strong x (clamp y) (stop y).1 (stop y).2.1
  have h3 := (stop x).2.2
  have h4 := (stop y).2.2
  unfold V at *
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (stop x).1, sq_nonneg (clamp x-clamp y)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (stop y).2.1),
      sq_nonneg (clamp y-clamp x)]

theorem response (h k q w : ℝ) (hk : h ≤ k) :
    energy h q w ≤ energy k q w ∧ energy k q w - energy h q w ≤ 2*(k-h) := by
  have a := monotone (h-q) (k-q) (by linarith)
  have b := monotone (-k-w) (-h-w) (by linarith)
  unfold energy
  constructor <;> linarith

theorem free (h q w : ℝ) (a : 5 ≤ h) (b : q ≤ 4) (c : 1 ≤ w) :
    energy h q w = q := by
  have f : 1 ≤ h-q := by linarith
  have g : -h-w ≤ 0 := by linarith
  unfold energy G
  rw [if_neg (show ¬ h-q ≤ 0 by linarith),if_pos g]
  split <;> nlinarith

theorem locked (h q w : ℝ) (a : h ≤ 1) (b : 1 ≤ q) :
    energy h q w = h-1/2-G (-h-w) := by
  have f : h-q ≤ 0 := by linarith
  simp [energy,G,f]

theorem splitGap (h q w : ℝ) (a : h ≤ -5) (b : 1 ≤ q) (c : w ≤ 4) :
    energy h q w = 2*h+w := by
  rw [locked _ _ _ (by linarith) b]
  unfold G
  rw [if_neg (show ¬ -h-w ≤ 0 by linarith)]
  split <;> nlinarith

theorem bounds (h q w : ℝ) (hl : -100 ≤ h) (hu : h ≤ 100)
    (ql : 1 ≤ q) (qu : q ≤ 4) (wl : 1 ≤ w) (wu : w ≤ 4) :
    -199 ≤ energy h q w ∧ energy h q w ≤ 4 := by
  have l := (response _ _ q w hl).1
  have u := (response _ _ q w hu).1
  rw [splitGap _ _ _ (by norm_num) ql wu] at l
  rw [free 100 _ _ (by norm_num) qu wl] at u
  constructor <;> linarith

/-- The memory gap in source units divided by its original gap. -/
def weight (h : ℝ) := (G (h-1)-G (h-4))/3

theorem gap (h w : ℝ) :
    energy h 4 w - energy h 1 w = 3*weight h ∧ 0 ≤ weight h ∧ weight h ≤ 1 := by
  have m := monotone (h-4) (h-1) (by linarith)
  unfold energy weight
  exact ⟨by ring,by linarith,by linarith⟩

def drive (u : ℝ) := 100*(7-u^2)/(7+u^2)
theorem contacts (u : ℝ) (hu : 0 ≤ u) :
    -100 ≤ drive u ∧ drive u ≤ 100 ∧
    (u ≤ 5/2 → 5 ≤ drive u) ∧ (2.62 ≤ u → drive u ≤ 1) ∧
    (2.79 ≤ u → drive u ≤ -5) := by
  have hp : 0 < 7+u^2 := by positivity
  unfold drive
  simp only [le_div_iff₀ hp,div_le_iff₀ hp]
  refine ⟨?_,?_,?_,?_,?_⟩
  · nlinarith
  · nlinarith
  all_goals intro h; nlinarith

/-- Bound -u times the strain derivative and hence the pressure correction. -/
theorem strain (u : ℝ) :
    0 ≤ 2800*u^2/(7+u^2)^2 ∧ 2800*u^2/(7+u^2)^2 ≤ 100 := by
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (u^2-7)]

/-- Dimensionless coefficient j and pressure numerator j+u dj/du.
    Average response e, average slope t. Up to six pairs. -/
theorem stress (n e t k d : ℝ) (nl : 1 ≤ n) (nu : n ≤ 6)
    (el : -199 ≤ e) (eu : e ≤ 4) (tl : 0 ≤ t) (tu : t ≤ 2)
    (kl : 0 ≤ k) (ku : k ≤ 100) (dl : 0 ≤ d) (du : d ≤ 0.0586) :
    let j := 0.001+d+n*(e-2.5)/3000000
    let p := j-n*t*k/3000000
    0 < p ∧ p ≤ j ∧ 0.00059 < j ∧ j < 0.06 := by
  have a : 0 ≤ t*k := mul_nonneg tl kl
  have b : t*k ≤ 2*100 := mul_le_mul tu ku kl (by norm_num)
  have l : -201.5*6 ≤ (e-2.5)*n := by
    nlinarith [mul_nonneg (show 0 ≤ e+199 by linarith) (show 0 ≤ n by linarith)]
  have f : n*(e-2.5) ≤ 6*1.5 := by
    nlinarith [mul_nonneg (show 0 ≤ 4-e by linarith) (show 0 ≤ n by linarith)]
  have z := mul_nonneg (show 0 ≤ n by linarith) a
  have y := mul_le_mul nu b a (by norm_num)
  dsimp
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

#print axioms stop
#print axioms strong
#print axioms exclusive
#print axioms realized
#print axioms minimum
#print axioms monotone
#print axioms response
#print axioms free
#print axioms locked
#print axioms splitGap
#print axioms bounds
#print axioms gap
#print axioms contacts
#print axioms strain
#print axioms stress
end Contact
