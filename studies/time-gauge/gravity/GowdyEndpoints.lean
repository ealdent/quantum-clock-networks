import GowdyPhaseUnique

/-! # Three scaled probes determine both unequal endpoint areas

The auxiliary preparations shear the momentum at one selected frequency
by plus or minus its position. At each frequency we compare the same
bounded test in the three preparations. The input is a family of
probabilities, not a single draw. -/
noncomputable section
namespace ADM.Gowdy.Endpoints
open UV
set_option maxHeartbeats 1200000

def power (M : Step) (l : ℝ) := M.b^2+(M.a+l*M.b)^2
def response (M : Step) (l : ℝ) := (1+Real.exp (-(power M l)/4))/2

theorem power_eq {M N : Step} {l : ℝ} (h : response M l = response N l) :
    power M l = power N l := by
  unfold response at h
  have he : Real.exp (-(power M l)/4) = Real.exp (-(power N l)/4) := by linarith
  linarith [Real.exp_injective he]

theorem row_eq {M N : Step}
    (h₀ : response M 0 = response N 0) (h₁ : response M 1 = response N 1)
    (h₂ : response M (-1) = response N (-1)) :
    ((M.a:ℂ)-Complex.I*M.b)^2 = ((N.a:ℂ)-Complex.I*N.b)^2 := by
  have h := power_eq h₀
  have g := power_eq h₁
  have f := power_eq h₂
  unfold power at h g f
  apply Complex.ext <;> simp [sq] <;> linarith

variable {s t r u : ℝ}

theorem reciprocal {x y : ℝ} (he : 1/x = 1/y) : x = y := by simpa only [one_div,inv_inj] using he

theorem arithmetic (h₁ : delay s t = delay r u)
    (h₂ : Signal.A s - Signal.A t = Signal.A r - Signal.A u) :
    (s = r ∧ t = u) ∨ (s = t ∧ r = u) := by
  have h : 1/s-1/t = 1/r-1/u := by unfold delay at h₁; linarith
  have ha (v : ℝ) : Signal.A v = (1/v)^2/8 := by
    unfold Signal.A; ring
  simp only [ha] at h₂
  have hh : (1/s-1/t)*(1/s+1/t) = (1/r-1/u)*(1/r+1/u) := by linarith
  rw [← h] at hh
  by_cases hz : 1/s-1/t = 0
  · exact Or.inr ⟨reciprocal (sub_eq_zero.mp hz),reciprocal (sub_eq_zero.mp (h.symm.trans hz))⟩
  · have hv := mul_left_cancel₀ hz hh
    exact Or.inl ⟨reciprocal (by linarith),reciprocal (by linarith)⟩

def Agrees (s t r u : ℝ) : Prop :=
  ∀ i, ∀ l ∈ ({-1,0,1} : Finset ℝ), response (scaled (freq i) s t) l =
    response (scaled (freq i) r u) l

theorem same_area (hs : 0 < s) (n : ℕ) (l : ℝ) :
    response (scaled (freq n) s s) l = (1+Real.exp (-1/4))/2 := by
  simp [response,power,scaled,(launch_data (freq_pos n) hs 1 0).1,
    (launch_data (freq_pos n) hs 0 1).1]

theorem identify (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u) :
    Agrees s t r u ↔ (s = r ∧ t = u) ∨ (s = t ∧ r = u) := by
  constructor
  · intro h
    have he (n : ℕ) : q (freq n) s t ^ 2 = q (freq n) r u ^ 2 :=
      row_eq (h n 0 (by simp)) (h n 1 (by simp)) (h n (-1) (by simp))
    exact arithmetic (delay_unique hs ht hr hu he) (offset_unique hs ht hr hu he)
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) i l _
    · rfl
    · rw [same_area hs,same_area hr]

#print axioms row_eq
#print axioms arithmetic
#print axioms identify
end ADM.Gowdy.Endpoints
