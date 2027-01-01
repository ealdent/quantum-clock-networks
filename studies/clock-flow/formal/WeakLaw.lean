import ClockFlow.IntervalPrice
import Mathlib.Topology.ContinuousMap.Polynomial -- share the continuous-map congruence lemma

/-! The deficit controls every weighted derivative test. At equality
it determines the entire interior functional on continuous tests. -/
noncomputable section
namespace ClockFlow.Interval
open Real
variable {s r a b : ℝ} {h k : Field}

def timesD (s r : ℝ) (h k : Field) := s • (mode s r*h)+partner s r*k

theorem product_jet (s r : ℝ) (p : Jet h k) :
    Jet (partner s r*h) (timesD s r h k) := by
  intro x
  convert (partner_jet s r x).mul (p x) using 1
  simp [timesD,mul_assoc]

def densityFactor (s a : ℝ) := a*(1-a)*s*sinh s/cosh s

theorem right_flux (sat : shortfall s a b = 0) (p : r = optimalCenter s a) :
    b*(sinh s+r*cosh s)*(cosh s+r*sinh s) = -a*r := by
  rw [p,optimalCenter]
  have z := cosh_pos s
  have d : sinh s+(-(1-a)*sinh s/cosh s)*cosh s = a*sinh s := by
    rw [div_mul_cancel₀ _ z.ne']
    ring
  rw [d]
  unfold shortfall at sat
  field_simp
  linear_combination -(a*sinh s)*sat + a*b*(1-a)*sinh s*cosh_sq s

namespace Reading
variable (L : Reading a b)

def residual (s r : ℝ) (h k : Field) :=
  L.ν (partner s r * partner s r * k) -
    s*(a*r*h 0+b*(sinh s+r*cosh s)*(cosh s+r*sinh s)*h 1)

theorem mixed_test (p : L.mean (mode s r) = 0) (h k : Field) :
    L.mixed s (mode s r) (s • partner s r) (partner s r*h) (timesD s r h k) =
    s*L.residual s r h k := by
  have d : (s • partner s r)*(timesD s r h k) =
      (s^2) • (mode s r*(partner s r*h))+s • (partner s r*partner s r*k) := by
    ext x
    simp [timesD]
    ring
  have e : L.mean (mode s r*(partner s r*h)) =
      L.ν (mode s r*(partner s r*h)) + a*r*h 0+
      b*(sinh s+r*cosh s)*(cosh s+r*sinh s)*h 1 := by
    simp [mean,mode,partner,sh,ch]
    ring
  rw [mixed,p,zero_mul,sub_zero,d,e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,residual]
  ring

theorem weak_error (hs : 0 < s) (p : L.Gap s) (e : Jet h k) :
    (L.residual s (L.center s) h k)^2 ≤ reserve s a b (L.center s) *
      L.form s (partner s (L.center s)*h) (timesD s (L.center s) h k) := by
  have q := L.dual p (mode_jet s (L.center s)) (product_jet s (L.center s) e)
  rw [L.mixed_test (L.centered s),mul_pow,L.test_energy (L.centered s),mul_assoc (s^2)] at q
  exact le_of_mul_le_mul_left q (sq_pos_of_pos hs)

theorem weak_law (hs : 0 < s) (p : L.Gap s) (sat : shortfall s a b = 0) (e : Jet h k) :
    let R := partner s (optimalCenter s a)
    L.ν (R*R*k) = densityFactor s a * (h 1-h 0) := by
  obtain ⟨q,z⟩ := L.equilibrium hs p sat
  have t := L.weak_error hs p e
  rw [z,zero_mul] at t
  have y := sq_eq_zero_iff.mp (le_antisymm t (sq_nonneg _))
  rw [residual,right_flux sat q,sub_eq_zero,q] at y
  dsimp only
  rw [y,densityFactor,optimalCenter]
  ring

end Reading
end ClockFlow.Interval
