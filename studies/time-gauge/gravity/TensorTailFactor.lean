import TensorTailGrowth
import HJDirectional
import ExpandingExponential

/-! # Reinstating the leading phase

A smooth multiplier common to all orders contributes only its value at
the background. Every polynomial multiplication phase in the actual
Taylor calculus meets the differentiability requirement. -/
noncomputable section
namespace ADM.Quantum.Response.Order.TensorSeries
open TorusSpace Wheeler HJ Gradient Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1100000

open HJ.Oscillation (directional directional_deriv directional_eq)

/-- Only the derivatives used by the mixed test are required. -/
structure Multiplier (G : Q → ℂ) : Prop where
  first : ∀ v z, HasDerivAt (fun t => G (HJ.line z v t)) (firstAt G v z) 0
  mixed : ∀ v w, DifferentiableAt ℝ (fun t => firstAt G w (HJ.line background v t)) 0

namespace Multiplier
variable {G : Q → ℂ}

theorem wave (p : Wave) : Multiplier p.val where
  first v z := by rw [←directional_eq]; exact directional_deriv v p z
  mixed v w := by
    rw [←directional_eq]
    exact (directional_deriv v (directional w p) background).differentiableAt

theorem cexp (h : Multiplier G) : Multiplier (fun z => Complex.exp (G z)) := by
  have eq (v) : firstAt (fun z => Complex.exp (G z)) v =
      fun z => Complex.exp (G z) * firstAt G v z := by
    funext z
    simpa only [HJ.line_zero] using (h.first v z).cexp.deriv
  constructor
  · intro v z
    rw [eq]
    simpa only [HJ.line_zero] using (h.first v z).cexp
  · intro v w
    rw [eq]
    exact (h.first v background).differentiableAt.cexp.mul (h.mixed v w)

theorem phase (P : Taylor.Phase) : Multiplier (fun z => Complex.exp (P.value z)) := by
  have e : P.value = (P.op seed).val := by
    funext z
    rw [P.mult,seed_apply,mul_one]
  rw [e]
  exact (wave _).cexp

theorem jet {p : Q → ℂ} {v w : Fields J} {d : ℂ} (h : Multiplier G)
    (hp : HJ.Jet p v w 0 d) :
    HJ.Jet (fun z => G z * p z) v w 0 (G background * d) := by
  refine HJ.Jet.mkOf (fun z => firstAt G w z * p z + G z * firstAt p w z)
    (by rw [hp.value,mul_zero]) ?_ ?_ ?_ ?_
  · intro z
    simpa only [HJ.line_zero] using (h.first w z).mul (hp.first z)
  · simp only [hp.value,hp.critical,mul_zero,zero_add]
  · simpa only [HJ.line_zero,hp.value,mul_zero,add_zero] using
      (h.first v background).mul hp.along
  · simpa only [HJ.line_zero,hp.value,hp.critical,mul_zero,zero_add,add_zero] using
      (((h.mixed v w).hasDerivAt.mul hp.along).add ((h.first v background).mul hp.second))

end Multiplier

namespace Matches
variable {c x : ℝ} {F : ℕ → Q → ℂ} {G : Q → ℂ}

theorem multiplied (hF : Matches c F) (hG : Multiplier G)
    {v w : Tensor R} (hv : Sym v) (hw : Sym w) (n : ℕ) :
    secondAt (fun z => G z * F (n+1) z) (pack (v,0)) (pack (w,0)) =
      G background * secondAt (F (n+1)) (pack (v,0)) (pack (w,0)) := by
  have e : ∀ z, phi z = 0 → G z * F (n+1) z = G z * (packet c (n+1)).val z :=
    fun z hz => congrArg (G z * ·) (hF _ z hz)
  rw [secondAt_congr (f := fun z => G z * F (n+1) z)
    (g := fun z => G z * (packet c (n+1)).val z) e hv hw,secondAt_congr (hF _) hv hw]
  have h := packet_jet c (pack (v,0)) (pack (w,0)) n
  rw [(hG.jet h).second_value,h.second_value]

theorem multiplied_high (hF : Matches c F) (hc : c ≠ 0) (hx : 0 < x)
    (hG : Multiplier G) (hne : G background ≠ 0) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      linearShifts.mkQ (polarizedMode k a b) ≠ 0 ∧
      ¬ Tendsto (fun j : ℕ => (x:ℂ)^(2*j+1) * secondAt (fun z => G z * F (2*j+1) z)
        (polarizedMode k a b) (polarizedMode k a b)) atTop (𝓝 0) := by
  filter_upwards [hF.high_modes hc hx] with k hk
  refine ⟨hk.1,fun a b hab => ⟨(hk.2 a b hab).1,?_⟩⟩
  intro h
  apply (hk.2 a b hab).2
  have d := h.div_const (G background)
  rw [zero_div] at d
  refine d.congr' (Eventually.of_forall fun j => ?_)
  change (x:ℂ)^(2*j+1) * secondAt (fun z => G z * F (2*j+1) z)
    (pack (polarization k a b,0)) (pack (polarization k a b,0)) / G background = _
  rw [hF.multiplied hG (polarization_sym k a b) (polarization_sym k a b),
    mul_left_comm,mul_div_cancel_left₀ _ hne]
  rfl

theorem original_high (hF : Matches c F) (hc : c ≠ 0) (hx : 0 < x) (a m : ℝ) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ ∀ u v : ℝ, u ≠ 0 ∨ v ≠ 0 →
      linearShifts.mkQ (polarizedMode k u v) ≠ 0 ∧
      ¬ Tendsto (fun j : ℕ => (x:ℂ)^(2*j+1) * secondAt
        (fun z => Complex.exp ((Taylor.phase c a m).value z) * F (2*j+1) z)
        (polarizedMode k u v) (polarizedMode k u v)) atTop (𝓝 0) :=
  hF.multiplied_high hc hx (Multiplier.phase _) (Complex.exp_ne_zero _)

#print axioms Multiplier.phase
#print axioms Multiplier.jet
#print axioms multiplied
#print axioms multiplied_high
#print axioms original_high
end Matches
end ADM.Quantum.Response.Order.TensorSeries
