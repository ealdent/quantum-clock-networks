import Formal.ClockDualToneAngles

/-!
For a reduced positive fraction p/q, the obstruction to
simultaneous reflection is the phase qβ modulo π, shared
between the two errors with weights p and q.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DualTone
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {x r β t v s ε : ℝ} {k : ℤ} {p q : ℕ}

def radius (p q : ℕ) (β : ℝ) := angle (q*β) / ((p:ℝ)+q)
def miss (r β x : ℝ) := max (angle x) (angle (r*x+β))

theorem miss_range (r β x : ℝ) : miss r β x ∈ Set.Icc 0 (π/2) :=
  ⟨(angle_range x).1.trans (le_max_left ..),max_le (angle_range x).2 (angle_range _).2⟩

theorem lower (x β : ℝ) (p : ℕ) (d : 0 < q) :
    radius p q β ≤ miss ((p:ℝ)/q) β x := by
  let y := (p:ℝ)/q*x+β
  let n := (q:ℤ)*step y - p*step x
  have e : q*β - n*π = q*error y - p*error x := by
    have h : (q:ℝ)*y = p*x+q*β := by
      unfold y
      field_simp
    unfold error n
    push_cast
    linear_combination -h
  apply (div_le_iff₀ (by positivity : 0 < (p:ℝ)+q)).mpr
  apply (nearest _ n).trans
  rw [e]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  have a : angle x ≤ miss ((p:ℝ)/q) β x := le_max_left _ _
  have b : angle y ≤ miss ((p:ℝ)/q) β x := le_max_right _ _
  exact (add_le_add (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg q))
    (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg p))).trans_eq (by ring)

theorem solve (h : p.Coprime q) (n : ℤ) :
    ∃ k l : ℤ, (q:ℝ)*l-p*k = n := by
  obtain ⟨a,b,e⟩ := h.isCoprime
  refine ⟨-n*a,n*b,?_⟩
  have w : (q:ℤ)*(n*b)-p*(-n*a) = n := by linear_combination n*e
  exact_mod_cast w

theorem attain (β : ℝ) (h : p.Coprime q) (d : 0 < q) :
    ∃ x, miss ((p:ℝ)/q) β x = radius p q β := by
  obtain ⟨k,l,w⟩ := solve h (step (q*β))
  let y := error (q*β)/((p:ℝ)+q)
  let x := k*π-y
  have b : |y| = radius p q β := by
    rw [radius,angle,← abs_of_pos (show (0:ℝ) < p+q by positivity),← abs_div]
  refine ⟨x,le_antisymm (max_le ?_ ?_) (lower _ _ _ d)⟩
  · exact (nearest x k).trans_eq (by rw [show x-k*π = -y by unfold x; ring,abs_neg,b])
  have e : (p:ℝ)/q*x+β-l*π = y := by
    apply mul_left_cancel₀ (by positivity : (q:ℝ) ≠ 0)
    have z : ((p:ℝ)+q)*y = q*β-step (q*β)*π := mul_div_cancel₀ _ (by positivity)
    rw [mul_sub,mul_add,mul_div_assoc',← mul_assoc _ _ x,mul_div_cancel₀ _ (by positivity)]
    unfold x
    linear_combination -(π*w) - z
  exact (nearest _ l).trans_eq (by rw [e,b])

theorem radius_range (p : ℕ) (d : 0 < q) (β : ℝ) :
    radius p q β ∈ Set.Icc 0 (π/2) :=
  ⟨div_nonneg (angle_range _).1 (by positivity),
    (lower 0 _ _ d).trans (miss_range ..).2⟩

end ClockNetwork.DualTone
