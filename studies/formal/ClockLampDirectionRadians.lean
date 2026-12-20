import Formal.ClockLampDirectionBins

/-!
Transfer the integer bins to the true real angles at the
chosen sampling step. Subtracting complete turns makes
the representatives lie strictly inside one period.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDirection
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}

def angle (e : Edge) := (five e.2-five e.1)*(864/125) - (turns e:ℝ)*(2*Real.pi)

theorem roundoff (e : Edge) (p : e ∈ lines) :
    |(mesh:ℝ)*angle e-residue e| < 2000 := by
  obtain ⟨l,r,_⟩ := margins e p
  have v : |(turns e:ℝ)| ≤ 6 := by
    rw [abs_le]
    exact_mod_cast And.intro l r
  have w := abs_lt.mp (show |(turns e:ℝ)*((mesh:ℝ)*(2*Real.pi)-circle)| < 6*126 by
    rw [abs_mul]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos v circle_bounds (abs_nonneg _) (by norm_num))
  have x := coarse_bounds e.1
  have y := coarse_bounds e.2
  rw [abs_lt]
  unfold angle residue multiple mesh
  unfold mesh at w
  push_cast at w ⊢
  constructor <;> linarith only [x,y,w]

theorem precise (e : Edge) (p : e ∈ lines) :
    (bin e:ℝ) < 10*angle e ∧ 10*angle e < (bin e:ℝ)+1 := by
  obtain ⟨_,_,_,_,l,r⟩ := margins e p
  have x : (bin e:ℝ)*(125*10^14)+2000 < residue e := by exact_mod_cast l
  have y : (residue e:ℝ)+2000 < ((bin e:ℝ)+1)*(125*10^14) := by exact_mod_cast r
  have v := abs_lt.mp (roundoff e p)
  unfold mesh at v
  push_cast at v
  constructor <;> linarith only [x,y,v]

theorem radian (e : Edge) (p : e ∈ lines) : 0 < angle e ∧ angle e < 2*Real.pi := by
  obtain ⟨_,_,l,r,_⟩ := margins e p
  have v : 0 ≤ (bin e:ℝ) := by exact_mod_cast l
  have b : (bin e:ℝ)+1 ≤ 60 := by exact_mod_cast Int.add_one_le_of_lt r
  constructor <;> linarith only [v,b,precise e p,Real.pi_gt_three]

theorem angle_injective : Set.InjOn angle lines := by
  intro i g j v f
  apply different g v
  rcases lt_trichotomy (bin i) (bin j) with l|l|l
  · have b : (bin i:ℝ)+1 ≤ bin j := by exact_mod_cast Int.add_one_le_of_lt l
    linarith only [b,f,precise i g,precise j v]
  · exact l
  have b : (bin j:ℝ)+1 ≤ bin i := by exact_mod_cast Int.add_one_le_of_lt l
  linarith only [b,f,precise i g,precise j v]

end ClockNetwork.LampDirection
