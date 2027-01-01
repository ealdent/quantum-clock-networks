import HorizontalGaugeSyntax

/-! # Numerator and denominator use only the invariant measurements -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic

def top (r : ℕ) (x v : V) (j : ℕ) (_U B : Data) : ℝ :=
  stat (fun n => tape r B n x v) j

def bottom (r : ℕ) (x v : V) (j : ℕ) (U B : Data) : ℝ :=
  ((1:ℝ)/2)^j + top r x v j U B + 8*(B x)^2 * stat (fun n => tape r U n x v) j

theorem bottom_pos (r : ℕ) (x v : V) (j : ℕ) (U B : Data) : 0 < bottom r x v j U B := by
  have h1 := stat_nonneg (fun n => tape r U n x v) j
  have h2 := stat_nonneg (fun n => tape r B n x v) j
  unfold bottom top
  positivity

theorem invariant_U (r : ℕ) (x v : V) (n : ℕ) :
    Built x (fun U _ => tape r U n x v) := by
  have he (U : Data) : tape r (U - (fun _ => U x)) n x v = tape r U n x v := by
    rw [tape_sub,tape_const,sub_zero]
  rw [show (fun U _B : Data => tape r U n x v) = (fun U _B : Data =>
    tape r (U - (fun _ => U x)) n x v) by funext U B; exact (he U).symm]
  unfold tape
  apply Built.mul (Built.number _)
  apply Built.sum
  intro i
  exact Built.mul (Built.number _) (Built.delta _)

theorem invariant_B (r : ℕ) (x v : V) (n : ℕ) :
    Built x (fun _ B => tape r B n x v) := by
  unfold tape
  apply Built.mul (Built.number _)
  apply Built.sum
  intro i
  exact Built.mul (Built.number _) (Built.base _)

theorem invariant_top (r : ℕ) (x v : V) (j : ℕ) :
    Built x (top r x v j) := by
  unfold top stat avg
  apply Built.mul (Built.number _)
  apply Built.sum
  intro n
  exact (invariant_B r x v n).pow 2

theorem invariant_bottom (r : ℕ) (x v : V) (j : ℕ) :
    Built x (bottom r x v j) := by
  have h : Built x (fun U _ => stat (fun n => tape r U n x v) j) := by
    unfold stat avg
    apply Built.mul (Built.number _)
    apply Built.sum
    intro n
    exact (invariant_U r x v n).pow 2
  exact ((Built.number _).add (invariant_top r x v j)).add
    (((Built.number 8).mul ((Built.base x).pow 2)).mul h)

theorem output_eq (r : ℕ) (x v : V) (j : ℕ) (U B : Data) :
    output r x v j U B = top r x v j U B / bottom r x v j U B := rfl

theorem output_bound (r : ℕ) (x v : V) (j : ℕ) (U B : Data) :
    0 ≤ output r x v j U B ∧ output r x v j U B ≤ 1 :=
  prediction_bound _ _ _ _

variable {Ω : Type} [MeasurableSpace Ω]

theorem output_measurable {U B : Ω → Data} (hu : ∀ y, Measurable (fun z => U z y))
    (hb : ∀ y, Measurable (fun z => B z y)) (r : ℕ) (x v : V) (j : ℕ) :
    Measurable (fun z => output r x v j (U z) (B z)) := by
  obtain ⟨p,hp⟩ := invariant_top r x v j
  obtain ⟨q,hq⟩ := invariant_bottom r x v j
  simp_rw [output_eq,←hp,←hq]
  exact (p.measurable x hu hb).div (q.measurable x hu hb)

theorem output_limit {U B : Data} {A D : ℕ → Data}
    (hu : ∀ y, Tendsto (fun n => A n y) atTop (𝓝 (U y)))
    (hb : ∀ y, Tendsto (fun n => D n y) atTop (𝓝 (B y)))
    (r : ℕ) (x v : V) (j : ℕ) :
    Tendsto (fun n => output r x v j (A n) (D n)) atTop (𝓝 (output r x v j U B)) := by
  obtain ⟨p,hp⟩ := invariant_top r x v j
  obtain ⟨q,hq⟩ := invariant_bottom r x v j
  simp_rw [output_eq,←hp,←hq]
  exact (p.limit x hu hb).div (q.limit x hu hb) (by rw [hq]; exact (bottom_pos _ _ _ _ _ _).ne')

#print axioms invariant_top
#print axioms invariant_bottom
#print axioms output_measurable
#print axioms output_limit
end Kinetic
end ADM.MovingGauge.Horizontal
