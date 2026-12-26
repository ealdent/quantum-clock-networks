import Formal.ClockInterveneReleaseMeters

/-! Share a coherent label between a controlled link and a hidden register. Only the phase at one grid increment must reside outside. All integer multiples then give the same clock data. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Bridge
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
variable (H : A → ℝ) (R : Z → ℝ) (f : ℝ → Z)

/-- The controlled link is allowed to have degenerate energies. The
negative of the representative energy is carried outside both controls. -/
def link (x : Set.range H) := R (f x.val) - x.val
def combined := sumLaw (link H R f) (fun i => -R i)

def split : Encoding H (combined H R f) where
  atLevel i := (⟨_,i,rfl⟩, f (H i))
  fixed i := by simp only [combined,sumLaw,link]; ring
  same i j h := Prod.ext (Subtype.ext h) (congrArg f h)

def compatible (t : ℝ) (ρ : Table A) :=
  ∀ i j, ρ i j ≠ 0 → Pulse.wave (t * R (f (H i))) = Pulse.wave (t * H i)

theorem dormant {ρ : Table A} {t : ℝ} (g : compatible H R f t ρ)
    {i j : A} (a : ρ i j ≠ 0) (n : ℕ) :
    Pulse.wave (t*n*link H R f ((split H R f).atLevel i).1) = 1 := by
  have e : t*n*link H R f ((split H R f).atLevel i).1 =
      (n:ℝ) * (t * R (f (H i)) - t * H i) := by
    simp only [link,split]
    ring
  rw [e,raised,← ratio,g i j a,Pulse.wave_unit,one_pow]

/-- Only X, the left link, needs nontrivial energy here. Its control
still acts on the full link, including levels with a hidden label. -/
def switched (P Q : A → ℝ) (E : X → ℝ) (t : ℝ)
    (r : Table (A × X × Z)) (q : Question m) :=
  drive (fun x : A × X × Z => P x.1 + E x.2.1) (fun x => Q x.1) t q r

variable (P Q : A → ℝ)

theorem factor (E : X → ℝ) (t : ℝ) (q : Question m) (x : A × X × Z) :
    Pulse.wave (phase (fun y : A × X × Z => P y.1 + E y.2.1)
      (fun y => Q y.1) t q x) =
      Pulse.wave (phase P Q t q x.1) * Pulse.wave (t*q.1.val*E x.2.1) := by
  rw [← Pulse.wave_add]
  unfold phase
  congr 1
  ring

theorem rotation {ρ : Table A} (s : Positive ρ) {t : ℝ} (g : compatible H R f t ρ)
    (q : Question m) :
    switched P Q (link H R f) t ((split H R f).start ρ) q =
    (split H R f).start (drive P Q t q ρ) := by
  funext i j
  simp only [switched,drive,Pulse.kick,Function.comp_apply,Encoding.start]
  by_cases u : i.2 = (split H R f).atLevel i.1 ∧ j.2 = (split H R f).atLevel j.1
  · rw [if_pos u,if_pos u]
    by_cases v : ρ i.1 j.1 = 0
    · rw [v,mul_zero,mul_zero]
    have w : ρ j.1 i.1 ≠ 0 := by
      intro h
      exact v ((entry_symm s _ _).trans (by rw [h,map_zero]))
    rw [factor P Q,factor P Q,u.1,u.2,dormant _ _ _ g v,dormant _ _ _ g w,mul_one,mul_one]
  rw [if_neg u,if_neg u,mul_zero]
end Bridge
end Decision

end ClockNetwork.Intervene.Visibility
