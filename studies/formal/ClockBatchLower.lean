import Formal.ClockBatchReassemble

/-!
If the column space is stable on every subset of at
most n basis labels, a detector forbidden to report one
sign also cannot report the other on n preparations.
Every list of finite real delays is allowed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Batch
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates BinarySign EnergyShell Selection Witness
open scoped ComplexConjugate ComplexOrder
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {F H : Z → ℝ} {ρ σ : Mat Z} {T : Operator Z} {M : Operator (I → Z)}
variable {p q : I → Z → ℂ} {d : Z → ℂ} {S R : Finset Z} {v w : Z → ℂ}
variable {i j : Z} {s t : ℝ} {f : Bool}

variable {s₀ : I → ℝ} {e : Bool}

theorem replace (h : Stable F ρ S) (s₀ : I → ℝ) (v : I → Z → ℂ) (f e : Bool) :
    ∃ w, ∀ d, cut S (emit (schedule F s₀ f d) (columns ρ w)) =
      cut S (emit (schedule F s₀ e d) (columns ρ v)) := by
  let u := fun (k : I) (a : ℝ) =>
    ToneRead.spin (a * ToneRead.signed e (s₀ k) - a * ToneRead.signed f (s₀ k))
  choose w a using fun k => h (u k) (v k)
  refine ⟨w,fun d => ?_⟩
  funext x
  rw [cut,cut]
  split
  next g =>
    simp only [emit,phase,tensor,← prod_mul_distrib]
    apply prod_congr rfl
    intro k _
    have p : ToneRead.spin (F (x k) * ToneRead.signed f (s₀ k)) * u k (F (x k)) =
        ToneRead.spin (F (x k) * ToneRead.signed e (s₀ k)) := by
      rw [show u k (F (x k)) = _ from rfl,← ToneRead.add]
      congr 1;ring
    simp only [schedule,columns,a k _ (inside.mp g k)]
    rw [mul_assoc,← mul_assoc (ToneRead.spin _) (u k _),p,mul_assoc]
  rfl

theorem transfer (h : Pattern M F ρ s₀ f) (g : ¬Enough F ρ (Fintype.card I)) (e : Bool) :
    Pattern M F ρ s₀ e := by
  intro d p v
  apply assembly
  intro S r
  have k : Stable F ρ S := by
    by_contra a
    exact g ⟨S,r,a⟩
  obtain ⟨w,u⟩ := replace k s₀ v f e
  rw [← u d]
  exact projected h p S w

theorem no_report (h : State ρ) (a : Effect M)
    (g : ¬Enough F ρ (Fintype.card I))
    (b : ∀ d, UnitPhases d → chance M F ρ s₀ d f = 0) (e : Bool) :
    ∀ d, UnitPhases d → chance M F ρ s₀ d e = 0 :=
  (excluded h a).mpr (transfer ((excluded h a).mp b) g e)

theorem lower (h : State ρ) (a : Effect M)
    (b : ∀ d, UnitPhases d → chance M F ρ s₀ d (!f) = 0)
    (p : UnitPhases d) (u : 0 < chance M F ρ s₀ d f) :
    Enough F ρ (Fintype.card I) := by
  by_contra g
  exact u.ne' (no_report h a g b f _ p)

end ClockNetwork.Batch
