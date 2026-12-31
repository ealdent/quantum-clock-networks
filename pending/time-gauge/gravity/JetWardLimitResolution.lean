import JetWardLimitTransport

/-! # Regulated commutator and fixed-state consequences -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1400000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E} {d k : ℕ}

/-- Exactly the same locality inputs at depths zero and one. -/
theorem weak_iff : WeakLocal A ↔ DisjointDepth A 2 ∧ DisjointDepth A 4 := by
  constructor
  · rintro ⟨h₂,h₃,h₄⟩
    constructor
    · intro f g hs v w e h
      exact h₂ f g hs v w (by omega) (by omega)
    · intro f g hs v w e h
      by_cases hv : v.length = 3
      · exact h₃ f g hs v w hv (by omega)
      · exact h₄ f g hs v w (by omega) (by omega)
  · rintro ⟨h₂,h₄⟩
    exact ⟨fun f g hs v w hv hw => h₂ f g hs v w (by omega) (by omega),
      fun f g hs v w hv hw => h₄ f g hs v w (by omega) (by omega),
      fun f g hs v w hv hw => h₄ f g hs v w (by omega) (by omega)⟩

theorem Controlled.strong (ht : Controlled A d)
    (hc : ∀ j, 2 ≤ j → j ≤ 2*d+2 → WordCap A j)
    (f g : R) (ys : List R) (hy : ys.length ≤ d) :
    Fades fun n => (A n).bracket f g ((A n).word ys) :=
  ht.vanish.strong hc f g ys hy

/-- Vector-accurate identification with a target on the normal-generated
domain forces that target to vanish there. No identification is postulated. -/
theorem Controlled.shift (ht : Controlled A d)
    (hc : ∀ j, 2 ≤ j → j ≤ 2*d+2 → WordCap A j)
    (f g : R) (ys : List R) (hy : ys.length ≤ d) {v : ∀ n, E n}
    (herr : Fades (fun n => v n - (A n).bracket f g ((A n).word ys))) : Fades v := by
  simpa only [sub_add_cancel] using herr.add (ht.strong hc f g ys hy)

theorem Stage.skew {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : Stage V) (f g : R) (x y : V) :
    ⟪x,a.bracket f g y⟫_ℝ = -⟪y,a.bracket f g x⟫_ℝ := by
  simp only [Stage.bracket_apply,inner_sub_right,← a.symm f x,← a.symm g x,
    ← a.symm f y,← a.symm g y]
  rw [real_inner_comm (a.H f y),real_inner_comm (a.H g y)]
  abel

/-- For a weak matrix element put the shorter word on the ket. Even if
the total number of outside letters is odd, no additional Ward test enters. -/
theorem Controlled.matrix (ht : Controlled A d) (f g : R) (xs ys : List R)
    (h : min xs.length ys.length ≤ d)
    (hc : ∀ j, max xs.length ys.length ≤ j → j ≤ xs.length+ys.length → WordCap A j) :
    Tendsto (fun n => ⟪(A n).word xs,(A n).bracket f g ((A n).word ys)⟫_ℝ)
      atTop (𝓝 0) := by
  rcases le_total ys.length xs.length with he|he
  · exact ht.vanish.weak f g xs ys (by omega) (fun j h₁ h₂ => hc j (by omega) h₂)
  have hu := ht.vanish.weak f g ys xs (by omega) (fun j h₁ h₂ => hc j (by omega) (by omega))
  simpa only [neg_zero] using hu.neg.congr'
    (f₂:=fun n => ⟪(A n).word xs,(A n).bracket f g ((A n).word ys)⟫_ℝ)
    (Eventually.of_forall (fun n => ((A n).skew f g _ _).symm))

theorem arbitrary_word (ho : ∀ k : ℕ, 1 ≤ k → k ≤ d+1 → DisjointDepth A (2*k))
    (hc : ∀ j, 2 ≤ j → j ≤ 2*d+2 → WordCap A j) (hr : Smeared A)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ d+1 → Spatial (spine A k))
    (f g : R) (ys : List R) (hy : ys.length ≤ d) :
    Fades fun n => (A n).bracket f g ((A n).word ys) :=
  (controlled ho (fun j hj hk => hc j hj (by omega)) hr hs).strong hc f g ys hy

#print axioms weak_iff
#print axioms Controlled.matrix
#print axioms Controlled.shift
#print axioms arbitrary_word
end ADM.Quantum.JetWard.Regulated
