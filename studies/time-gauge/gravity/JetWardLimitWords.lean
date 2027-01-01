import JetWardLimitCost

/-! # Corollaries expressed in ordered words at each cutoff -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1400000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {A : Scheme E}

omit [∀ n, InnerProductSpace ℝ (E n)] in
theorem Capped.sub {v w : ∀ n, E n} (hv : Capped v) (hw : Capped w) :
    Capped (fun n => v n - w n) := by
  obtain ⟨C,hc,hC⟩ := hv
  obtain ⟨D,hd,hD⟩ := hw
  exact ⟨C+D,add_nonneg hc hd,fun n => (norm_sub_le _ _).trans (add_le_add (hC n) (hD n))⟩

def WordCap (A : Scheme E) (k : ℕ) : Prop :=
  ∀ v : List R, v.length = k → Capped (fun n => (A n).word v)

theorem cap_two (h : WordCap A 2) : Caps (fun n => (A n).two) := fun f =>
  (h [f 0,f 1] rfl).sub (h [f 1,f 0] rfl)

theorem cap_three (h : WordCap A 3) : Caps (fun n => (A n).three) := by
  intro f
  simpa only [Stage.three_apply,Stage.nest,Stage.bracket_apply,map_sub,Stage.word] using
    ((h [f 0,f 1,f 2] rfl).sub (h [f 1,f 0,f 2] rfl)).sub
      ((h [f 2,f 0,f 1] rfl).sub (h [f 2,f 1,f 0] rfl))

theorem cap_fourth (h : WordCap A 4) (f g k : R) :
    Capped (fun n => (A n).fourth f g k) := by
  simpa only [Stage.fourth,Stage.bracket_apply,map_sub,Stage.word] using
    (h [k,k,f,g] rfl).sub (h [k,k,g,f] rfl)

theorem regulated_words (hw : WeakLocal A) (hr : Smeared A)
    (hc₂ : WordCap A 2) (hc₃ : WordCap A 3)
    (hs₂ : Spatial (fun n => (A n).two)) (hs₃ : Spatial (fun n => (A n).three)) : Collapse A :=
  regulated hw hr (cap_two hc₂) (cap_three hc₃) hs₂ hs₃

/-- At each individual regulator one may instead give spatial generators
with weakly smeared rows, preserving the domain and annihilating the seed. -/
def Represented (A : Scheme E) : Prop :=
  ∀ n, ∃ D, (A n).SpatialRepresentation D

theorem Represented.covariant (hr : Represented A) : Covariant A := by
  intro n h
  obtain ⟨D,hd⟩ := hr n
  exact ⟨D h,hd.action h⟩

theorem Represented.smeared (hr : Represented A) : Smeared A := by
  intro n
  obtain ⟨_,hd⟩ := hr n
  exact hd.smeared

theorem Represented.collapse (hr : Represented A) (hw : WeakLocal A)
    (hc₂ : WordCap A 2) (hc₃ : WordCap A 3) : Collapse A :=
  regulated_words hw hr.smeared hc₂ hc₃ hr.covariant.two hr.covariant.three

theorem Collapse.word_test (hA : Collapse A) (f g h : R) (v : List R)
    (hv : WordCap A v.length) (hh : WordCap A (v.length+1)) :
    Tendsto (fun n => ⟪(A n).word v,(A n).signal f g h⟫_ℝ) atTop (𝓝 0) :=
  hA.weak f g h (hv v rfl) (hh (h::v) rfl)

theorem Collapse.strong (hA : Collapse A) (h₄ : WordCap A 4) (f g h : R) :
    Fades fun n => (A n).signal f g h :=
  hA.vanishing f g h (cap_fourth h₄ f g h)

#print axioms regulated_words
#print axioms Represented.collapse
#print axioms Collapse.strong
end ADM.Quantum.JetWard.Regulated
