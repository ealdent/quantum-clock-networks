import ClockFlow.StaticPhase

/-! Static selection of instruments in a simultaneous eigenbasis of
a stationary state and a constraint. Indices a,c are output indices
and b,d input indices. No positivity is required for the selection rule. -/
noncomputable section
namespace ClockFlow.Static
variable {I S : Type*} [Fintype S] {a b c d : I}

abbrev Kernel (I : Type*) := I → I → I → I → ℂ

def weight (θ : I → ℝ) (a b c d : I) := θ a - θ b - θ c + θ d

def Aligned (a b c d : I) : Prop := (a = b ∧ c = d) ∨ (a = c ∧ b = d)

theorem invariant_weight (h : Aligned a b c d) (θ : I → ℝ) :
    weight θ a b c d = 0 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold weight <;> ring

theorem detect (h : ¬ Aligned a b c d) : ∃ θ : I → ℝ, weight θ a b c d ≠ 0 := by
  classical
  by_contra! e
  have first := e (fun i => if i=a then 1 else 0)
  have second := e (fun i => if i=d then 1 else 0)
  simp only [weight,if_true] at first second
  unfold Aligned at h
  split_ifs at first second <;> grind

theorem every_weight (h : ¬ Aligned a b c d) (t : ℝ) :
    ∃ θ : I → ℝ, weight θ a b c d = t := by
  obtain ⟨θ,u⟩ := detect h
  refine ⟨fun i => (t / weight θ a b c d) * θ i, ?_⟩
  unfold weight at u ⊢
  field_simp

def Fits (K : S → Kernel I) (ε : ℝ) : Prop :=
  ∀ s θ, ∃ r, ∀ a b c d,
    ‖K s a b c d * phase (weight θ a b c d) - K r a b c d‖ ≤ ε

variable {K : S → Kernel I} {ε : ℝ}

theorem bound (h : Fits K ε) (s : S) (w : ¬ Aligned a b c d) :
    ‖K s a b c d‖ ≤ Fintype.card S * ε := by
  apply finite_orbit _ (fun r => K r a b c d)
  intro t
  obtain ⟨θ,g⟩ := every_weight w t
  obtain ⟨r,k⟩ := h s θ
  exact ⟨r, by rw [← g]; exact k a b c d⟩

theorem selection (h : Fits K 0) (s : S) (w : ¬ Aligned a b c d) :
    K s a b c d = 0 := by simpa using bound h s w

theorem classification :
    Fits K 0 ↔ ∀ s a b c d, ¬ Aligned a b c d → K s a b c d = 0 := by
  constructor
  · exact fun h s _ _ _ _ => selection h s
  · intro e s θ
    refine ⟨s,fun a b c d => ?_⟩
    by_cases u : Aligned a b c d
    · simp [invariant_weight u,phase]
    · simp [e s a b c d u]

def branch (K : Kernel I) [Fintype I] (X : I → I → ℂ) (a c : I) :=
  ∑ b, ∑ d, K a b c d * X b d

variable [Fintype I]

theorem populations (h : Fits K 0) (s : S) (X : I → I → ℂ) (a : I) :
    branch (K s) X a a = ∑ b, K s a b a b * X b b := by
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_eq_single b]
  · intro d _ hd
    rw [selection h s (show ¬ Aligned a b a d from by unfold Aligned; grind),zero_mul]
  · simp

theorem coherences (h : Fits K 0) (s : S) (X : I → I → ℂ) (ne : a ≠ c) :
    branch (K s) X a c = K s a a c c * X a c := by
  unfold branch
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single c]
    · intro d _ hd
      rw [selection h s (show ¬ Aligned a a c d from by unfold Aligned; grind),zero_mul]
    · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun d _ => by
      rw [selection h s (show ¬ Aligned a b c d from by unfold Aligned; grind),zero_mul]
  · simp

theorem invisible (h : Fits K 0) (s : S) (X : I → I → ℂ)
    (diag : ∀ a c, a ≠ c → X a c = 0) (ne : a ≠ c) :
    branch (K s) X a c = 0 := by rw [coherences h s X ne,diag _ _ ne,mul_zero]

end ClockFlow.Static
