import SliceInterferenceBase

/-! # Indistinguishability under multiplication and finite nonmixing measurements -/
noncomputable section
namespace ADM.Slice.Interference
open Filter Set MeasureTheory Shift Pair
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {ξ ζ : H} {d r s t σ τ : ℝ}

variable {A B : Op H}

/-- An everywhere bounded multiplication operator. No continuity of its symbol is required. -/
def Diagonal (A : Op H) : Prop :=
  ∃ f : ℝ → ℂ, ∀ ψ : H, ⇑(A ψ) =ᵐ[volume] fun η => f η * ψ η

/-- A branch can move both supports by one common displacement. -/
def Moves (s : ℝ) (A : Op H) : Prop :=
  ∀ (r t : ℝ) (ψ : H), Supported (Icc r t) ψ → Supported (Icc (r+s) (t+s)) (A ψ)

theorem Diagonal.moves (h : Diagonal A) : Moves 0 A := by
  obtain ⟨f,hf⟩ := h
  intro r t ψ hψ
  rw [add_zero,add_zero]
  filter_upwards [hf ψ,hψ] with η hm hs hn
  rw [hm,hs hn,mul_zero]

theorem multiplier_diagonal (f : ℝ →ᵇ ℂ) : Diagonal (multiplier f) :=
  ⟨f,multiplier_ae f⟩

theorem measurable_diagonal (f : ℝ → ℂ) (hf : Measurable f)
    {C : ℝ} (hb : ∀ᵐ η ∂(volume : Measure ℝ), ‖f η‖ ≤ C) :
    Diagonal (Quantum.Sharp.multiply f hf hb) :=
  ⟨f,Quantum.Sharp.multiply_ae f hf hb⟩

theorem view_diagonal (t : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hb : ∃ C : ℝ, ∀ r, |f r| ≤ C) : Diagonal (Shift.view t f hf hb) :=
  ⟨fun η => (f (η+t) : ℂ),view_ae t f hf hb⟩

theorem unitary_moves (s : ℝ) : Moves s (unitary s) :=
  fun _ _ _ hψ => U_supported hψ s

theorem Moves.comp (ha : Moves r A) (hb : Moves s B) : Moves (s+r) (A * B) := by
  intro a b ψ hψ
  rw [← add_assoc,← add_assoc,ContinuousLinearMap.mul_apply]
  exact ha _ _ _ (hb _ _ _ hψ)

theorem Moves.fixed (ha : Moves 0 A) (r t : ℝ) (ψ : H) (hψ : Supported (Icc r t) ψ) :
    Supported (Icc r t) (A ψ) := by simpa only [add_zero] using ha r t ψ hψ

theorem chain (L : List (Op H))
    (hL : ∀ A ∈ L, Diagonal A ∨ ∃ s : ℝ, A = unitary s) :
    ∃ s : ℝ, Moves s L.prod := by
  induction L with
  | nil => exact ⟨0,by simpa using unitary_moves 0⟩
  | cons A L ih =>
    obtain ⟨s,hs⟩ := ih (fun B hB => hL B (List.mem_cons_of_mem _ hB))
    rw [List.prod_cons]
    rcases hL A List.mem_cons_self with h|⟨r,rfl⟩
    · exact ⟨_,h.moves.comp hs⟩
    exact ⟨_,(unitary_moves r).comp hs⟩

/-- Even the unnormalized output on a selected branch gives the same
expectations as the equal incoherent mixture. -/
theorem branch_mean (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ) (hσ : σ^2 = 1)
    (ha : Moves 0 A) (hb : Moves s B) :
    ⟪B (state d ξ σ), A (B (state d ξ σ))⟫_ℂ =
      (⟪B ξ, A (B ξ)⟫_ℂ + ⟪B (U d ξ), A (B (U d ξ))⟫_ℂ) / 2 := by
  have h₁ := hb _ _ _ hξ
  have h₂ := hb _ _ _ (shifted hξ)
  have hgap : d/2 + s < d + s := by linarith
  have hx := disjoint_inner h₁ (ha.fixed _ _ _ h₂) hgap
  have hy := flip_zero (disjoint_inner (ha.fixed _ _ _ h₁) h₂ hgap)
  rw [state,map_join,map_join,inner_join,hx,hy,← sq,← Complex.ofReal_pow,hσ]
  simp

theorem moves_one : Moves 0 (1 : Op H) := by simpa using unitary_moves 0

theorem diagonal_mean (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ) (hσ : σ^2 = 1)
    (ha : Diagonal A) :
    ⟪state d ξ σ, A (state d ξ σ)⟫_ℂ =
      (⟪ξ,A ξ⟫_ℂ + ⟪U d ξ,A (U d ξ)⟫_ℂ) / 2 :=
  branch_mean hd hξ hσ ha.moves moves_one

theorem branch_weight (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ) (hσ : σ^2 = 1)
    (hb : Moves s B) :
    ‖B (state d ξ σ)‖^2 = (‖B ξ‖^2 + ‖B (U d ξ)‖^2)/2 := by
  have h := branch_mean hd hξ hσ moves_one hb
  simp only [ContinuousLinearMap.one_apply,inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

theorem sequential (hd : 0 < d) (hξ : Supported (Icc 0 (d/2)) ξ)
    (L : List (Op H)) (hL : ∀ A ∈ L, Diagonal A ∨ ∃ s : ℝ, A = unitary s) :
    ‖L.prod (state d ξ 1)‖^2 = ‖L.prod (state d ξ (-1))‖^2 := by
  obtain ⟨s,h⟩ := chain L hL
  rw [branch_weight hd hξ (by norm_num : (1 : ℝ)^2 = 1) h,
    branch_weight hd hξ (by norm_num : (-1 : ℝ)^2 = 1) h]

#print axioms measurable_diagonal
#print axioms diagonal_mean
#print axioms branch_mean
#print axioms branch_weight
#print axioms sequential

end ADM.Slice.Interference
