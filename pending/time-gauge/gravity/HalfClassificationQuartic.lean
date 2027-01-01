import HalfClassificationOrder
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quartic scalar interaction and the metric order cone

The sign of Λ gives a complete trichotomy for m² φ²/2 + k φ⁴/24
with k ≥ 0 and a nonconstant potential. All three results concern
the same half-density quantum ordering and unrestricted smooth fields.
-/
noncomputable section
namespace ADM.Quantum.Half.Classification
open TorusSpace Wheeler Weight
open scoped InnerProductSpace
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 1400000

def potential (m k Λ t : ℝ) := m^2/2 * t^2 + k/24 * t^4 + 2*Λ

private theorem const_eval (x : Point) (r : ℝ) : eval x (constR R r) = r := rfl

theorem quartic_read (m k Λ : ℝ) (z : Q) (x : Point) :
    eval x (region.read z (effective (.quartic m k) Λ).val) =
    potential m k Λ (eval x (phi z)) := by
  change eval x (region.read z ((Interaction.quartic m k).val + constR L (2*Λ))) = _
  rw [map_add,Interaction.quartic_val]
  have he : region.read z (constR L (2*Λ)) = constR R (2*Λ) := (region.read z).commutes _
  simp only [he,map_add,map_mul,map_pow,const_eval,potential]

theorem quartic_slope (m k Λ : ℝ) (z : Q) (x : Point) :
    eval x (region.read z (effective (.quartic m k) Λ).slope) =
      m^2 * eval x (phi z) + k/6 * eval x (phi z)^3 := by
  have he (a : ℝ) : region.read z (constR L a) = constR R a := (region.read z).commutes _
  simp only [effective,Interaction.plus,Interaction.const,Interaction.quartic,
    Interaction.product,Interaction.variableField,map_mul,map_add,map_zero,map_one,
    read_scalar,he,const_eval]
  ring

/-- Use scalar one if the zero-scalar reference degenerates. -/
def quartic_reference (m k Λ : ℝ) (ha : 0 < m^2/2 + k/24) :
    Reference (effective (.quartic m k) Λ) := by
  by_cases hΛ : Λ = 0
  · subst Λ
    refine ⟨1,m^2/2 + k/24,ha.ne',fun z hz => ?_⟩
    apply eval_ext
    intro x
    rw [quartic_read,hz,const_eval,const_eval,potential]
    ring
  exact quarticRef m k Λ hΛ

private theorem positive_root (m k Λ : ℝ) (hk : 0 ≤ k) (ha : 0 < m^2/2 + k/24)
    (hΛ : Λ < 0) : ∃ t : ℝ, 0 < t ∧ potential m k Λ t = 0 := by
  let A := m^2/2 + k/24
  let b := max 1 (Real.sqrt ((-2*Λ)/A))
  have hb : 1 ≤ b := le_max_left _ _
  have hb' : 0 ≤ b := zero_le_one.trans hb
  have hp : 0 ≤ (-2*Λ)/A := div_nonneg (by linarith) ha.le
  have hu : (-2*Λ)/A ≤ b^2 := by
    calc
      _ = (Real.sqrt ((-2*Λ)/A))^2 := (Real.sq_sqrt hp).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
  have hu' := (div_le_iff₀ ha).mp hu
  have h0 : potential m k Λ 0 < 0 := by simp [potential]; linarith
  have h1 : 0 ≤ potential m k Λ b := by
    have h4 : b^2 ≤ b^4 := pow_le_pow_right₀ hb (by decide)
    unfold potential
    nlinarith only [hu',mul_le_mul_of_nonneg_left h4 hk]
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc hb'
    (f := potential m k Λ) (by unfold potential; fun_prop) (show
      (0 : ℝ) ∈ Set.Icc (potential m k Λ 0) (potential m k Λ b) from ⟨h0.le,h1⟩)
  exact ⟨t,lt_of_le_of_ne ht.1 (by intro h; rw [← h] at e; exact h0.ne e),e⟩

theorem regular_quartic (m k Λ : ℝ) (hk : 0 ≤ k) (ha : 0 < m^2/2 + k/24)
    (hΛ : Λ < 0) : ∃ z : Q,
      region.read z (effective (.quartic m k) Λ).val = 0 ∧
      ∀ x, eval x (region.read z (effective (.quartic m k) Λ).slope) ≠ 0 := by
  obtain ⟨t,ht,e⟩ := positive_root m k Λ hk ha hΛ
  refine ⟨flat (constR R t),?_,?_⟩
  · exact eval_ext fun x => by rw [quartic_read,flat_phi,const_eval,e,map_zero]
  intro x
  rw [quartic_slope,flat_phi,const_eval]
  apply ne_of_gt
  by_cases hm : m = 0
  · have h : 0 < k := by rw [hm] at ha; norm_num at ha; linarith
    positivity
  positivity

theorem quartic_gap (m k Λ : ℝ) (hk : 0 ≤ k) (z : Q) (x : Point) :
    2*Λ ≤ eval x (region.read z (effective (.quartic m k) Λ).val) := by
  rw [quartic_read,potential]
  exact le_add_of_nonneg_left (by positivity)

theorem quartic_order {m k Λ : ℝ} (s : Reference (effective (.quartic m k) Λ))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : Tests (.quartic m k) Λ →ₗ[ℂ] E)
    (hd : SpatialSym s J) (hn : NormalSym s J) (hu : ‖J (start _)‖ = 1)
    (hk : 0 ≤ k) (ha : 0 < m^2/2 + k/24) :
    OrderPositive (state J) ↔ Λ < 0 ∨ (Λ = 0 ∧ variance J = 0) := by
  rcases lt_trichotomy Λ 0 with hΛ | hΛ | hΛ
  · obtain ⟨z,hz,hs⟩ := regular_quartic m k Λ hk ha hΛ
    exact iff_of_true (order_of_regular_zero s J hd hn z hz hs) (.inl hΛ)
  · subst Λ
    have hz : region.read (flat 0) (effective (.quartic m k) 0).val = 0 := by
      apply eval_ext
      intro x
      rw [quartic_read,flat_phi,map_zero]
      simp [potential]
    rw [order_at_nonnegative_zero s J hd hn hu
      (HalfFock.quartic_nonneg m k 0 hk le_rfl) (flat 0) hz]
    simp
  exact iff_of_false (no_order_of_gap s J hd hu (by positivity : 0 < 2*Λ)
    (quartic_gap m k Λ hk)) (by simp [hΛ.not_gt,hΛ.ne'])

#print axioms quartic_reference
#print axioms regular_quartic
#print axioms quartic_gap
#print axioms quartic_order
end ADM.Quantum.Half.Classification
