import SliceLinearSharpRate
import SliceLinearRepair

/-! # Exact criterion for Lipschitz recovery of individual effects -/
noncomputable section
namespace ADM.Slice.Accuracy.Duplicate
open Pair Cone
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {u ε : ℝ}

open Filter
open scoped Topology
variable {ι : Type} [Fintype ι] {F : ι → Frame}

/-- One fixed finite list of physical probes, one finite constant, and
operator-norm recovery on the original Hilbert space. -/
def LinearRepair (F : ι → Frame) : Prop :=
  ∃ (d : Finset (Test F)) (C : ℝ), 0 < C ∧
    ∀ (D : Device ι) (i₀ : ι) (h δ : ℝ), h ≠ 0 → 0 ≤ δ → Accurate d D i₀ h δ →
      ∃ R : ι → Op D.H, (∀ i, IsSelfAdjoint (R i)) ∧
        (∀ i x, 0 ≤ (⟪x,R i x⟫_ℂ).re) ∧ (∑ i, R i = 1) ∧
        (∀ j₀ h', Ensemble.Exact F j₀ R h') ∧ ∀ i, ‖R i - D.effect i‖ ≤ C*δ

/-- Injective labels allow linear recovery. If all labels agree, every
measurement is already exact. Mixed multiplicities are the only obstruction. -/
theorem linear_iff :
    LinearRepair F ↔ Function.Injective (Label F) ∨ ∀ i j, Label F i = Label F j := by
  classical
  constructor
  · rintro ⟨d,C,-,hfix⟩
    by_cases hi : Function.Injective (Label F)
    · exact Or.inl hi
    unfold Function.Injective at hi
    push Not at hi
    obtain ⟨b,c,hdup,hbc⟩ := hi
    have he (a : ι) : Label F a = Label F b := by
      by_contra hdiff
      have hz : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
      obtain ⟨δ,hd,D,ha,hfail⟩ := (hz.and (no_lipschitz hbc hdup hdiff d C)).exists
      obtain ⟨R,hs,hp,ht,hx,hl⟩ := hfix D a 1 δ one_ne_zero (le_of_lt hd) (ha _ _)
      obtain ⟨i,hn⟩ := hfail R hs hp ht a 1 one_ne_zero (hx a 1)
      exact (not_lt.mpr (hl i)) hn
    exact Or.inr fun i j => (he i).trans (he j).symm
  rintro (hin|hall)
  · obtain ⟨d,C,-,-,hC,hd⟩ := linear_repair hin
    have hb := mul_nonneg (blockConstant_nonneg ι ι) (zero_le_one.trans hC)
    refine ⟨d,1 + blockConstant ι ι*C,by linarith,?_⟩
    intro D i₀ h δ hh hδ ha
    obtain ⟨hx,-⟩ := hd D i₀ h δ hh hδ ha
    obtain ⟨R,hs,hp,ht,ho,he⟩ := block_repair_global D id Function.surjective_id
      (mul_nonneg (zero_le_one.trans hC) hδ) hx
    have hc : Compatible F R := by
      intro i j hn
      have hij : i = j := Classical.byContradiction fun hne => hn (ho i j hne)
      rw [hij]
    refine ⟨R,hs,hp,ht,hc.exact ht,fun i => (he i).trans ?_⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ
  refine ⟨∅,1,one_pos,?_⟩
  intro D i₀ h δ hh hδ ha
  have hc : Compatible F D.effect := fun i j _ => hall i j
  exact ⟨D.effect,D.self,D.pos,D.total,hc.exact D.total,fun i => by simpa using hδ⟩

theorem three_no_linear {G : Bool → Frame} (hG : Label G false ≠ Label G true) :
    ¬ LinearRepair (three G) := by
  intro h
  rcases linear_iff.mp h with h | h
  · have he : (some true : Idx) = some false := h rfl
    contradiction
  exact three_distinct hG (h _ _)

#print axioms linear_iff
#print axioms three_no_linear
end ADM.Slice.Accuracy.Duplicate
