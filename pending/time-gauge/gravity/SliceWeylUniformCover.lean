import SliceWeylUniformCount
import SliceWeylUniformWindow
import SliceWeylScarce

/-! # A closed interval of common finite-accuracy eigenvector tests. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal.Fock.Thermal
open WaveSharp (phase phase_norm phase_add phase_neg)
open Quantum.AntiWick.Infinite (neutral)
open scoped InnerProduct Real
set_option maxHeartbeats 240000
set_option maxRecDepth 3200
open WaveSharp (Momentum)

private theorem subinterval {x : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x) :
    ∃ l r : ℝ, l < r ∧ Icc l r ⊆ s := by
  obtain ⟨u,v,⟨hu,hv⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨r,hr,hv'⟩ := exists_between hv
  exact ⟨x,r,hr,fun _ hy => h ⟨hu.trans_le hy.1,hy.2.trans_lt hv'⟩⟩

/-- A finite cover by closed test sets contains a whole subinterval. -/
theorem interval {ι : Type} (s : Finset ι) (P : ι → Set ℝ)
    (hc : ∀ i, IsClosed (P i)) {l r : ℝ} (hl : l < r)
    (h : ∀ t ∈ Icc l r, ∃ i ∈ s, t ∈ P i) :
    ∃ i ∈ s, ∃ a b : ℝ, a < b ∧ Icc a b ⊆ P i := by
  classical
  induction s using Finset.induction_on generalizing l r with
  | empty => obtain ⟨i,hi,_⟩ := h l ⟨le_rfl,hl.le⟩; simp at hi
  | @insert i s _ ih =>
    by_cases hi : Ioo l r ⊆ P i
    · obtain ⟨t,ht⟩ := Set.nonempty_Ioo.mpr hl
      obtain ⟨a,b,hab,he⟩ := subinterval (isOpen_Ioo.mem_nhds ht)
      exact ⟨i,Finset.mem_insert_self _ _,a,b,hab,he.trans hi⟩
    obtain ⟨t,ht,hf⟩ := Set.not_subset.mp hi
    obtain ⟨a,b,hab,he⟩ := subinterval (x:=t)
      (inter_mem (isOpen_Ioo.mem_nhds ht) ((hc i).isOpen_compl.mem_nhds hf))
    have hh : ∀ x ∈ Icc a b, ∃ j ∈ s, x ∈ P j := by
      intro x hx
      obtain ⟨j,hj,hp⟩ := h x (Ioo_subset_Icc_self (he hx).1)
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact False.elim ((he hx).2 hp)
      · exact ⟨j,hj,hp⟩
    obtain ⟨j,hj,hj'⟩ := ih hab hh
    exact ⟨j,Finset.mem_insert_of_mem hj,hj'⟩

def tests (J : Space →ₗᵢ[ℂ] Space) (b : ℝ) (c : ℂ) : Set ℝ :=
  {t | ∀ μ (hm : ¬HasZero μ),
    ‖flow t (J (Line.atom μ hm)) - (c * Escape.tone (total μ) t) • J (Line.atom μ hm)‖ ≤ b}

private theorem closed_one {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {U : ℝ → Pair.Op W} (h : GroupLaw U) (v : W) (E b : ℝ) (c : ℂ) :
    IsClosed {t : ℝ | ‖U t v - (c * Escape.tone E t) • v‖ ≤ b} := by
  have hv : Continuous (fun t => U t v) := h.joint.comp (continuous_id.prodMk continuous_const)
  have hg : Continuous (Escape.tone E) := by unfold Escape.tone WaveSharp.phase; fun_prop
  have hh : Continuous (fun t => (c * Escape.tone E t) • v) :=
    (continuous_const.mul hg).smul continuous_const
  exact isClosed_le (hv.sub hh).norm continuous_const

theorem tests_closed (J : Space →ₗᵢ[ℂ] Space) (b : ℝ) (c : ℂ) :
    IsClosed (tests J b c) := by
  unfold tests
  simp only [setOf_forall]
  exact isClosed_iInter (fun μ => isClosed_iInter (fun hm =>
    closed_one flow_law (J (Line.atom μ hm)) (total μ) b c))

theorem atom_norm {μ : Occ} (hm : ¬HasZero μ) : ‖Line.atom μ hm‖ = 1 := by
  have h : ⟪Line.atom μ hm,Line.atom μ hm⟫_ℂ = 1 := by rw [Line.atom_inner,if_pos rfl]
  have e := congrArg Complex.re h
  rw [inner_self_eq_norm_sq_to_K] at e
  change ((↑‖Line.atom μ hm‖ : ℂ)^2).re = (1:ℂ).re at e
  rw [← Complex.ofReal_pow,Complex.ofReal_re,Complex.one_re] at e
  nlinarith [norm_nonneg (Line.atom μ hm)]

#print axioms interval
#print axioms tests_closed
#print axioms atom_norm

end Tidal.Fock.Thermal

end ADM.Slice
