import GowdyVolumeUVNearGlobal

/-! # Propagation ambiguity from forward tests alone -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
variable {w a b t k : ℝ} {n : ℕ}


open VolumeUVDirect (constLift constLift_ae)
open History (Kin)
open MeasureTheory Set
open Product (site)
variable {U : ℝ → ℝ → Op State} {S : Set ℝ} {T : State →L[ℂ] State}

variable {G : ℝ → ℝ}

variable {V : ℝ → ℝ → Op State} {c : ℝ}

/-- Only future readings are requested. No uniform lower bound on the window length. -/
def Future (U V : ℝ → ℝ → Op State) (G : ℝ → ℝ) : Prop :=
  ∀ a, ∀ᶠ t in 𝓝[>] a, Agrees U V G a t

theorem Future.relative_local (h : Future U V G) (hu : Propagates U) (hv : Composes V)
    (hG : Continuous G) (hg : ∀ t, G t ≠ 0) (a : ℝ) :
    ∀ᶠ b in 𝓝[>] a, Multiplier (relative U V b a) := by
  obtain ⟨r,hr,har⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h a)
  filter_upwards [Ioo_mem_nhdsGT hr] with b hb
  obtain ⟨s,hs,hbs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h b)
  have ht : b < min r s := lt_min hb.2 hs
  have hc : b ∈ closure (Ioo b (min r s) \ {b}) := by
    have he : Ioo b (min r s) \ {b} = Ioo b (min r s) := by
      ext u
      exact ⟨fun h => h.1,fun h => ⟨h,show u ≠ b from h.1.ne'⟩⟩
    rw [he,closure_Ioo ht.ne]
    exact ⟨le_rfl,ht.le⟩
  apply Fixed.multiplier _ hu hc hG.continuousAt (hg b)
  constructor
  · intro n x
    have hbb : Agrees U V G b b := by
      intro i y
      simp only [probe_apply,hv.self,hu.self]
    simpa only [probe_apply,hu.self] using relative_comm hu hv hbb (har hb) n x
  intro t ht n x
  exact relative_comm hu hv (hbs ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_right _ _)⟩)
    (har ⟨hb.1.trans ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩) n x

theorem right_constant {Y : Type} [TopologicalSpace Y] [T2Space Y] {f : ℝ → Y}
    (h : Continuous f) (he : ∀ s, ∀ᶠ t in 𝓝[>] s, f t = f s) (a b : ℝ) : f a = f b := by
  have hd (x y : ℝ) (hxy : x ≤ y) : f y = f x := by
    let S := {t | f t = f x}
    have hs : IsClosed S := isClosed_eq h continuous_const
    refine (hs.inter (isClosed_Icc (a := x) (b := y))).mem_of_ge_of_forall_exists_gt
      (show x ∈ S from rfl) hxy ?_
    intro u hu
    obtain ⟨v,hv,hvu⟩ := ((he u).and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hu.2.2))).exists
    exact ⟨v,hv.trans hu.1,hvu.1,hvu.2.le⟩
  rcases le_total a b with ha|ha
  · exact (hd a b ha).symm
  exact hd b a ha

#print axioms Future.relative_local
#print axioms right_constant

end ADM.Gowdy.VolumeUV.Rigidity
