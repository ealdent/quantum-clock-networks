import TorusUnitaryPatchLimit

/-! # From a short-time strong Cauchy estimate to one unitary propagator -/

noncomputable section
namespace ADM.Quantum.TorusUnitary
open Filter Set
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 750000
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {l : Filter ι} {a δ : ℝ}

/-- Patch a local strong Cauchy estimate. The propagator furnished here extends
to the entire real line by holding each endpoint fixed beyond the given window.
The convergence assertion concerns only the window. -/
theorem patch [l.NeBot] (U : ι → ℝ → ℝ → E ≃ₗᵢ[ℂ] E)
    (hm : ∀ i r s t x, U i s t (U i r s x) = U i r t x)
    (hc : ∀ i x, Continuous (fun p : ℝ × ℝ => U i p.1 p.2 x))
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, ∀ ε : ℝ, 0 < ε → ∀ᶠ p in l ×ˢ l,
      ∀ s t : ℝ, |s| ≤ a → |t| ≤ a → |t-s| ≤ δ →
        ‖U p.1 s t x - U p.2 s t x‖ < ε) : Nonempty (Limit U l a) := by
  obtain ⟨δ,hd,hl⟩ := h
  have hshort : Patch.Short U l a δ := by
    simpa only [Patch.Short,dist_eq_norm] using hl
  let c (s : ℝ) := min a (max (-a) s)
  have hc' : Continuous c := continuous_const.min (continuous_const.max continuous_id)
  have heq {s : ℝ} (hs : |s| ≤ a) : c s = s := by
    unfold c
    rw [
      max_eq_right (abs_le.mp hs).1,min_eq_right (abs_le.mp hs).2]
  let V (i : ι) (s t : ℝ) := U i (c s) (c t)
  have hV (i : ι) (x : E) : Continuous (fun p : ℝ × ℝ => V i p.1 p.2 x) :=
    (hc i x).comp ((hc'.comp continuous_fst).prodMk (hc'.comp continuous_snd))
  have hk (x : E) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in l ×ˢ l, ∀ s t : ℝ,
      dist (V p.1 s t x) (V p.2 s t x) < ε := by
    filter_upwards [hshort.extend hd hm hc x ε hε] with p hp s t
    by_cases ha : 0 ≤ a
    · have hbd (r : ℝ) : |c r| ≤ a := abs_le.mpr
        ⟨le_min (neg_le_self ha) (le_max_left _ _),min_le_left _ _⟩
      exact hp (c s) (c t) (hbd s) (hbd t)
    have hcut (r : ℝ) : c r = a := min_eq_left ((by linarith : a ≤ -a).trans (le_max_left _ _))
    have hid (i : ι) : V i s t x = x := by
      dsimp only [V]
      rw [hcut,hcut]
      exact (U i a a).injective (hm i a a a x)
    rwa [hid,hid,dist_self]
  obtain ⟨L⟩ := Patch.assemble a (U:=V)
    (fun i r s t x => hm i (c r) (c s) (c t) x) hV hk
  refine ⟨⟨L.W,L.compose,L.joint,?_⟩⟩
  intro x ε hε
  filter_upwards [L.uniform x ε hε] with i hi s t hs ht
  simpa only [V,heq hs,heq ht] using hi s t hs ht

omit [CompleteSpace E] in
/-- Any two constructions agree on the intersection of their windows. -/
theorem Limit.agree [l.NeBot] {U : ι → ℝ → ℝ → E ≃ₗᵢ[ℂ] E} {b : ℝ}
    (L : Limit U l a) (M : Limit U l b) {s t : ℝ}
    (hs : |s| ≤ min a b) (ht : |t| ≤ min a b) : L.W s t = M.W s t := by
  apply LinearIsometryEquiv.ext
  intro x
  exact tendsto_nhds_unique
    (L.tendsto x (le_min_iff.mp hs).1 (le_min_iff.mp ht).1)
    (M.tendsto x (le_min_iff.mp hs).2 (le_min_iff.mp ht).2)

#print axioms patch
#print axioms Limit.agree

end ADM.Quantum.TorusUnitary
