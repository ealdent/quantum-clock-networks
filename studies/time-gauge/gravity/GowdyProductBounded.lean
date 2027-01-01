import GowdyProductSchur
import GowdyVolumeUVSchur

/-! # Scalar commutants for bounded maps on the incomplete tensor product

Testing one site between two fixed spectator words gives a bounded map
on the one-site space. Its scalarity is sufficient even when the
operator on the full product has no inverse. -/

noncomputable section
namespace ADM.Gowdy.Product
open scoped InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem site_bounded (h : Vacuum H) (i : ℕ) (W : ℝ → ℝ → Op H) (hs : ScalarCommutant W)
    (A : Space h →L[ℂ] Space h)
    (hc : ∀ q p x, A (site h i (W q p) x) = site h i (W q p) (A x))
    (V : Op H) (x : Space h) : A (site h i V x) = site h i V (A x) := by
  refine induction (P := fun y => A (site h i V y) = site h i V (A y)) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ (by simp) ?_ ?_
  · intro g
    refine ext_ket fun f => ?_
    obtain ⟨c, he⟩ := hs (block f g i A)
      (fun q p => block_commutes f g i A (W q p) (hc q p))
    have hm (u v : H) :
        ⟪slot f i u, A (site h i V (slot g i v))⟫_ℂ =
        ⟪slot f i u, site h i V (A (slot g i v))⟫_ℂ := by
      obtain ⟨y, rfl⟩ := V.surjective u
      rw [← site_slot, LinearIsometryEquiv.inner_map_map, site_slot, site_slot,
        ← inner_block, ← inner_block, he, he, inner_smul_right, inner_smul_right, V.inner_map_map]
    simpa only [slot_self] using hm (f.val i) (g.val i)
  · intro y z hy hz
    simp only [map_add, hy, hz]
  · intro c y hy
    simp only [map_smul, hy]

theorem scalar_bounded (h : Vacuum H) (W : ℕ → ℝ → ℝ → Op H)
    (hs : ∀ i, ScalarCommutant (W i)) (A : Space h →L[ℂ] Space h)
    (hc : ∀ i q p x, A (site h i (W i q p) x) = site h i (W i q p) (A x)) :
    ∃ c : ℂ, ∀ x, A x = c • x :=
  VolumeUVSchur.scalar h A (fun i => site_bounded h i (W i) (hs i) A (hc i))

#print axioms site_bounded
#print axioms scalar_bounded

end ADM.Gowdy.Product
