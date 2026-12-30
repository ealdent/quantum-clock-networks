import GowdySpectrumPhysical
import GowdySpectrumRecovery

/-!
# Joint projection-valued measurements

The charge selector is an area-independent orthogonal projector. It
commutes with every spectral event of the accumulated mean. Its joint
spectrum coincides with the nonzero simultaneous event projections.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


namespace Charges
open Occupation Coordinates

def states (i j : ℕ) : Set Balanced :=
  {w | Circular.charge (w.val i) = freq j ∧ Circular.charge (w.val j) = -freq i}

def selector (i j : ℕ) := band fixedBasis (states i j)

theorem projected (b : HilbertBasis Balanced ℂ (↥fixed)) (S : Set Balanced)
    (i : ℕ) (q : ℝ) (h : ∀ w ∈ S, Has i q (b w)) (x : fixed) :
    Has i q (band b S x) := by
  intro δ
  let A := (rotate (angle i δ)).toContinuousLinearEquiv.toContinuousLinearMap.comp fixed.subtypeL
  let B := phase (q*δ) • fixed.subtypeL
  have hs := band_sum b S x
  have e (w : S) : A (b w.val) = B (b w.val) := h w.val w.property δ
  change A _ = B _
  apply (hs.mapL A).unique
  refine (hs.mapL B).congr_fun (fun w => ?_)
  rw [map_smul,map_smul,e]

theorem select_in (b : HilbertBasis Balanced ℂ (↥fixed))
    (hb : ∀ w : Balanced, ∀ k, Has k (Circular.charge (w.val k)) (b w))
    (i j : ℕ) (x : fixed) : selected i j (band b (states i j) x) :=
  ⟨projected b _ _ _ (fun w hw => hw.1 ▸ hb w i) x,
    projected b _ _ _ (fun w hw => hw.2 ▸ hb w j) x⟩

theorem select_id (b : HilbertBasis Balanced ℂ (↥fixed))
    (hb : ∀ w : Balanced, ∀ k, Has k (Circular.charge (w.val k)) (b w))
    {i j : ℕ} {x : fixed} (hx : selected i j x) : band b (states i j) x = x := by
  apply Coordinates.ext b
  intro w
  rw [band_coeff]
  by_cases he : ⟪b w,x⟫_ℂ = 0
  · by_cases hw : w ∈ states i j
    · exact Set.indicator_of_mem hw _
    · rw [Set.indicator_of_notMem hw,he]
  · have hw : w ∈ states i j :=
      ⟨compatible (hb _ i) hx.1 he,compatible (hb _ j) hx.2 he⟩
    exact Set.indicator_of_mem hw _

theorem fixed_charge (w : Balanced) (i : ℕ) :
    Has i (Circular.charge (w.val i)) (fixedBasis w) := by
  rw [fixedBasis_apply]
  exact mode_rotation w.val i

theorem selector_iff (i j : ℕ) (x : fixed) : selector i j x = x ↔ selected i j x :=
  ⟨fun h => h ▸ select_in _ fixed_charge i j x,select_id _ fixed_charge⟩

theorem selector_self (i j : ℕ) (x y : fixed) :
    ⟪selector i j x,y⟫_ℂ = ⟪x,selector i j y⟫_ℂ := band_self _ _ x y

theorem selector_idem (i j : ℕ) (x : fixed) : selector i j (selector i j x) = selector i j x :=
  (selector_iff _ _ _).mpr (select_in _ fixed_charge i j x)

variable {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)

theorem all_charge (w : Balanced) (i : ℕ) :
    Has i (Circular.charge (w.val i)) (basis hs ha ht w) := by
  unfold basis
  split
  · exact basis_charge _ w i
  split
  · exact basis_charge _ w i
  exact fixed_charge w i

theorem selector_basis (i j : ℕ) (x : fixed) :
    selector i j x = band (basis hs ha ht) (states i j) x := by
  let b := basis hs ha ht
  have h (y : fixed) : selector i j (band b (states i j) y) = band b (states i j) y :=
    select_id _ fixed_charge (select_in _ (all_charge hs ha ht) i j y)
  have e : band b (states i j) (selector i j x) = selector i j x :=
    select_id _ (all_charge hs ha ht) (select_in _ fixed_charge i j x)
  apply ext_inner_right ℂ
  intro y
  rw [←e,band_self,selector_self,h,←band_self]

theorem commutes (i j : ℕ) (S : Set ℝ) (x : fixed) :
    selector i j (projector hs ha ht S x) = projector hs ha ht S (selector i j x) := by
  rw [selector_basis hs ha ht,selector_basis hs ha ht]
  unfold projector spectral
  rw [band_inter,band_inter,Set.inter_comm]

theorem joint_event (i j : ℕ) (r : ℝ) :
    r ∈ sector (accumulated hs ha ht).metricMean i j ↔
    ∃ x : fixed, selector i j (projector hs ha ht {r} x) ≠ 0 := by
  constructor
  · rintro ⟨x,hx,hg,he⟩
    refine ⟨x,?_⟩
    rw [(measurement_sharp hs ha ht _ _).mp hg,(selector_iff _ _ _).mpr he]
    exact hx
  · rintro ⟨x,hx⟩
    refine ⟨_,hx,(measurement_sharp hs ha ht r _).mpr ?_,(selector_iff _ _ _).mp (selector_idem _ _ _)⟩
    rw [←commutes hs ha ht,(spectral_family hs ha ht).2.1,Set.inter_self]

#print axioms selector_iff
#print axioms selector_self
#print axioms selector_basis
#print axioms commutes
#print axioms joint_event
end Charges
end ADM.Gowdy.Operator.Spectrum
