import SliceRate
import SliceTravelBase

/-! # An integrable metric cannot supply a moving Heisenberg reading with a bounded generator -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G : Pair.Field E} {g : ℝ → X → Block E} {A : Path E} {Y : Op E}
  {t h r s : ℝ}

/-- The fields are fixed before choosing the time. The averages and
the geometry used for testing slopes may be chosen on each slice. -/
def Geometric (A : Path E) (h : ℝ) (Y : Op E) (r t : ℝ) : Prop :=
  ∃ (G : Pair.Field E) (g : ℝ → X → Block E),
    ∀ᵐ s ∂volume.restrict (uIoo r t), Fits G g s (view A h Y s)

theorem Geometric.rate (hg : Geometric A h Y r t) (hrt : r ≠ t) :
    ∀ s ∈ uIcc r t, Commute (view A h Y s) (velocity A h Y s) := by
  obtain ⟨G,g,hg⟩ := hg
  exact Fits.closedRate (inf_lt_sup.mpr hrt) hg (fun _ _ => view_deriv A h Y _)
    (velocity_continuous A h Y).continuousOn

theorem Geometric.zero (hg : Geometric A h Y r t) (hh : 0 < h) (hy : IsSelfAdjoint Y)
    (hrt : r ≠ t) (hs : s ∈ uIcc r t) : velocity A h Y s = 0 := by
  have hb := velocity_bound A hh hy s
  rw [(hg.rate hrt s hs).eq,sub_self,norm_zero,mul_zero] at hb
  have he := le_of_mul_le_mul_left (hb.trans_eq (mul_zero h).symm) hh
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))

theorem Geometric.fixed (hg : Geometric A h Y r t) (hh : 0 < h) (hy : IsSelfAdjoint Y)
    {w : ℝ} (hs : s ∈ uIcc r t) (hw : w ∈ uIcc r t) :
    view A h Y s = view A h Y w := by
  by_cases hrt : r = t
  · subst t
    simp only [uIcc_self,mem_singleton_iff] at hs hw
    rw [hs,hw]
  have he := (convex_uIcc r t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=view A h Y) (f':=velocity A h Y) (C:=0)
    (fun v _ => (view_deriv A h Y v).hasDerivWithinAt)
    (fun v hv => by rw [hg.zero hh hy hrt hv,norm_zero]) hw hs
  exact sub_eq_zero.mp (by simpa using he)

theorem Geometric.endpoints (hg : Geometric A h Y r t) (hh : 0 < h)
    (hy : IsSelfAdjoint Y) : view A h Y t = view A h Y r :=
  hg.fixed hh hy right_mem_uIcc left_mem_uIcc

/-- Any unit input and any two scalar targets. No assumption about the
operator being the particular anti-Wick meter. -/
theorem Geometric.cost (hg : Geometric A h Y r t) (hh : 0 < h) (hy : IsSelfAdjoint Y)
    {x : E} (hx : ‖x‖ = 1) (p q : ℝ) :
    |q-p| ≤ ‖Y (A.U h⁻¹ 0 t x) - (q:ℂ) • A.U h⁻¹ 0 t x‖ +
      ‖Y (A.U h⁻¹ 0 r x) - (p:ℂ) • A.U h⁻¹ 0 r x‖ := by
  simpa only [hg.endpoints hh hy,sub_self,norm_zero,zero_add] using view_gap A h Y hx r t p q
#print axioms Geometric.rate
#print axioms Geometric.zero
#print axioms Geometric.fixed
#print axioms Geometric.endpoints
#print axioms Geometric.cost

end ADM.Slice
