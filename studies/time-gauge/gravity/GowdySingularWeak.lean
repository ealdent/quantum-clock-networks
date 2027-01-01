import GowdySingularSqueeze
import GowdySingularProduct
import GowdyPhysical
import GowdyPhysicalCriterion

/-! # Weak decay of the physical Gowdy propagator at zero area

The filter atBot on Time is the right-hand limit at zero on the
positive real axis. Covariance of the paired Weyl family alone suffices.
No continuity of any chosen phase is needed. -/
noncomputable section
namespace ADM.Gowdy.Singular
open Product Physical Position₂ Filter
open Weyl (Time)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 190000

theorem time_limit : Tendsto (fun t : Time => t.val) atBot (𝓝[>] 0) :=
  (map_coe_Ioi_atBot (0:ℝ)).le

theorem site_vacuum (s : Time) (i : ℕ) :
    Tendsto (fun t : Time => ‖⟪h.val,two s t i h.val⟫_ℂ‖) atBot (𝓝 0) := by
  have he (t : Time) : ‖⟪h.val,two s t i h.val⟫_ℂ‖ = 1 / ‖(Fock.transfer s t i).alpha‖ := by
    rw [two_overlap,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (one_div_nonneg.mpr (norm_nonneg _))]
  simp_rw [he]
  exact (paired_overlap_zero (UV.freq_pos i) s.property).comp time_limit

theorem weak_covariant (s : Time) (A : Time → Op Sector)
    (ha : ∀ t, Covariant (Fock.transfer s t) (A t)) (x y : Sector) :
    Tendsto (fun t => ⟪A t x,y⟫_ℂ) atBot (𝓝 0) :=
  weak_product (two s) A
    (fun t => (covariant_iff _ (Fock.determinant s t) _).mp (ha t))
    (site_vacuum s) x y

theorem weak_evolution (s : Time) (x y : Sector) :
    Tendsto (fun t => ⟪evolution s t x,y⟫_ℂ) atBot (𝓝 0) :=
  weak_covariant s (evolution s) (covariant s) x y

theorem weak_physical (s : Time) (x y : fixed) :
    Tendsto (fun t => ⟪evolve s t x,y⟫_ℂ) atBot (𝓝 0) :=
  weak_evolution s x.val y.val

theorem weak_vacuum (s : Time) (y : fixed) :
    Tendsto (fun t => ⟪state s t,y⟫_ℂ) atBot (𝓝 0) :=
  weak_physical s vacuum y

theorem weak_phase (s : Time) (c : Time → ℂ) (hc : ∀ t, ‖c t‖ = 1) (x y : fixed) :
    Tendsto (fun t => ⟪c t • evolve s t x,y⟫_ℂ) atBot (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [inner_smul_left,norm_mul,RCLike.norm_conj,hc,one_mul] using
    tendsto_zero_iff_norm_tendsto_zero.mp (weak_physical s x y)

theorem weak_dual (s : Time) (c : Time → ℂ) (hc : ∀ t, ‖c t‖ = 1)
    (x : fixed) (L : fixed →L[ℂ] ℂ) :
    Tendsto (fun t => L (c t • evolve s t x)) atBot (𝓝 0) := by
  let y := (InnerProductSpace.toDual ℂ fixed).symm L
  have he (z : fixed) : ‖⟪z,y⟫_ℂ‖ = ‖L z‖ := by
    rw [norm_inner_symm]
    exact congrArg norm (InnerProductSpace.toDual_symm_apply (x := z) (y := L))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [he] using tendsto_zero_iff_norm_tendsto_zero.mp (weak_phase s c hc x y)

#print axioms site_vacuum
#print axioms weak_covariant
#print axioms weak_physical
#print axioms weak_vacuum
#print axioms weak_phase
#print axioms weak_dual
end ADM.Gowdy.Singular
