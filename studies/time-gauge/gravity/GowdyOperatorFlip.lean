import GowdyOperatorFixed

/-!
# Rotation-invariant swaps and orthogonality at empty sites
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Product Physical
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

/-- Reflect across the bisector of the vacuum and the normalized pair. -/
def bisector : H₂ := vacuum₂ + (1/2:ℂ) • pairedTwo

def swapPair := mirror bisector

theorem bisector_sq : (RCLike.ofReal ‖bisector‖:ℂ)^2 = 2 := by
  have hv : ⟪vacuum₂,vacuum₂⟫_ℂ = 1 := vacuum_inner Position₂.h
  have he : ⟪pairedTwo,vacuum₂⟫_ℂ = 0 := by
    rw [←inner_conj_symm,pairedTwo_orthogonal,map_zero]
  rw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x := bisector)]
  simp only [bisector,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    hv,he,pairedTwo_orthogonal,pairedTwo_norm]
  norm_num [map_ofNat]

theorem swapPair_vacuum : swapPair vacuum₂ = (1/2:ℂ) • pairedTwo := by
  have he : ⟪bisector,vacuum₂⟫_ℂ = 1 := by
    rw [bisector,inner_add_left,inner_smul_left,←inner_conj_symm pairedTwo vacuum₂,
      pairedTwo_orthogonal,map_zero,mul_zero,add_zero]
    exact vacuum_inner Position₂.h
  rw [swapPair,mirror,Submodule.reflection_singleton_apply,he,bisector_sq,bisector]
  simp only [two_smul]
  module

theorem R_mirror {u : H₂} (θ : ℝ) (hu : R θ u = u) (x : H₂) :
    R θ (mirror u x) = mirror u (R θ x) := by
  have h := (R θ).inner_map_map u x
  rw [hu] at h
  simp only [mirror,Submodule.reflection_singleton_apply,map_sub,map_nsmul,map_smul,hu,h]

def flipAt (i : ℕ) := site Position₂.h i swapPair

def reflectAt (i : ℕ) := site Position₂.h i (mirror vacuum₂)

theorem rotate_flip (θ : ℕ → ℝ) (i : ℕ) (x : Sector) :
    rotate θ (flipAt i x) = flipAt i (rotate θ x) := by
  have h : R (θ i) bisector = bisector := by
    rw [bisector,map_add,map_smul,R_vacuum,pairedTwo_rot]
  exact implement_implements Position₂.h _ (Position₂.rotation_restricted θ)
    i swapPair swapPair (R_mirror _ h) x

theorem rotate_reflect (θ : ℕ → ℝ) (i : ℕ) (x : Sector) :
    rotate θ (reflectAt i x) = reflectAt i (rotate θ x) :=
  implement_implements Position₂.h _ (Position₂.rotation_restricted θ)
    i (mirror vacuum₂) (mirror vacuum₂) (R_mirror _ (R_vacuum _)) x

def insertPair (i : ℕ) (v : fixed) : fixed :=
  ⟨flipAt i v.val,fun θ => (rotate_flip (angles θ) i v.val).trans
    (congrArg (flipAt i) (v.property θ))⟩

theorem swap_gen (w : Modes) (i : ℕ) (h : w.val i = origin) :
    flipAt i (gen w) = burst w i := by
  rw [gen,←slot_self (pack w) i,flipAt,site_slot,vacant w i h]
  change slot _ _ (swapPair vacuum₂) = _
  rw [swapPair_vacuum,map_smul]
  rfl

theorem reflect_vacuum : mirror vacuum₂ vacuum₂ = vacuum₂ := by
  have he : ⟪vacuum₂,vacuum₂⟫_ℂ = 1 := vacuum_inner Position₂.h
  rw [mirror_apply _ vacuum₂_norm,he]
  module

theorem reflect_empty (f : Word Position₂.h) (i : ℕ) (h : f.val i = vacuum₂) :
    reflectAt i (ket f) = ket f := by
  rw [←slot_self f i,reflectAt,site_slot,h,reflect_vacuum]

theorem reflect_gen (w : Modes) (i : ℕ) (h : w.val i = origin) :
    reflectAt i (gen w) = gen w :=
  reflect_empty (pack w) i (vacant w i h)

theorem reflect_burst (w : Modes) (i : ℕ) : reflectAt i (burst w i) = -burst w i := by
  have he : mirror vacuum₂ pairedTwo = -pairedTwo := by
    rw [mirror_apply _ vacuum₂_norm,pairedTwo_orthogonal,mul_zero,zero_smul,zero_sub]
  rw [burst,reflectAt,map_smul,site_slot,he,map_neg,smul_neg]

theorem reflect_other (w : Modes) (i j : ℕ) (h : w.val i = origin) (he : i ≠ j)
    (v : H₂) : reflectAt i (slot (pack w) j v) = slot (pack w) j v := by
  apply reflect_empty
  simp only [fill,if_neg he,vacant w i h]
  rfl

theorem odd_even {i : ℕ} {x y : Sector} (hx : reflectAt i x = -x) (hy : reflectAt i y = y) :
    ⟪x,y⟫_ℂ = 0 := by
  have h := (reflectAt i).inner_map_map x y
  rw [hx,hy,inner_neg_left] at h
  exact CharZero.neg_eq_self_iff.mp h

theorem commute_average (U : Op Sector)
    (hU : ∀ θ : ℕ → ℝ, ∀ x, rotate θ (U x) = U (rotate θ x)) (x : Sector) :
    U (average x) = average (U x) := by
  let L := U.toContinuousLinearEquiv.toContinuousLinearMap
  change L (∫ θ in (0:ℝ)..2*Real.pi, shift θ x) = _
  rw [← L.intervalIntegral_comp_comm ((shift_continuous x).intervalIntegrable _ _)]
  change (∫ θ in (0:ℝ)..2*Real.pi, U (rotate (angles θ) x)) = _
  simp only [←hU]
  rfl

theorem average_neg (x : Sector) : average (-x) = -average x := by
  simp only [average,map_neg,intervalIntegral.integral_neg]

#print axioms swapPair_vacuum
#print axioms rotate_flip
#print axioms rotate_reflect
#print axioms insertPair
#print axioms swap_gen
#print axioms reflect_gen
#print axioms reflect_burst
#print axioms reflect_other
#print axioms odd_even
#print axioms commute_average
end ADM.Gowdy.Operator
