import GowdyWeylDensity
import GowdyWeylGram
import GowdyWeylStep

/-! # A phase-fixed Schrödinger implementer on the full one-mode Hilbert space

The operator is first specified on the Weyl orbit of the vacuum.
Equal Gram kernels and totality of both families give a surjective
isometry. The remaining phase is fixed by a positive vacuum component.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000

open UV

theorem vacuum_total : Total (orbit vacuum) := cyclic vacuum_ne

variable (M : Step) (h : M.det = 1)

def transported (z : ℝ × ℝ) := W (M.top z.1 z.2) (M.bot z.1 z.2) (chosen M h)

theorem transported_total : Total (transported M h) := by
  have hr : Set.range (transported M h) = Set.range (orbit (chosen M h)) := by
    ext f
    constructor
    · rintro ⟨⟨q,p⟩,rfl⟩
      exact ⟨(M.top q p,M.bot q p),rfl⟩
    · rintro ⟨⟨q,p⟩,rfl⟩
      refine ⟨(M.adj.top q p,M.adj.bot q p),?_⟩
      dsimp only [transported,orbit]
      rw [(preserve_inv M h q p).1,(preserve_inv M h q p).2]
  rw [Total,hr]
  exact cyclic (chosen_ne M h)

theorem transported_gram (z w : ℝ × ℝ) :
    ⟪orbit vacuum z,orbit vacuum w⟫_ℂ = ⟪transported M h z,transported M h w⟫_ℂ := by
  obtain ⟨q,p⟩ := z
  obtain ⟨r,s⟩ := w
  dsimp only [transported,orbit]
  rw [W_gram,W_gram,preserve M h,show M.top r s-M.top q p = M.top (r-q) (s-p) by
    unfold Step.top; ring,show M.bot r s-M.bot q p = M.bot (r-q) (s-p) by
    unfold Step.bot; ring,chosen_coefficient]

private theorem implementable :
    ∃ A : Unitary, ∀ z, A (orbit vacuum z) = transported M h z :=
  gram_unitary vacuum_total (transported_total M h) (transported_gram M h)

/-- Phase-fixed implementer. No multiplicative choice of phases is asserted. -/
def U : Unitary := (implementable M h).choose

theorem U_orbit (q p : ℝ) :
    U M h (W q p vacuum) = W (M.top q p) (M.bot q p) (chosen M h) :=
  (implementable M h).choose_spec (q,p)

theorem U_vacuum : U M h vacuum = chosen M h := by
  simpa only [Step.top,Step.bot,mul_zero,add_zero,W_zero] using U_orbit M h 0 0

theorem vacuum_positive : ⟪vacuum,U M h vacuum⟫_ℂ = (Real.sqrt (1 / ‖M.alpha‖):ℂ) := by
  rw [U_vacuum,chosen_overlap]

theorem vacuum_overlap : ‖⟪vacuum,U M h vacuum⟫_ℂ‖^2 = 1 / ‖M.alpha‖ := by
  rw [vacuum_positive,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (one_div_nonneg.mpr (norm_nonneg _))]

theorem covariance (q p : ℝ) (f : H) :
    U M h (W q p f) = W (M.top q p) (M.bot q p) (U M h f) := by
  refine vacuum_total.induction
    (fun x => U M h (W q p x) = W (M.top q p) (M.bot q p) (U M h x)) ?_ ?_ ?_ ?_ ?_ f
  · exact isClosed_eq ((U M h).continuous.comp (W q p).continuous)
      ((W _ _).continuous.comp (U M h).continuous)
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add,hx,hy]
  · intro c x hx
    simp only [map_smul,hx]
  · rintro ⟨r,s⟩
    dsimp only [orbit]
    rw [W_mul,map_smul,U_orbit,U_orbit,W_mul,
      show M.bot q p * M.top r s - M.top q p * M.bot r s = p*r-q*s by
        linear_combination -(preserve M h q p r s),
      show M.top (q+r) (p+s) = M.top q p + M.top r s by unfold Step.top; ring,
      show M.bot (q+r) (p+s) = M.bot q p + M.bot r s by unfold Step.bot; ring]

theorem U_unique (A : Unitary) (hv : A vacuum = chosen M h)
    (hc : ∀ q p f, A (W q p f) = W (M.top q p) (M.bot q p) (A f)) : A = U M h := by
  apply LinearIsometryEquiv.ext
  intro x
  refine vacuum_total.induction (fun y => A y = U M h y)
    (isClosed_eq A.continuous (U M h).continuous) ?_ ?_ ?_ ?_ x
  · simp
  · intro x y hx hy
    simp only [map_add,hx,hy]
  · intro c x hx
    simp only [map_smul,hx]
  · rintro ⟨q,p⟩
    dsimp only [orbit]
    rw [hc,hv,U_orbit]

#print axioms U
#print axioms covariance
#print axioms U_unique
#print axioms vacuum_positive
#print axioms vacuum_overlap
end ADM.Gowdy.Weyl
