import GowdyProduct

/-! # Choosing phases consistently in a countable product

If a continuous family of changes from a reference slice exists, pull
back to the reference and then push forward. This enforces the exact
two-time law without summing the phases of individual oscillators. -/
noncomputable section
namespace ADM.Gowdy.Product
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*} {l : Filter ι}

theorem joint_limit {U : ι → Op E} {V : Op E} {x : ι → E} {y : E}
    (hu : Tendsto (fun i => U i y) l (𝓝 (V y))) (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => U i (x i)) l (𝓝 (V y)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (tendsto_iff_dist_tendsto_zero.mp hx).add (tendsto_iff_dist_tendsto_zero.mp hu)
  rw [zero_add] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
  change dist (U i (x i)) (V y) ≤ dist (x i) y + dist (U i y) (V y)
  exact (dist_triangle _ (U i y) _).trans (by rw [(U i).isometry.dist_eq])

theorem inverse_limit {U : ι → Op E} {V : Op E}
    (hu : ∀ x, Tendsto (fun i => U i x) l (𝓝 (V x))) (x : E) :
    Tendsto (fun i => (U i).symm x) l (𝓝 (V.symm x)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have he (i : ι) : dist ((U i).symm x) (V.symm x) = dist (U i (V.symm x)) (V (V.symm x)) := by
    rw [← (U i).isometry.dist_eq ((U i).symm x),LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply,dist_comm]
  simp only [he]
  exact tendsto_iff_dist_tendsto_zero.mp (hu _)

variable {X : Type} (B : X → Op E)

def between (s t : X) : Op E := (B s).symm.trans (B t)

theorem between_self (s : X) (x : E) : between B s s x = x := (B s).apply_symm_apply x

theorem between_comp (s t u : X) (x : E) :
    between B t u (between B s t x) = between B s u x := by
  change B u ((B t).symm (B t ((B s).symm x))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem between_joint [TopologicalSpace X] (hc : ∀ x, Continuous (fun t => B t x)) :
    Continuous (fun z : X × X × E => between B z.1 z.2.1 z.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hs (v : E) : Tendsto (fun u : X × X × E => B u.1 v)
      (𝓝 z) (𝓝 (B z.1 v)) := ((hc v).comp continuous_fst).tendsto z
  have ht (v : E) : Tendsto (fun u : X × X × E => B u.2.1 v)
      (𝓝 z) (𝓝 (B z.2.1 v)) := ((hc v).comp (continuous_fst.comp continuous_snd)).tendsto z
  exact joint_limit (U := fun u : X × X × E => B u.2.1) (V := B z.2.1)
    (x := fun u => (B u.1).symm u.2.2) (ht ((B z.1).symm z.2.2))
    (joint_limit (U := fun u : X × X × E => (B u.1).symm) (V := (B z.1).symm)
      (x := fun u => u.2.2) (inverse_limit (U := fun u : X × X × E => B u.1) (V := B z.1) hs z.2.2)
      ((continuous_snd.comp continuous_snd).tendsto z))

theorem between_local {h : Vacuum H} {U : X → ℕ → Op H} {A : X → Op (Space h)}
    (ha : ∀ t, Implements h (U t) (A t)) (s t : X) :
    Implements h (fun i => between (fun u => U u i) s t) (between A s t) := by
  intro i W V hw x
  let Z := ((U s i).trans W).trans (U s i).symm
  have hZ (f : H) : U s i (Z f) = W (U s i f) :=
    (U s i).apply_symm_apply _
  have hY (f : H) : U t i (Z f) = V (U t i f) := by
    have hh := hw (U s i f)
    change U t i (Z f) = V (U t i ((U s i).symm (U s i f))) at hh
    rwa [LinearIsometryEquiv.symm_apply_apply] at hh
  have hs : (A s).symm (site h i W x) = site h i Z ((A s).symm x) := by
    apply (A s).injective
    rw [LinearIsometryEquiv.apply_symm_apply,ha s i Z W hZ,
      LinearIsometryEquiv.apply_symm_apply]
  change A t ((A s).symm (site h i W x)) = site h i V (A t ((A s).symm x))
  rw [hs,ha t i Z V hY]

#print axioms joint_limit
#print axioms inverse_limit
#print axioms between_comp
#print axioms between_joint
#print axioms between_local
end ADM.Gowdy.Product
