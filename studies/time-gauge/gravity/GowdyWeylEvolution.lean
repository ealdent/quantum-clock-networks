import GowdyWeylDeficit
import GowdyWeylContinuity

/-! # Phase-consistent one-mode evolution between positive areal times

Fixing one reference time produces a genuine two-time propagator even
though the matrix implementers themselves need only compose projectively.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000

open UV

abbrev Time := Set.Ioi (0:ℝ)

variable {k : ℝ} (hk : 0 < k)

def fromOne (t : Time) : Unitary :=
  U (scaled k 1 t) (scaled_det hk zero_lt_one t.property)

def evolve (s t : Time) : Unitary := (fromOne hk s).symm.trans (fromOne hk t)

theorem evolve_self (s : Time) (f : H) : evolve hk s s f = f :=
  (fromOne hk s).apply_symm_apply _

theorem evolve_comp (s t u : Time) (f : H) :
    evolve hk t u (evolve hk s t f) = evolve hk s u f := by
  change fromOne hk u ((fromOne hk t).symm (fromOne hk t ((fromOne hk s).symm f))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem evolve_covariance (s t : Time) : Implements (scaled k s t) (evolve hk s t) := by
  intro q p f
  obtain ⟨x,hx⟩ := (fromOne hk s).surjective f
  let M := scaled k 1 s
  let a := M.adj.top q p
  let b := M.adj.bot q p
  have hi := preserve_inv M (scaled_det hk zero_lt_one s.property) q p
  have hs : M.top a b = q ∧ M.bot a b = p := hi
  have hw : fromOne hk s (W a b x) = W q p f := by
    rw [← hx]
    change U M _ (W a b x) = W q p (U M _ x)
    rw [covariance,hs.1,hs.2]
  have hs' := scaled_transfer hk zero_lt_one s.property a b
  have ht' := scaled_transfer hk zero_lt_one t.property a b
  have ht := scaled_action hk s.property t.property (launch k 1 a b)
  rw [hs'.1,hs'.2,ht'.1,ht'.2,hs.1,hs.2] at ht
  rw [← hw,← hx]
  change fromOne hk t ((fromOne hk s).symm (fromOne hk s (W a b x))) =
    W _ _ (fromOne hk t ((fromOne hk s).symm (fromOne hk s x)))
  rw [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  rw [fromOne,covariance,ht.1,ht.2]

theorem evolve_overlap (s t : Time) :
    ‖⟪vacuum,evolve hk s t vacuum⟫_ℂ‖^2 = 1/‖(scaled k s t).alpha‖ :=
  overlap_invariant _ (scaled_det hk s.property t.property) _ (evolve_covariance hk s t)

theorem inverse_strong {ι : Type*} {l : Filter ι} {V : ι → Unitary} {A : Unitary}
    (ht : ∀ f, Tendsto (fun i => V i f) l (𝓝 (A f))) (f : H) :
    Tendsto (fun i => (V i).symm f) l (𝓝 (A.symm f)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have he (i : ι) : dist ((V i).symm f) (A.symm f) = dist (V i (A.symm f)) (A (A.symm f)) := by
    rw [← (V i).isometry.dist_eq ((V i).symm f),LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply,dist_comm]
  simp only [he]
  exact tendsto_iff_dist_tendsto_zero.mp (ht _)

theorem evolve_joint :
    Continuous (fun z : Time × Time × H => evolve hk z.1 z.2.1 z.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hs (f : H) : Tendsto (fun x : Time × Time × H => fromOne hk x.1 f)
      (𝓝 z) (𝓝 (fromOne hk z.1 f)) := (scaled_strong hk zero_lt_one f).comp continuous_fst |>.tendsto _
  have ht (f : H) : Tendsto (fun x : Time × Time × H => fromOne hk x.2.1 f)
      (𝓝 z) (𝓝 (fromOne hk z.2.1 f)) :=
    (scaled_strong hk zero_lt_one f).comp (continuous_fst.comp continuous_snd) |>.tendsto _
  exact joint (V := fun x : Time × Time × H => fromOne hk x.2.1) (A := fromOne hk z.2.1)
    (ht _) (joint (V := fun x : Time × Time × H => (fromOne hk x.1).symm)
      (A := (fromOne hk z.1).symm)
      (inverse_strong (V := fun x : Time × Time × H => fromOne hk x.1)
        (A := fromOne hk z.1) hs z.2.2)
      ((continuous_snd.comp continuous_snd).tendsto z))

#print axioms evolve_comp
#print axioms evolve_covariance
#print axioms evolve_overlap
#print axioms evolve_joint
end ADM.Gowdy.Weyl
