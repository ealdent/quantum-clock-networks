import JetWardLimitSeries
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-! # A uniform boundedness principle using only separate smooth-test regularity -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter Set TopologicalSpace
open scoped ContDiff Topology
set_option synthInstance.maxHeartbeats 265000
set_option maxHeartbeats 1500000

private theorem baire_of_complete (X : Type) [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] : BaireSpace X := by
  letI := upgradeIsCompletelyMetrizable X
  infer_instance

variable {ι : Type} [DecidableEq ι]
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E}

/-- Insert the variable rapid test at a single new slot. All the other
slots may already depend on j. Baire is used only on the Cantor cube. -/
theorem Lower.one (hl : Lower T) (i : ι) (f : ℕ → ι → R)
    {g : ℕ → R} (hg : Rapid g)
    (hc : ∀ u : R, ∃ C : ℝ, ∀ j n, ‖T n (Function.update (f j) i u)‖ ≤ C) :
    ∃ C : ℝ, ∀ j n, ‖T n (Function.update (f j) i (g j))‖ ≤ C := by
  letI := baire_of_complete Rapid.Cube
  let U (k : ℕ) : Set Rapid.Cube :=
    {z | ∀ j n, ‖T n (Function.update (f j) i (hg.sample z))‖ ≤ (k:ℝ)}
  have hu (k : ℕ) : IsClosed (U k) := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro z hz
    change ¬ ∀ j n, ‖T n (Function.update (f j) i (hg.sample z))‖ ≤ (k:ℝ) at hz
    push Not at hz
    obtain ⟨j,n,hz⟩ := hz
    obtain ⟨m,δ,hδ,hd⟩ := hl n (f j) i (hg.sample z) k hz
    filter_upwards [hg.near z m hδ] with y hy
    exact fun h => (hd _ hy).not_ge (h j n)
  have hcover : ⋃ k, U k = univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨C,hC⟩ := hc (hg.sample z)
    obtain ⟨k,hk⟩ := exists_nat_gt C
    exact mem_iUnion.mpr ⟨k,fun j n => (hC j n).trans hk.le⟩
  obtain ⟨k,z,hz⟩ := nonempty_interior_of_iUnion_of_closed hu hcover
  have hin (b : Bool) : ∀ᶠ j : ℕ in atTop, Function.update z j b ∈ U k := by
    have ht : Tendsto (fun j => Function.update z j b) atTop (𝓝 z) := by
      rw [tendsto_pi_nhds]
      intro j
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop j] with n hn
      exact (Function.update_of_ne hn.ne b z).symm
    exact ht.eventually (mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hin true).and (hin false))
  choose B hB using fun j => hc (g j)
  refine ⟨(k:ℝ) + k + ∑ j ∈ Finset.range N, |B j|,fun j n => ?_⟩
  by_cases hj : N ≤ j
  · obtain ⟨hp,hm⟩ := hN j hj
    apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have eq := (T n).map_update_sub (f j) i
      (hg.sample (Function.update z j true)) (hg.sample (Function.update z j false))
    rw [hg.toggle] at eq
    rw [eq]
    exact (norm_sub_le _ _).trans (add_le_add (hp j n) (hm j n))
  · exact le_add_of_nonneg_of_le (by positivity) ((hB j j n).trans
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (lt_of_not_ge hj)))))

theorem Lower.rapid (hl : Lower T) (hc : Caps T) (g : ℕ → ι → R)
    (hg : ∀ i, Rapid (fun j => g j i)) (S : Finset ι) (f : ι → R) :
    ∃ C : ℝ, ∀ j n, ‖T n (fun i => if i ∈ S then g j i else f i)‖ ≤ C := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    obtain ⟨C,_,hC⟩ := hc f
    exact ⟨C, fun _ n => by simpa using hC n⟩
  | @insert i S hi ih =>
    let v (j : ℕ) (k : ι) := if k ∈ S then g j k else f k
    have head (j : ℕ) (u : R) :
        Function.update (v j) i u = fun k => if k ∈ S then g j k else Function.update f i u k := by
      funext k
      by_cases he : k = i
      · subst k; simp [hi]
      · simp [v,he]
    have hp (u : R) : ∃ C : ℝ, ∀ j n, ‖T n (Function.update (v j) i u)‖ ≤ C := by
      simp_rw [head]
      exact ih (Function.update f i u)
    obtain ⟨C,hC⟩ := hl.one i v (hg i) hp
    refine ⟨C,fun j n => ?_⟩
    have eq : (fun k => if k ∈ insert i S then g j k else f k) =
        Function.update (v j) i (g j i) := by
      funext k
      by_cases he : k = i
      · subst k; simp
      · simp [v,he]
    rw [eq]
    exact hC j n

theorem Lower.equibounded [Fintype ι] (hl : Lower T) (hc : Caps T) : Equibounded T := by
  by_contra h
  unfold Equibounded at h
  push Not at h
  choose g hg n hn using fun m => h m ((1/2:ℝ)^m) m (by positivity) (by positivity)
  obtain ⟨C,hC⟩ := hl.rapid hc g (fun i j => hg j i) Finset.univ 0
  obtain ⟨j,hj⟩ := exists_nat_gt C
  exact (lt_of_le_of_lt (show ‖T (n j) (g j)‖ ≤ C by simpa using hC j (n j)) hj).not_ge
    (hn j).le

theorem Regular.growth [Fintype ι] (hr : Regular T) (hc : Caps T) : Growth T :=
  (hr.lower.equibounded hc).growth

#print axioms Lower.equibounded
#print axioms Regular.growth
end ADM.Quantum.JetWard.Regulated
