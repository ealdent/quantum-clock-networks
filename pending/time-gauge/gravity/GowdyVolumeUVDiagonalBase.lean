import GowdyVolumeUVSlab

/-! # A common momentum cutoff for countably many constraints

Each constraint has measurable windows that eventually contain
almost every momentum. For any given packet choose one window for
each constraint, with a geometric budget for its discarded squared
norm. The intersection loses at most the sum of the budgets.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUVSlab
open MeasureTheory Filter History Set TopologicalSpace
open ArealWindow (event event_ae event_le law law_apply)
open scoped Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 3100
set_option synthInstance.maxHeartbeats 250000

private theorem discarded_mass {S : Set ℝ} (hS : MeasurableSet S) (f : Weyl.H) :
    law f Sᶜ = ENNReal.ofReal (dist f (event hS f)^2) := by
  have he : event hS.compl f = f - event hS f := by
    apply Lp.ext
    filter_upwards [event_ae hS.compl f,Lp.coeFn_sub f (event hS f),event_ae hS f]
      with k h₁ h₂ h₃
    rw [h₁,h₂,Pi.sub_apply,h₃]
    by_cases hk : k ∈ S <;> simp [hk]
  rw [law_apply hS.compl,he,dist_eq_norm]

private theorem window_limit {S : ℕ → Set ℝ} (hm : ∀ n, MeasurableSet (S n))
    (ha : ∀ᵐ k : ℝ, ∀ᶠ n in atTop, k ∈ S n) (f : Weyl.H) :
    Tendsto (fun n => event (hm n) f) atTop (𝓝 f) := by
  have he : ∀ᵐ k : ℝ, ∀ n : ℕ, event (hm n) f k = (S n).indicator ⇑f k :=
    ae_all_iff.mpr fun n => event_ae (hm n) f
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine VolumeUVLaw.strong_of_fibre (Y := fun n => event (hm n) f) (Z := fun _ => f)
    (f := f) (fun _ => ae_of_all _ fun _ => rfl)
    (fun n => pow_le_pow_left₀ (norm_nonneg _) (event_le (hm n) f) 2) ?_
  filter_upwards [ha,he] with k hk he'
  apply tendsto_const_nhds.congr'
  filter_upwards [hk] with n hn
  simp only [he' n,indicator_of_mem hn,sub_self,norm_zero]

variable {S : ℕ → ℕ → Set ℝ}

theorem simultaneous_near (hm : ∀ j n, MeasurableSet (S j n))
    (ha : ∀ j, ∀ᵐ k : ℝ, ∀ᶠ n in atTop, k ∈ S j n) (f : Weyl.H)
    {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ → ℕ, dist f (event (MeasurableSet.iInter fun j => hm j (m j)) f) ≤ ε := by
  let w (j : ℕ) : ℝ := ε^2/2/2^j
  have hw : HasSum w (ε^2) := hasSum_geometric_two' _
  have hp (j : ℕ) : 0 < w j := by unfold w; positivity
  have hb (j : ℕ) : ∃ n, dist f (event (hm j n) f)^2 < w j := by
    have ht := ((tendsto_const_nhds (x := f)).dist (window_limit (hm j) (ha j) f)).pow 2
    rw [dist_self,zero_pow (by decide : (2:ℕ) ≠ 0)] at ht
    exact (ht.eventually_lt_const (hp j)).exists
  choose m hm' using hb
  refine ⟨m,(sq_le_sq₀ dist_nonneg he.le).mp ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ε)).mp
  rw [← discarded_mass,compl_iInter]
  refine (measure_iUnion_le _).trans ?_
  rw [← hw.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun j => (hp j).le) hw.summable]
  exact ENNReal.tsum_le_tsum fun j => by
    rw [discarded_mass (hm j (m j))]
    exact ENNReal.ofReal_le_ofReal (hm' j).le

theorem simultaneous (hm : ∀ j n, MeasurableSet (S j n))
    (ha : ∀ j, ∀ᵐ k : ℝ, ∀ᶠ n in atTop, k ∈ S j n) (f : Weyl.H) :
    ∃ g : ℕ → Weyl.H, Tendsto g atTop (𝓝 f) ∧ ∀ N, ∃ m : ℕ → ℕ,
      ∀ᵐ k : ℝ, g N k ≠ 0 → f k ≠ 0 ∧ ∀ j, k ∈ S j (m j) := by
  let T : Set Weyl.H := {x | ∃ m : ℕ → ℕ, ∀ᵐ k : ℝ, x k ≠ 0 → f k ≠ 0 ∧ ∀ j, k ∈ S j (m j)}
  have ht : f ∈ closure T := by
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨m,hM⟩ := simultaneous_near hm ha f (half_pos he)
    let hi := MeasurableSet.iInter fun j => hm j (m j)
    refine ⟨event hi f,⟨m,?_⟩,hM.trans_lt (half_lt_self he)⟩
    filter_upwards [event_ae hi f] with k hk hn
    by_cases he' : k ∈ ⋂ j, S j (m j)
    · rw [hk,indicator_of_mem he'] at hn
      exact ⟨hn,mem_iInter.mp he'⟩
    exact (hn (hk.trans (indicator_of_notMem he' _))).elim
  obtain ⟨g,hg,hlim⟩ := mem_closure_iff_seq_limit.mp ht
  exact ⟨g,hlim,hg⟩

#print axioms simultaneous_near
#print axioms simultaneous

end ADM.Gowdy.VolumeUVSlab
