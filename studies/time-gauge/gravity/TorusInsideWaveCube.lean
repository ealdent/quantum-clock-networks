import TorusInsideWaveData

/-! # A fixed 3–4–5 triangle with a nonzero cubic coefficient -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.InsideWave
open Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (band)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a d x y z : ℝ} {u : Atlas s c} {i j k : Site}

open EinsteinVertex (k₁ k₂ k₃ A₁ A₂ A₃)
open ScaleTT (waveSites wave_mem₁ wave_mem₂ wave_mem₃)
open Boundary (cube cube_mean response pm qm affine pm_eq qm_eq p_span q_span
  distinct_cross entry_ne)
open AntiWick.Infinite.Signal (third third_cont)
open LatticeAtlas (envelope_pos)

/-- One polarization per ray. The two incoming arguments may occur in either order. -/
structure Triad (i j k : Site) : Prop where
  incoming : (i.1.val = k₁ 1 ∧ j.1.val = k₂ 1) ∨ (i.1.val = k₂ 1 ∧ j.1.val = k₁ 1)
  outgoing : k.1.val = -k₃ 1

theorem Triad.closed (t : Triad i j k) : i.1.val + j.1.val = k.1.val := by
  rw [t.outgoing,← eq_neg_iff_add_eq_zero.mpr (EinsteinVertex.triangle 1)]
  rcases t.incoming with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> rw [hi,hj]
  exact add_comm _ _

theorem Triad.distinct (t : Triad i j k) : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have ne (p q : Site) (h : p.1.val ≠ q.1.val) : p ≠ q := fun e => h (congrArg (·.1.val) e)
  rcases t.incoming with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;>
    refine ⟨ne _ _ ?_,ne _ _ ?_,ne _ _ ?_⟩ <;>
    simp only [hi,hj,t.outgoing] <;> intro e <;>
    have h := congrArg (fun v : LatticeTT.Lattice => (v 0,v 1)) e <;>
    norm_num [k₁,k₂,k₃] at h

/-- Coefficient of the alternating sum, including all three factors of two. -/
def leading (u : Atlas s c) (i j k : Site) : ℝ :=
  8 * response u i j k (s,0,0)

private theorem leading_ne
    (h : third u.hw (s,0,0) (Boundary.P i) (Boundary.P j) (Boundary.Q k) ≠ 0) :
    leading u i j k ≠ 0 := by
  simp only [leading,response,pm_eq,qm_eq,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  exact mul_ne_zero (by norm_num) (mul_ne_zero (envelope_pos _).ne'
    (mul_ne_zero (envelope_pos _).ne' (mul_ne_zero (envelope_pos _).ne' h)))

/-- Keep the actual rays when extracting the nonvanishing entry. -/
theorem triangle (u : Atlas s c) : ∃ i j k, Triad i j k ∧ leading u i j k ≠ 0 := by
  let hn : 0 < 1 := Nat.zero_lt_one
  let hS : waveSites 1 hn ⊆ waveSites 1 hn := Finset.Subset.refl _
  have hp := p_span _ (wave_mem₁ hn hS) A₁
  have hq := p_span _ (wave_mem₂ hn hS) A₂
  have hk := q_span _ (wave_mem₃ hn hS) A₃
  rcases distinct_cross hn hS u with h | h
  · obtain ⟨x,y,z,h⟩ := entry_ne (D:=third u.hw (s,0,0)) hp hq hk h
    exact ⟨_,_,_,⟨.inl ⟨rfl,rfl⟩,rfl⟩,leading_ne h⟩
  · obtain ⟨x,y,z,h⟩ := entry_ne (D:=third u.hw (s,0,0)) hq hp hk h
    exact ⟨_,_,_,⟨.inr ⟨rfl,rfl⟩,rfl⟩,leading_ne h⟩

/-- The intermediate point lies within |d| of the origin in the weakened chart. -/
theorem cube_value (ha : Window u a) (hij : i ≠ j) (k : Site) (hd : |d| ≤ a) :
    ∃ w ∈ domain s |d|, cube (energy u i j k d) = (8 * response u i j k w) * d^3 := by
  let X := d • weaken (pm i)
  let Y := d • weaken (pm j)
  let Z := d • weaken (qm k)
  let F := affine (s,0,0) X Y Z
  have he (x y z : ℝ) : weaken (datum s i j k d x y z) = F x y z :=
    weak_eq s i j k d x y z
  have hm (x y z : ℝ) (hx : band x) (hy : band y) (hz : band z) : F x y z ∈ domain s |d| := by
    rw [← he]
    exact weaken_mem (datum_mem s hij k le_rfl hx hy hz)
  have hg : energy u i j k d = fun x y z => u.hw (F x y z) :=
    funext fun x => funext fun y => funext fun z => congrArg u.hw (he x y z)
  obtain ⟨x,y,z,hx,hy,hz,h⟩ := cube_mean (H:=u.hw) (s,0,0) X Y Z
    fun r t v hr ht hv => (u.analytic_hw (ha.inside _
      (Metric.closedBall_subset_closedBall hd (hm r t v hr ht hv)))).contDiffAt
  refine ⟨F x y z,hm x y z hx hy hz,?_⟩
  rw [hg,h]
  simp only [response,F,X,Y,Z,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem cube_limit (ha : Window u a) (hij : i ≠ j) (k : Site) :
    Tendsto (fun d => cube (energy u i j k d) / d^3) (𝓝[≠] 0) (𝓝 (leading u i j k)) := by
  have hx : ContDiffAt ℝ 3 u.hw (s,0,0) := (u.analytic_hw u.near.self_of_nhds).contDiffAt
  have hc : ContinuousAt (response u i j k) (s,0,0) :=
    (((third_cont hx).clm_apply continuousAt_const).clm_apply continuousAt_const).clm_apply
      continuousAt_const
  have hf : ContinuousAt (fun w => 8 * response u i j k w) (s,0,0) := continuousAt_const.mul hc
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hf ε hε
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds 0 (lt_min ha.pos hδ))] with d hd h
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,lt_min_iff] at h
  obtain ⟨w,hw,he⟩ := cube_value ha hij k h.1.le
  have hn : d ≠ 0 := hd
  rw [he,mul_div_cancel_right₀ _ (pow_ne_zero 3 hn)]
  exact hh (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) h.2)

/-- A single experiment at a strictly interior amplitude. -/
structure Test (u : Atlas s c) (a : ℝ) (i j k : Site) (d : ℝ) : Prop where
  window : Window u a
  triad : Triad i j k
  pos : 0 < d
  small : d < a/4
  signed : 0 < leading u i j k * cube (energy u i j k d)

theorem Test.ij (t : Test u a i j k d) : i ≠ j := t.triad.distinct.1
theorem Test.ik (t : Test u a i j k d) : i ≠ k := t.triad.distinct.2.1
theorem Test.jk (t : Test u a i j k d) : j ≠ k := t.triad.distinct.2.2
theorem Test.nonzero (t : Test u a i j k d) : cube (energy u i j k d) ≠ 0 :=
  right_ne_zero_of_mul t.signed.ne'
theorem Test.coefficient (t : Test u a i j k d) : leading u i j k ≠ 0 :=
  left_ne_zero_of_mul t.signed.ne'

theorem eventually_test (ha : Window u a) (t : Triad i j k) (hn : leading u i j k ≠ 0) :
    ∀ᶠ d in 𝓝[>] 0, Test u a i j k d := by
  have h := (cube_limit ha t.distinct.1 k).mono_left (nhdsGT_le_nhdsNE _)
  have hp := (h.const_mul (leading u i j k)).eventually (lt_mem_nhds (mul_self_pos.mpr hn))
  have hs : 0 < a/4 := by linarith [ha.pos]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs),hp]
    with d hd hd' he
  refine ⟨ha,t,hd,hd',?_⟩
  change 0 < leading u i j k * (cube (energy u i j k d) / d^3) at he
  rw [← mul_div_assoc] at he
  exact (div_pos_iff_of_pos_right (pow_pos hd 3)).mp he

theorem exists_test (ha : Window u a) {ε : ℝ} (hε : 0 < ε) :
    ∃ i j k d, d < ε ∧ Test u a i j k d := by
  obtain ⟨i,j,k,t,hn⟩ := triangle u
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), d < ε := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)
  exact ⟨i,j,k,(he.and (eventually_test ha t hn)).exists⟩

#print axioms Triad.closed
#print axioms Triad.distinct
#print axioms triangle
#print axioms cube_value
#print axioms cube_limit
#print axioms Test.nonzero
#print axioms eventually_test
#print axioms exists_test
end ADM.Quantum.TorusAtlas.Clip.InsideWave
