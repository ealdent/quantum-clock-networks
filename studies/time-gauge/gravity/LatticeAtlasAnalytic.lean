import LatticeAtlasPointwise

/-! # Analytic inverse sine coordinates everywhere in the open weighted ball

A sequence need not be near a single constant. Cover its compact scalar
range and splice the local lifts by bounded coordinate projections. -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open TensorForm (Index K vector amplitude)
open LatticeTT (pol)
variable {s c t : ℝ} {d : State}

open scoped Classical

def mask (x : Sequence) (S : Set ℝ) : Sequence :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun i => if x i ∈ S then 1 else 0,continuous_of_discreteTopology⟩ 1 (by
      intro i j
      change dist (if x i ∈ S then (1:ℝ) else 0) (if x j ∈ S then 1 else 0) ≤ 1
      split <;> split <;> norm_num [Real.dist_eq])

def splice (x : Sequence) (S : Set ℝ) (y z : Sequence) := mask x S * (y-z) + z

theorem splice_apply (x : Sequence) (S : Set ℝ) (y z : Sequence) (i : Index) :
    splice x S y z i = if x i ∈ S then y i else z i := by
  change (if x i ∈ S then (1:ℝ) else 0) * (y i-z i) + z i = _
  split <;> simp

theorem splice_smooth {g h : Sequence → Sequence} {x : Sequence} (S : Set ℝ)
    (hg : ContDiffAt ℝ ω g x) (hh : ContDiffAt ℝ ω h x) :
    ContDiffAt ℝ ω (fun y => splice x S (g y) (h y)) x :=
  (contDiffAt_const.mul (hg.sub hh)).add hh

theorem compact_analytic {f : ℝ → ℝ} {F : Sequence → Sequence}
    (ev : ∀ x i, F x i = f (x i)) (x : Sequence) {S : Set ℝ} (hS : IsCompact S)
    (hx : ∀ i, x i ∈ S) (hf : ∀ a ∈ S, AnalyticAt ℝ f a) :
    ContDiffAt ℝ ω F x := by
  let P := fun T : Set ℝ => ∃ G : Sequence → Sequence, ContDiffAt ℝ ω G x ∧
    ∀ i, x i ∈ T → ∀ y, G y i = F y i
  have e : P S := by
    apply hS.induction_on (p:=P)
    · exact ⟨id,contDiffAt_id,fun _ h => h.elim⟩
    · rintro U V h ⟨g,hg,he⟩
      exact ⟨g,hg,fun i hi => he i (h hi)⟩
    · rintro U V ⟨g,hg,ge⟩ ⟨h,hh,he⟩
      refine ⟨_,splice_smooth U hg hh,fun i hi y => ?_⟩
      rw [splice_apply]
      split
      · exact ge i ‹_› y
      · exact he i (hi.resolve_left ‹_›) y
    · intro a ha
      have near := (coordinate_analytic ev (hf a ha)).eventually_analyticAt
      obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp near
      let T := Metric.ball a (r/2)
      let g := fun y => splice x T y (uniform a)
      have gmem : g x ∈ Metric.ball (uniform a) r := by
        rw [Metric.mem_ball,dist_eq_norm]
        refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le
          (show 0 ≤ r/2 by positivity)).mpr ?_) (by linarith)
        intro i
        rw [BoundedContinuousFunction.sub_apply]
        change ‖splice x T x (uniform a) i - (uniform a) i‖ ≤ r/2
        rw [splice_apply]
        split
        · rw [← dist_eq_norm]
          exact (Metric.mem_ball.mp ‹x i ∈ T›).le
        · rw [sub_self,norm_zero]
          positivity
      have ga : ContDiffAt ℝ ω g x := splice_smooth T contDiffAt_id contDiffAt_const
      refine ⟨T,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a (by positivity)),
        _,(hs gmem).contDiffAt.comp x ga,fun i hi y => ?_⟩
      change F (splice x T y (uniform a)) i = F y i
      rw [ev,ev,splice_apply,if_pos hi]
  obtain ⟨g,hg,he⟩ := e
  have eq : g = F := by
    funext y
    ext i
    exact he i (hx i) y
  exact eq ▸ hg

theorem angles_analytic {x : Sequence} (ht : 0 < t) (hx : ‖x‖ < t) :
    ContDiffAt ℝ ω (angles t) x := by
  refine compact_analytic (f := fun a => Real.arcsin (a/t)) (fun _ _ => rfl) x
    (isCompact_Icc (a := -‖x‖) (b := ‖x‖)) (fun i => abs_le.mp (x.norm_coe_le_norm i)) ?_
  intro a ha
  have he := (abs_le.mpr ha).trans_lt hx
  exact ((analytic_arc ht he).comp a (contDiffAt_id.div_const t)).analyticAt

theorem Ball.analytic (h : Ball s t d) : ContDiffAt ℝ ω (param s t) d := by
  exact ((analytic_arc h.radius h.scale).comp d
    ((contDiffAt_fst.neg.exp.sub contDiffAt_const).div_const t)).prodMk
    (((angles_analytic h.radius h.x).comp d (contDiffAt_fst.comp d contDiffAt_snd)).prodMk
      ((angles_analytic h.radius h.p).comp d (contDiffAt_snd.comp d contDiffAt_snd)))

theorem Ball.nhds (h : Ball s t d) : ∀ᶠ v in 𝓝 d, Ball s t v := by
  have g : Continuous (fun d : State => |Real.exp (-d.1)-Real.exp (-s)|) := by fun_prop
  have x : Continuous (fun d : State => ‖d.2.1‖) := by fun_prop
  have p : Continuous (fun d : State => ‖d.2.2‖) := by fun_prop
  filter_upwards [g.continuousAt.eventually (gt_mem_nhds h.scale),
    x.continuousAt.eventually (gt_mem_nhds h.x), p.continuousAt.eventually (gt_mem_nhds h.p)]
    with y hy hx hp
  exact ⟨h.radius,hy,hx,hp⟩

#print axioms compact_analytic
#print axioms Ball.analytic
end ADM.Quantum.LatticeAtlas
