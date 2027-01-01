import TorusOrbitEnergyStaticMomentum

/-! # The exact gauge equation for the dyadic remainder -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {m n k : ℕ} {f g h : ChartState → R}
open LatticeChart (scalarEq vectorEq)
open LatticeLift (kin flux pair_rate flux_left flux_scale_right)
open TorusMetric (normal bend drift)

open TorusLapse (output output_eq lie_shift_sub free_difference)

def middleSource (c : ℝ) (A A' B B' : Tensor R) (f : R) (X : Vec R) :=
  (-4/c:ℝ) • (B' - (1/2:ℝ) • B) + (1/2:ℝ) •
    (f • ((A'-A) + (-2/c:ℝ) • (B'-B)) + lie chart X (A'-A))

theorem middle_output (c : ℝ) (A A' B B' : Tensor R) (f g : R) (X Y : Vec R) :
    output A' (middleSource c A A' B B' f X) (A' + (-2/c:ℝ) • B')
      (g - (1/2:ℝ) • f) (Y - (1/2:ℝ) • X) =
    output A' ((-4/c:ℝ) • B') (A' + (-2/c:ℝ) • B') g Y -
      (1/2:ℝ) • output A ((-4/c:ℝ) • B) (A + (-2/c:ℝ) • B) f X := by
  have h₁ (P : Tensor R) : lie chart ((1/2:ℝ) • X) P = (1/2:ℝ) • lie chart X P := by
    funext i j
    simp only [lie,Pi.smul_apply,Derivation.map_smul,smul_mul_assoc,mul_smul_comm,
      Finset.smul_sum,smul_add]
  have h₂ : lie chart X (A'-A) = lie chart X A' - lie chart X A := by
    funext i j
    simp only [lie,Pi.sub_apply,map_sub,mul_sub,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    abel
  funext i j
  apply TorusSpace.eval_ext
  intro x
  simp only [output_eq,middleSource,lie_shift_sub,h₁,h₂,Pi.smul_apply,Pi.sub_apply,
    Pi.add_apply,map_add,map_sub,map_smul,smul_eq_mul,map_mul]
  ring

def halfSource (b : Gauge u) (e : Hom) (d : ChartState) :=
  middleSource c (u.X (offset e d)) (u.X (offset e (middle d)))
    (shiftDrift u (offset e d)) (shiftDrift u (offset e (middle d)))
    (traceGauge b (offset e d)) (b.shift (offset e d))

theorem halfSource_free (M : Margin u a e) (b : Gauge u) (hd : d ∈ domain s a) :
    let d' := offset e (middle d)
    LatticeAtlas.Free (output (u.X d') (halfSource b e d)
      (u.X d' + (-2/c:ℝ) • shiftDrift u d')
      (traceGauge b d' - (1/2:ℝ) • traceGauge b (offset e d))
      (b.shift d' - (1/2:ℝ) • b.shift (offset e d))) := by
  intro d'
  rw [halfSource,show d'=offset e (middle d) from rfl,middle_output,
    ← shiftDrift_eq,← shiftDrift_eq]
  exact free_difference (b.isFree (M.inside (middle_mem hd))) ((b.isFree (M.inside hd)).scale _)

theorem halfSource_small (M : Margin u a e) (b : Gauge u) (i j : I) :
    JetBound s a 13 (fun d => halfSource b e d i j) := by
  let X := fun d => b.shift (offset e d)
  let H := fun d => u.X (offset e (middle d)) - u.X (offset e d)
  have hx (i : I) : JetBound s a 7 (fun d => X d i) :=
    ((offset_gauge M b).2 i).seven (by decide)
  have hh (i j : I) : JetBound s a 7 (fun d => H d i j) := (offset_X_taylor M i j).change
  have hg := offset_drift_half M i j
  have ht := ((offset_gauge M b).1.seven (by decide)).mul
    ((hh i j).add (((hg.small.ray (t:=1/2) (by norm_num)).sub hg.small).scale (-2/c)))
  have hs := (ht.add (lie_jets (A:=X) (B:=H) hx hh i j)).mono (show 13 ≤ 14 by decide)
  exact (hg.defect.scale (-4/c)).add (hs.scale (1/2))

#print axioms middle_output
#print axioms halfSource_free
#print axioms halfSource_small
end ADM.Quantum.Osgood
