import TorusOrbitEnergyStaticVolume

/-! # The curvature midpoint defect is quadratic even for an anisotropic metric -/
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

theorem HalfJet.congr (hf : HalfJet s a n f) (he : ∀ d ∈ domain s a, f d = g d) :
    HalfJet s a n g := by
  refine ⟨hf.small.congr he,hf.defect.congr ?_⟩
  intro d hd
  rw [halfStep,halfStep,he d hd,he _ (ttRay_mem (t:=1/2) (by norm_num) hd)]

theorem HalfJet.left (hg : TaylorJet s a g) (hf : HalfJet s a n f) (hn : n ≤ 14) :
    HalfJet s a n (fun d => g d * f d) :=
  (hf.mul hg.uniform hg.variation hn).congr (fun _ _ => mul_comm _ _)

variable (M : Margin u a e)
include M

theorem static_kind (k i j : I) :
    HalfJet s a 14 (fun d => firstKind chart (Quantum.g (u.core (offset e d))).q k i j) := by
  refine ⟨(offset_kind M k i j).seven (by decide),JetBound.zero.congr ?_⟩
  intro d hd
  have hu (l i j : I) : chart.d l (TorusModuli.uniform e i j) = 0 := by
    simp [TorusModuli.uniform,Derivation.map_smul]
  have ha := ttRay_mem (t:=1/2) (by norm_num) hd
  have he : u.X (ttRay (1/2) d) = (1/2:ℝ) • u.X d := by
    rw [u.X_eq (M.window.inside _ ha),u.X_eq (M.window.inside _ hd)]
    exact map_smul frame _ _
  simp only [halfStep,u.metric,kind_flat,M.X_offset ha,M.X_offset hd,he]
  apply TorusSpace.eval_ext
  intro x
  simp only [firstKind,Pi.add_apply,Pi.smul_apply,map_add,hu,Derivation.map_smul,map_zero,
    map_mul,map_smul,map_sub,smul_eq_mul]
  ring

theorem static_G (k i j : I) :
    HalfJet s a 14 (fun d => (Quantum.g (u.core (offset e d))).G k i j) := by
  change HalfJet _ _ _ (fun d => ∑ l, (Quantum.g (u.core (offset e d))).b k l *
    firstKind chart (Quantum.g (u.core (offset e d))).q l i j)
  exact HalfJet.sum _ fun l _ => HalfJet.left (offset_b_taylor M k l) (static_kind M l i j) le_rfl

theorem static_ricci (i j : I) :
    HalfJet s a 14 (fun d => ricci chart (Quantum.g (u.core (offset e d))).G i j) := by
  let G := fun d => (Quantum.g (u.core (offset e d))).G
  have ht (k : I) : HalfJet s a 14 (fun d => trace (G d) k) :=
    HalfJet.sum Finset.univ fun l _ => static_G M l k l
  simp only [ricci,Pi.sub_apply,Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,dT,jac]
  refine HalfJet.sub (HalfJet.sum _ fun k _ => ?_) ((ht j).der i)
  exact (((static_G M k i j).der k).add
    (HalfJet.quadratic ((ht k).small.mul (static_G M k i j).small))).sub
    (HalfJet.sum _ fun l _ => HalfJet.quadratic
      ((static_G M k i l).small.mul (static_G M l k j).small))

theorem static_R :
    HalfJet s a 14 (fun d => (Quantum.g (u.core (offset e d))).v *
      (Quantum.g (u.core (offset e d))).ric) := by
  refine HalfJet.left (offset_v_taylor M) ?_ le_rfl
  change HalfJet s a 14 (fun d => pair (Quantum.g (u.core (offset e d))).b
    (ricci chart (Quantum.g (u.core (offset e d))).G))
  unfold pair
  exact HalfJet.sum _ fun i _ => HalfJet.sum _ fun j _ =>
    HalfJet.left (offset_b_taylor M i j) (static_ricci M i j) le_rfl

#print axioms static_kind
#print axioms static_R
end ADM.Quantum.Osgood
