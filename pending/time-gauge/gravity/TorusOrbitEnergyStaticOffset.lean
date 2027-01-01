import TorusOrbitEnergyStatic
import TorusOrbitEnergy

/-! # Rescaling directions about a static background -/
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

/-- The larger window is used for the analytic comparison of slopes.
The Hamiltonian keeps the prescribed clipping radius a. -/
structure Margin (u : Atlas s c) (a : ℝ) (e : Hom) : Prop where
  wide : Window u (3*a)
  small : ‖e‖ ≤ a/4

theorem Margin.pos (m : Margin u a e) : 0 < a := by linarith [m.wide.pos]

theorem Margin.window (m : Margin u a e) : Window u a :=
  ⟨m.pos,fun d hd => m.wide.inside d (Metric.closedBall_subset_closedBall
    (by linarith [m.pos]) hd)⟩

def offset (e : Hom) (d : ChartState) : ChartState :=
  (d.1,(e,0)+(2:ℝ) • d.2.1, (2:ℝ) • d.2.2)

def retreat (e : Hom) (d : ChartState) : ChartState :=
  (d.1,(1/2:ℝ) • (d.2.1-(e,0)), (1/2:ℝ) • d.2.2)

theorem offset_retreat (e : Hom) (d : ChartState) : offset e (retreat e d) = d := by
  simp only [offset,retreat,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul,add_sub_cancel]

theorem Margin.offset_mem (m : Margin u a e) (hd : d ∈ domain s a) :
    offset e d ∈ domain s (3*a) := by
  obtain ⟨h,hx,hp⟩ := domain_iff.mp hd
  rw [domain_iff]
  simp only [offset,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,zero_add]
  have he := (norm_add_le e ((2:ℝ) • d.2.1.1)).trans
    (add_le_add_left (show ‖(2:ℝ) • d.2.1.1‖ ≤ 2*a by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      gcongr; exact hx.1) ‖e‖)
  simp only [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩ <;> linarith [m.pos,m.small,hx.2,hp.1,hp.2]

theorem Margin.retreat_mem (m : Margin u a e) (hd : d ∈ domain s a) :
    retreat e d ∈ domain s a := by
  obtain ⟨h,hx,hp⟩ := domain_iff.mp hd
  rw [domain_iff]
  simp only [retreat,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,sub_zero,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine ⟨h,⟨?_,?_⟩,?_,?_⟩ <;>
    linarith [m.pos,m.small,hx.1,hx.2,hp.1,hp.2,norm_sub_le d.2.1.1 e]

theorem Margin.inside (m : Margin u a e) (hd : d ∈ domain s a) :
    Ball s u.t (offset e d) := m.wide.inside _ (m.offset_mem hd)

theorem JetBound.offset (hf : JetBound s (3*a) 0 f) (m : Margin u a e) :
    JetBound s a 0 (fun d => f (Osgood.offset e d)) := by
  intro js
  obtain ⟨B,hB,h⟩ := hf js
  exact ⟨B,hB,fun d hd x => by simpa only [pow_zero] using h _ (m.offset_mem hd) x⟩

theorem offset_zero (e : Hom) (d : ChartState) :
    offset e (ttRay 0 d) = staticState d.1 e := by simp [offset,ttRay,staticState]

#print axioms Margin.offset_mem
#print axioms Margin.retreat_mem
#print axioms JetBound.offset
end ADM.Quantum.Osgood
