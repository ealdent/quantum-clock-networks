import TorusOrbitEnergyStaticGauge

/-! # Dyadic defects of fields vanishing at the homogeneous center -/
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

def halfStep (f : ChartState → R) (d : ChartState) := f (ttRay (1/2) d) - (1/2:ℝ) • f d

structure HalfJet (s a : ℝ) (n : ℕ) (f : ChartState → R) : Prop where
  small : JetBound s a 7 f
  defect : JetBound s a n (halfStep f)

theorem JetBound.origin (h : JetBound s a 7 f) (hd : d ∈ domain s a) : f (ttRay 0 d) = 0 := by
  obtain ⟨C,_,hc⟩ := h.of_cap
  apply TorusSpace.eval_ext
  intro x
  have h0 : radiusTT (ttRay 0 d) = 0 := by
    rw [radiusTT,size_scale le_rfl,zero_mul,Real.zero_rpow (by norm_num)]
  have he := hc _ (ttRay_mem (t:=0) (by norm_num) hd) x
  rw [h0,zero_pow (by decide : 7 ≠ 0),mul_zero,abs_nonpos_iff] at he
  rw [map_zero,he]

theorem HalfJet.taylor (h : HalfJet s a n f) (hn : 10 ≤ n) : TaylorJet s a f := by
  refine ⟨h.small.mono (by decide),h.small.congr ?_,?_⟩
  · intro d hd
    rw [deviation,h.small.origin hd,sub_zero]
  apply ((h.defect.mono hn).scale (-2)).congr
  intro d hd
  rw [secondDiff,halfStep,h.small.origin hd]
  apply TorusSpace.eval_ext
  intro x
  simp only [map_add,map_sub,map_zero,map_smul,smul_eq_mul]
  ring

theorem HalfJet.add (hf : HalfJet s a n f) (hg : HalfJet s a n g) :
    HalfJet s a n (fun d => f d + g d) := by
  refine ⟨hf.small.add hg.small,(hf.defect.add hg.defect).congr ?_⟩
  intros; simp only [halfStep,smul_add]; abel

theorem HalfJet.sub (hf : HalfJet s a n f) (hg : HalfJet s a n g) :
    HalfJet s a n (fun d => f d - g d) := by
  refine ⟨hf.small.sub hg.small,(hf.defect.sub hg.defect).congr ?_⟩
  intros; simp only [halfStep,smul_sub]; abel

theorem HalfJet.der (hf : HalfJet s a n f) (i : I) :
    HalfJet s a n (fun d => chart.d i (f d)) := by
  refine ⟨hf.small.d i,(hf.defect.d i).congr ?_⟩
  intros; simp only [halfStep,map_sub,Derivation.map_smul]

theorem HalfJet.sum {ι : Type} {A : ChartState → ι → R} (S : Finset ι)
    (h : ∀ j ∈ S, HalfJet s a n (fun d => A d j)) :
    HalfJet s a n (fun d => ∑ j ∈ S, A d j) := by
  refine ⟨JetBound.sum _ (fun j hj => (h j hj).small),?_⟩
  apply (JetBound.sum (A:=fun d j => halfStep (fun z => A z j) d) S
    (fun j hj => (h j hj).defect)).congr
  intros
  simp only [halfStep,Finset.smul_sum,Finset.sum_sub_distrib]

theorem HalfJet.quadratic (h : JetBound s a 14 f) : HalfJet s a 14 f :=
  ⟨h.mono (by decide),(h.ray (by norm_num : (1/2:ℝ) ∈ Icc 0 1)).sub (h.scale _)⟩

theorem HalfJet.mul (hf : HalfJet s a n f) (hg : JetBound s a 0 g)
    (hv : JetBound s a 7 (deviation g)) (hn : n ≤ 14) :
    HalfJet s a n (fun d => f d * g d) := by
  refine ⟨hf.small.mul hg,?_⟩
  have hh := hf.defect.mul (hg.ray (by norm_num : (1/2:ℝ) ∈ Icc 0 1))
  have ht := (hv.ray (by norm_num : (1/2:ℝ) ∈ Icc 0 1)).sub hv
  apply (hh.add (((hf.small.scale (1/2)).mul ht).mono hn)).congr
  intros
  simp only [halfStep,deviation,ttRay_mul,zero_mul,← smul_mul_assoc]
  ring

#print axioms JetBound.origin
#print axioms HalfJet.taylor
#print axioms HalfJet.mul
end ADM.Quantum.Osgood
