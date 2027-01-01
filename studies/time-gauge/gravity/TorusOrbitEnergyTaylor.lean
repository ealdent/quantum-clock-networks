import TorusOrbitEnergyRay

/-! # A first-order Taylor calculus compatible with all spatial derivatives -/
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
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {a s c : ℝ} {u : Atlas s c} {w : Window u a}
  {m n k : ℕ} {f g h : ChartState → R}


def deviation (f : ChartState → R) (d : ChartState) := f d - f (ttRay 0 d)
def secondDiff (f : ChartState → R) (d : ChartState) :=
  f d - f (ttRay (1/2) d) - f (ttRay (1/2) d) + f (ttRay 0 d)

structure TaylorJet (s a : ℝ) (f : ChartState → R) : Prop where
  uniform : JetBound s a 0 f
  variation : JetBound s a 7 (deviation f)
  defect : JetBound s a 10 (secondDiff f)

theorem TaylorJet.congr (hf : TaylorJet s a f) (he : ∀ d ∈ domain s a, f d = g d) :
    TaylorJet s a g := by
  refine ⟨hf.uniform.congr he,hf.variation.congr ?_,hf.defect.congr ?_⟩
  · intro d hd
    rw [deviation,deviation,he d hd,he _ (ttRay_mem (t:=0) (by norm_num) hd)]
  intro d hd
  rw [secondDiff,secondDiff,he d hd,he _ (ttRay_mem (t:=0) (by norm_num) hd),
    he _ (ttRay_mem (t:=1/2) (by norm_num) hd)]

theorem TaylorJet.add (hf : TaylorJet s a f) (hg : TaylorJet s a g) :
    TaylorJet s a (fun d => f d + g d) := by
  refine ⟨hf.uniform.add hg.uniform,(hf.variation.add hg.variation).congr ?_,
    (hf.defect.add hg.defect).congr ?_⟩
  · intros; unfold deviation; ring
  intros; unfold secondDiff; ring

theorem TaylorJet.d (hf : TaylorJet s a f) (i : I) :
    TaylorJet s a (fun d => chart.d i (f d)) := by
  refine ⟨hf.uniform.d i,(hf.variation.d i).congr ?_,(hf.defect.d i).congr ?_⟩
  · intros; simp only [deviation,map_sub]
  intros; simp only [secondDiff,map_add,map_sub]

theorem TaylorJet.scaled (hf : TaylorJet s a f) (A : ℝ → ℝ)
    (hA : ∃ B, ∀ d ∈ domain s a, |A d.1| ≤ B) :
    TaylorJet s a (fun d => A d.1 • f d) := by
  have h : ∃ B, ∀ d ∈ domain s a, |(fun y : ChartState => A y.1) d| ≤ B := hA
  refine ⟨hf.uniform.scaled h,(hf.variation.scaled h).congr ?_,(hf.defect.scaled h).congr ?_⟩
  · intros; simp only [deviation,ttRay,smul_sub]
  intros; simp only [secondDiff,ttRay,smul_add,smul_sub]

theorem TaylorJet.scale (hf : TaylorJet s a f) (t : ℝ) :
    TaylorJet s a (fun d => t • f d) :=
  hf.scaled (fun _ => t) ⟨|t|,fun _ _ => le_rfl⟩

theorem TaylorJet.exp (hf : TaylorJet s a f) (r : ℝ) :
    TaylorJet s a (fun d => Real.exp (r*d.1) • f d) :=
  hf.scaled (fun v => Real.exp (r*v)) (exp_scale_limit s a r)

theorem TaylorJet.neg (hf : TaylorJet s a f) :
    TaylorJet s a (fun d => -f d) := by simpa using hf.scale (-1)

theorem TaylorJet.sub (hf : TaylorJet s a f) (hg : TaylorJet s a g) :
    TaylorJet s a (fun d => f d - g d) := by simp only [sub_eq_add_neg]; exact hf.add hg.neg

#print axioms TaylorJet.add
#print axioms TaylorJet.d
#print axioms TaylorJet.exp
end ADM.Quantum.Osgood
