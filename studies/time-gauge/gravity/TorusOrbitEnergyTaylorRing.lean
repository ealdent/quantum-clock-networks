import TorusOrbitEnergyTaylor

/-! # Products and exact homogeneous profiles -/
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


theorem TaylorJet.mul (hf : TaylorJet s a f) (hg : TaylorJet s a g) :
    TaylorJet s a (fun d => f d * g d) := by
  have h₀ := hf.uniform.ray (t:=0) (by norm_num)
  have g₀ := hg.uniform.ray (t:=0) (by norm_num)
  refine ⟨hf.uniform.mul hg.uniform,
    ((hf.variation.mul hg.uniform).add (h₀.mul hg.variation)).congr ?_,?_⟩
  · intros; unfold deviation; ring
  have h₁ := (hf.defect.mul g₀).add (h₀.mul hg.defect)
  have h₂ := (hf.variation.mul hg.variation).mono (show 10 ≤ 7+7 by decide)
  have h₃ := h₂.ray (t:=1/2) (by norm_num)
  apply (((h₁.add h₂).sub h₃).sub h₃).congr
  intro d _
  simp only [secondDiff,deviation,ttRay_mul,zero_mul]
  ring

theorem TaylorJet.const (v : R) : TaylorJet s a (fun _ => v) := by
  refine ⟨JetBound.const v,JetBound.zero.congr ?_,JetBound.zero.congr ?_⟩
  · intros; simp [deviation]
  intros; simp [secondDiff]

theorem TaylorJet.one : TaylorJet s a (fun _ => 1) := TaylorJet.const _
theorem TaylorJet.zero : TaylorJet s a (fun _ => 0) := TaylorJet.const _

theorem TaylorJet.pow (hf : TaylorJet s a f) (n : ℕ) :
    TaylorJet s a (fun d => f d ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (TaylorJet.one (s:=s) (a:=a))
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem TaylorJet.of_small (hf : JetBound s a 10 f) : TaylorJet s a f := by
  have h₀ := hf.ray (t:=0) (by norm_num)
  have h₁ := hf.ray (t:=1/2) (by norm_num)
  exact ⟨hf.mono (by decide),(hf.sub h₀).mono (by decide),((hf.sub h₁).sub h₁).add h₀⟩

theorem TaylorJet.of_linear (hf : JetBound s a 7 f)
    (he : ∀ t ∈ Icc (0:ℝ) 1, ∀ d ∈ domain s a, f (ttRay t d) = t • f d) :
    TaylorJet s a f := by
  refine ⟨hf.mono (by decide),hf.congr ?_,JetBound.zero.congr ?_⟩
  · intro d hd
    rw [deviation,he 0 (by norm_num) _ hd,zero_smul,sub_zero]
  intro d hd
  rw [secondDiff,he 0 (by norm_num) _ hd,he (1/2) (by norm_num) _ hd,zero_smul]
  apply TorusSpace.eval_ext
  intro x
  simp only [map_sub,map_add,map_smul,smul_eq_mul,map_zero]
  ring

#print axioms TaylorJet.mul
#print axioms TaylorJet.of_small
#print axioms TaylorJet.of_linear
end ADM.Quantum.Osgood
