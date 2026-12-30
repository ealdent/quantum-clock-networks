import LatticeExactAmplitude
import LatticeExactProduct

/-! # Uniform Fourier bounds on a neighbourhood of zero amplitude -/
noncomputable section
namespace ADM.Quantum.LatticeExact
open TorusSpace Wheeler Filter LocalHessian
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

open LatticeLift
variable {h : Tensor R} {F G : ℝ → R}

def Bounded (F : ℝ → R) :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ δ in 𝓝 (0:ℝ), Cost (fun s => F (amp δ s)) b

theorem Bounded.fixed {a : R} (ha : Trig a) : Bounded (fun _ => a) := by
  obtain ⟨b,hb⟩ := Cost.fixed ha
  exact ⟨b+1,by linarith [Cost.nonneg hb],Eventually.of_forall (fun _ => hb.mono (by linarith))⟩

theorem Bounded.congr (hf : Bounded F) (e : F =ᶠ[𝓝 0] G) : Bounded G := by
  obtain ⟨b,hb,h⟩ := hf
  refine ⟨b,hb,?_⟩
  filter_upwards [h,amp_near e] with δ hd he
  exact (funext he : (fun s => F (amp δ s)) = (fun s => G (amp δ s))) ▸ hd

theorem Bounded.add (hf : Bounded F) (hg : Bounded G) : Bounded (fun t => F t + G t) := by
  obtain ⟨a,ha,u⟩ := hf
  obtain ⟨b,hb,v⟩ := hg
  refine ⟨a+b,add_pos ha hb,?_⟩
  filter_upwards [u,v] with δ h1 h2
  exact h1.add h2

theorem Bounded.mul (hf : Bounded F) (hg : Bounded G) : Bounded (fun t => F t * G t) := by
  obtain ⟨a,ha,u⟩ := hf
  obtain ⟨b,hb,v⟩ := hg
  refine ⟨a*b,mul_pos ha hb,?_⟩
  filter_upwards [u,v] with δ h1 h2
  exact h1.mul h2

def param (δ s : ℝ) : R := amp δ s • (1:R)

theorem param_cost (δ : ℝ) : Cost (param δ) (|δ| * Real.exp 1) := by
  have e : param δ = δ • (fun s => Real.sin s • (1:R)) := by
    funext s
    rw [param,amp,mul_smul,Pi.smul_apply]
  rw [e]
  exact Cost.sine.scale δ

theorem param_limit : Tendsto (fun δ : ℝ => |δ| * Real.exp 1) (𝓝 0) (𝓝 0) := by
  simpa using (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).abs.mul_const (Real.exp 1)

theorem Bounded.param : Bounded (fun t => t • (1:R)) := by
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [param_limit.eventually (gt_mem_nhds zero_lt_one)] with δ hδ
  exact (param_cost δ).mono hδ.le

#print axioms Bounded.fixed
#print axioms Bounded.congr
#print axioms Bounded.param

end ADM.Quantum.LatticeExact
