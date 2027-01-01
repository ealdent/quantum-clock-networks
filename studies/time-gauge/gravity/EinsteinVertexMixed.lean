import EinsteinVertexScale

/-! Intrinsic mixed experiment with positive metrics. Each metric curve
retains the full matrix exponential through degree three. The seven
action differences isolate the interaction without subtracting any
analytically supplied quadratic functional. The origin term is zero. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

open LatticeTT

structure PhysicalTT (h : Tensor R) : Prop where
  symm : Sym h
  traceFree : pair delta h = 0
  transverse : divT chart h = 0

theorem PhysicalTT.add {A B : Tensor R} (ha : PhysicalTT A) (hb : PhysicalTT B) :
    PhysicalTT (A+B) := by
  refine ⟨fun i j => by simp only [Pi.add_apply,ha.symm i j,hb.symm i j],?_,?_⟩
  · rw [pair_add,ha.traceFree,hb.traceFree,add_zero]
  · have e : divT chart (A+B) = divT chart A + divT chart B := by
      funext i
      simp only [divT,Pi.add_apply,map_add,sum_add_distrib]
    rw [e,ha.transverse,hb.transverse,add_zero]

theorem PhysicalTT.mode {p : Lattice} {A : Tensor ℝ} (h : TT p A) (a : ℝ) :
    PhysicalTT (tensor p A a) :=
  ⟨tensor_sym p h.1 a,tensor_trace h a,tensor_div h a⟩

def thirdMetric (h : Tensor R) := (1/6 : ℝ) • act (act h h) h

def truncated (h : Tensor R) (t : ℝ) :=
  h + t • (secondMetric h + t • thirdMetric h)

theorem truncated_path (h : Tensor R) (t : ℝ) :
    metricPath (truncated h) t = delta + t • h + (t^2/2) • act h h +
      (t^3/6) • act (act h h) h := by
  simp only [metricPath,truncated,secondMetric,thirdMetric,smul_add,smul_smul]
  rw [show t*(t*(1/2)) = t^2/2 by ring,
    show t*(t*(t*(1/6))) = t^3/6 by ring]
  abel

theorem truncated_jet {h : Tensor R} (hs : Sym h) (ht : pair delta h = 0) :
    ExpJet h (truncated h) := by
  refine ⟨hs,ht,by simp [truncated],?_,?_⟩
  · have e : transpose (act h h) = act h h := by rw [transpose_act,sym_transpose hs]
    have u : transpose (act (act h h) h) = act (act h h) h := by
      rw [transpose_act,sym_transpose hs,e,act_assoc]
    refine Eventually.of_forall fun t i j => ?_
    have eq₂ : act h h i j = act h h j i := congrFun (congrFun e j) i
    have eq₃ : act (act h h) h i j = act (act h h) h j i := congrFun (congrFun u j) i
    simp only [truncated,secondMetric,thirdMetric,Pi.add_apply,Pi.smul_apply,hs i j,eq₃,eq₂]
  · intro i j
    have s : JetVariation (fun t : ℝ => t • (1:R)) 1 := by
      simpa only [zero_add] using JetVariation.line 0 1
    have z := (JetVariation.const (h i j)).add
      (s.mul (JetVariation.line (secondMetric h i j) (thirdMetric h i j)))
    simpa only [truncated,Pi.add_apply,Pi.smul_apply,smul_mul_assoc,one_mul,zero_smul,
      zero_mul,add_zero,zero_add] using z

theorem quadratic_cancel (A B C : Tensor R) :
    quadratic (A+B+C) - quadratic (A+B) - quadratic (A+C) - quadratic (B+C) +
      quadratic A + quadratic B + quadratic C = 0 := by
  simp only [quadratic,gradient_add,first_add,contract_add₂,contract_add₃,map_add]
  ring

/-- Spatial action at log scale s along the cubic exponential jet. -/
def sample (s : ℝ) (h : Tensor R) (t : ℝ) :=
  action (HJ.rescale (2*s) (curve (truncated h) t))

theorem sample_limit {h : Tensor R} (hh : PhysicalTT h) (s : ℝ) :
    Tendsto (fun t : ℝ => (sample s h t - t^2 * (Real.exp s * quadratic h)) / t^3)
      (𝓝[≠] 0) (𝓝 (Real.exp s * cubic h)) :=
  (truncated_jet hh.symm hh.traceFree).scaled_limit s

def mixed (s : ℝ) (A B C : Tensor R) (t : ℝ) :=
  (sample s (A+B+C) t - sample s (A+B) t - sample s (A+C) t - sample s (B+C) t +
    sample s A t + sample s B t + sample s C t) / t^3

theorem mixed_limit {A B C : Tensor R} (ha : PhysicalTT A) (hb : PhysicalTT B)
    (hc : PhysicalTT C) (s : ℝ) :
    Tendsto (mixed s A B C) (𝓝[≠] 0) (𝓝 (Real.exp s * vertex A B C)) := by
  have d := ((((((sample_limit ((ha.add hb).add hc) s).sub
    (sample_limit (ha.add hb) s)).sub (sample_limit (ha.add hc) s)).sub
    (sample_limit (hb.add hc) s)).add (sample_limit ha s)).add
    (sample_limit hb s)).add (sample_limit hc s)
  rw [← polarization,mul_add,mul_add,mul_add,mul_sub,mul_sub,mul_sub]
  refine d.congr (fun t => ?_)
  unfold mixed
  simp only [← sub_div,← add_div]
  congr 1
  linear_combination -(t^2 * Real.exp s) * quadratic_cancel A B C

#print axioms truncated_path
#print axioms truncated_jet
#print axioms quadratic_cancel
#print axioms mixed_limit
end ADM.Quantum.EinsteinVertex
