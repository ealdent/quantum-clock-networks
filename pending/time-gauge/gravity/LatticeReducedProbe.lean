import LatticeReducedCharge

/-! # Measuring the exponential-coordinate cubic with actual constrained data

Every evaluation of H below uses one fixed true pencil. In particular,
no joint regularity or uniform choice of radius over the input labels
is presumed when extracting the cubic coefficient. -/
noncomputable section
namespace ADM.Quantum.LatticeReduced
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeExact
open LatticeCharge (Site Data charge synth)
open EinsteinVertex (secondMetric)

theorem metric_add (S : Finset Site) (x y : Data) :
    metricField S (x+y) = metricField S x + metricField S y := by
  rw [metricField,metricField,metricField,LatticeCharge.synth_add]
  rfl

theorem metric_zero (S : Finset Site) : metricField S 0 = 0 := by
  have e : synth S 0 = 0 := by simp [synth,LatticeCharge.sectionField]
  rw [metricField,e]
  rfl

theorem pChange_zero (S : Finset Site) (h : Tensor R) : pChange S h 0 = 0 := by
  have e : coefficients 0 = 0 := by
    funext i
    simp [coefficients]
  rw [pChange,symmetricProduct,zero_act,act_zero,add_zero,smul_zero,neg_zero,
    restrictTT,e,metric_zero]

abbrev Probes (s c : ℝ) (S : Finset Site) := (x : Data) → Solution s c S x 0

theorem probes_exist (s : ℝ) {c : ℝ} (hc : c ≠ 0) (S : Finset Site) :
    Nonempty (Probes s c S) := by
  refine ⟨fun x => Classical.choice (scaled_pencil s hc ?_)⟩
  funext i
  simp [charge,LatticeCharge.angular]

def bend (S : Finset Site) (x : Data) :=
  coefficients (secondMetric (metricField S x))

variable {s c : ℝ} {S : Finset Site} (u : Probes s c S)

/-- A combination of three scale readings. All momenta are initialized
at zero in TT coordinates. The full momentum is generally nonzero. -/
def measured (x : Data) (t : ℝ) :=
  (u x).H t + t*((u (x + bend S x)).H t - (u x).H t - (u (bend S x)).H t)

theorem measured_limit (x : Data) :
    Tendsto (fun t => (measured u x t - t^2 * quadratic s (metricField S x) 0) / t^3)
      (𝓝[≠] 0) (𝓝 (-(Real.exp s * EinsteinVertex.cubic (metricField S x)))) := by
  have e := exponential_cubic s S x 0
  simp only [metric_zero,pChange_zero,mixed,add_zero] at e
  have h := (u x).cubic_limit.add (((u (x + bend S x)).quadratic_limit.sub
    (u x).quadratic_limit).sub (u (bend S x)).quadratic_limit)
  have b : metricField S (bend S x) = qChange S (metricField S x) := rfl
  rw [metric_zero,metric_add,b,e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  unfold measured
  field_simp
  ring

def seven (f : Data → ℝ) (x y z : Data) :=
  f (x+y+z) - f (x+y) - f (x+z) - f (y+z) + f x + f y + f z

theorem seven_quadratic (s : ℝ) (S : Finset Site) (x y z : Data) :
    seven (fun d => quadratic s (metricField S d) 0) x y z = 0 := by
  simp only [seven,quadratic,dual,smul_zero,zero_pair,map_zero,metric_add]
  linear_combination -Real.exp s * EinsteinVertex.quadratic_cancel (metricField S x)
    (metricField S y) (metricField S z)

theorem seven_limit (x y z : Data) :
    Tendsto (fun t => seven (fun d => measured u d t) x y z / t^3) (𝓝[≠] 0)
      (𝓝 (-(Real.exp s * EinsteinVertex.vertex (metricField S x) (metricField S y)
        (metricField S z)))) := by
  have L := measured_limit u
  have e := ((((((L (x+y+z)).sub (L (x+y))).sub (L (x+z))).sub
    (L (y+z))).add (L x)).add (L y)).add (L z)
  have eq : seven (fun d => -(Real.exp s * EinsteinVertex.cubic (metricField S d))) x y z =
      -(Real.exp s * EinsteinVertex.vertex (metricField S x) (metricField S y) (metricField S z)) := by
    simp only [seven,metric_add]
    rw [← EinsteinVertex.polarization]
    ring
  rw [← eq]
  refine e.congr (fun t => ?_)
  have h := seven_quadratic s S x y z
  simp only [seven] at h ⊢
  linear_combination -(t^2 / t^3) * h

#print axioms probes_exist
#print axioms measured_limit
#print axioms seven_limit
end ADM.Quantum.LatticeReduced
