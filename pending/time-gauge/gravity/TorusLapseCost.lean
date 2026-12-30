import LatticeChartInverse
import LatticeGaugeStrain
import LatticeAtlasMetric

/-! # A graph bound for the metric lapse and zero-mean shift -/
noncomputable section
namespace ADM.Quantum.TorusLapse
open TorusSpace Filter
open LocalHessian (sine cosine)
open LatticeTT (Lattice freqSq tensor removed radial)
open LatticeLift (div_add tensor_trace tensor_div)
open LatticeChart
open LatticeGauge (strain strain_entry)
open LatticeAtlas (Free)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 930000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Data (E : Type) := Family E × (E → Vec R)

structure Bounded (f : Family E) (X : E → Vec R) (r : ℝ) : Prop where
  scalar : Cost f r
  shift : ∀ j, Cost (fun s => X s j) r
  der : ∀ i j, Cost (fun s => chart.d i (X s j)) r
  mean : ∀ s j, avg (X s j) = 0

def Budget (u : Data E) (r : ℝ) := Bounded u.1 u.2 r

variable {u v : Data E} {r t : ℝ}

theorem Budget.zero : Budget (0 : Data E) 0 := by
  refine ⟨Fits.zero,fun _ => Fits.zero,?_,?_⟩
  · intro i j
    simp only [Prod.snd_zero,Pi.zero_apply,map_zero]
    exact Fits.zero
  · intro s j
    simp

theorem Budget.mono (h : Budget u r) (ht : r ≤ t) : Budget u t :=
  ⟨h.scalar.mono ht,fun j => (h.shift j).mono ht,fun i j => (h.der i j).mono ht,h.mean⟩

theorem Budget.add (h : Budget u r) (k : Budget v t) : Budget (u+v) (r+t) := by
  refine ⟨h.scalar.add k.scalar,fun j => (h.shift j).add (k.shift j),?_,?_⟩
  · intro i j
    simp only [Prod.snd_add,Pi.add_apply,map_add]
    exact (h.der i j).add (k.der i j)
  · intro s j
    simp only [Prod.snd_add,Pi.add_apply,map_add,h.mean,k.mean,add_zero]

def flatPart : Data E →+ Mat E where
  toFun u s := u.1 s • (delta : Tensor R) + strain (u.2 s)
  map_zero' := by
    funext s i j
    simp [strain_entry]
  map_add' u v := by
    funext s i j
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,strain_entry,map_add]
    abel

def projection : Data E →+ RHS E := LatticeChart.linear.comp flatPart

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem flat_entry (u : Data E) (s : E) (i j : I) :
    flatPart u s i j = u.1 s * delta i j + (chart.d i (u.2 s j) + chart.d j (u.2 s i)) :=
  congrArg (u.1 s * delta i j + ·) (strain_entry (u.2 s) i j)

theorem Budget.flat (h : Budget u r) : Mcost (flatPart u) (3*r) := by
  intro i j
  simp only [flat_entry]
  refine ((h.scalar.mul ((cost_delta (E:=E)) i j)).add ((h.der i j).add (h.der j i))).mono ?_
  exact le_of_eq (by ring)

theorem source_of_cost {A : Mat E} (h : Mcost A r) : Source (LatticeChart.linear A) (3*r) :=
  ⟨h.trace,fun j => h.div j,fun j s => div_mean (A s) j⟩

theorem Budget.source (h : Budget u r) : Source (projection u) (9*r) := by
  rw [show 9*r = 3*(3*r) by ring]
  exact source_of_cost h.flat

#print axioms Budget.source
end ADM.Quantum.TorusLapse
