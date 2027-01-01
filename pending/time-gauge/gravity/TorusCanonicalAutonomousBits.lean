import TorusCanonicalAutonomousLaplacian
/-! # Closed-form evolution of the internal program bits -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {d : ℕ}

def low (t : ℝ) : ℂ := Complex.exp (-Complex.I*t) * Real.cos t
def high (t : ℝ) : ℂ := Complex.exp (-Complex.I*t) * (Complex.I * Real.sin t)

theorem low_diff (t : ℝ) : HasDerivAt low (-Complex.I * (low t - high t)) t := by
  have hl := (((hasDerivAt_id' t).ofReal_comp.const_mul (-Complex.I)).cexp.mul
    (Real.hasDerivAt_cos t).ofReal_comp)
  convert hl using 1
  simp only [low,high,Complex.ofReal_neg,Complex.ofReal_one]
  linear_combination (Complex.exp (-Complex.I*t) * Real.sin t) * Complex.I_sq

theorem high_diff (t : ℝ) : HasDerivAt high (-Complex.I * (high t - low t)) t := by
  have hl := (((hasDerivAt_id' t).ofReal_comp.const_mul (-Complex.I)).cexp.mul
    ((Real.hasDerivAt_sin t).ofReal_comp.const_mul Complex.I))
  convert hl using 1
  simp only [low,high,Complex.ofReal_one]
  ring

def bit (S : Face d) (i : Fin d) (t : ℝ) := if i ∈ S then high t else low t
def programWave (d : ℕ) (t : ℝ) (S : Face d) : ℂ := ∏ i, bit S i t

theorem bit_diff (S : Face d) (i : Fin d) (t : ℝ) :
    HasDerivAt (bit S i) (-Complex.I * (bit S i t - bit (toggle i S) i t)) t := by
  change HasDerivAt (fun t => bit S i t) _ _
  by_cases hi : i ∈ S
  · simpa [bit,toggle,hi] using high_diff t
  · simpa [bit,toggle,hi] using low_diff t

theorem toggle_product (S : Face d) (i : Fin d) (t : ℝ) :
    programWave d t (toggle i S) =
      bit (toggle i S) i t * ∏ j ∈ Finset.univ.erase i, bit S j t := by
  rw [programWave,←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hn := (Finset.mem_erase.mp hj).1
  by_cases hi : i ∈ S <;> simp [bit,toggle,hi,hn]

theorem wave_diff (d : ℕ) (S : Face d) (t : ℝ) :
    HasDerivAt (fun r => programWave d r S) (-Complex.I * laplace (programWave d t) S) t := by
  have hh := HasDerivAt.fun_finset_prod (u:=Finset.univ) (f:=bit S)
    (fun i _ => bit_diff S i t)
  convert hh using 1
  rw [laplace,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toggle_product,programWave,←Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    smul_eq_mul]
  ring

#print axioms low_diff
#print axioms high_diff
#print axioms bit_diff
#print axioms toggle_product
#print axioms wave_diff

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
