import ScalarScaleBase
import ExpandingExponential
import ExpandingLimits

/-! # Finite exponential spectra with vector-valued coefficients -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

def character (d : ℝ) (j : ℤ) (t : ℝ) : ℂ := ex (d*j*t)

theorem char_origin (d : ℝ) (j : ℤ) : character d j 0 = 1 := by
  rw [character,mul_zero,ex_zero]

theorem char_const (d t : ℝ) : character d 0 t = 1 := by
  rw [character,Int.cast_zero,mul_zero,zero_mul,ex_zero]

theorem char_translation (d : ℝ) (j : ℤ) (t s : ℝ) :
    character d j (t+s) = character d j t * character d j s := by
  rw [character,character,character,ex_add,mul_add]

theorem char_add (d : ℝ) (j k : ℤ) (t : ℝ) :
    character d (j+k) t = character d j t * character d k t := by
  rw [character,character,character,ex_add,Int.cast_add,mul_add,add_mul]

theorem char_distinct {d : ℝ} (hd : d ≠ 0) {i j : ℤ} (h : i ≠ j) :
    character d i 1 ≠ character d j 1 := by
  simp only [character,ex,mul_one,ne_eq,Complex.ofReal_inj,Real.exp_eq_exp,
    mul_right_inj' hd,Int.cast_inj]
  exact h

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The coefficients need not be polynomial waves. We recover their domain membership by translation. -/
def Spectrum (d : ℝ) (P : ℤ → Prop) (f : ℝ → V) :=
  ∃ s : Finset ℤ, (∀ j ∈ s, P j) ∧ ∃ a : ℤ → V, ∀ t, f t = ∑ j ∈ s, character d j t • a j

variable {d : ℝ} {P Q' : ℤ → Prop} {f g : ℝ → V}

theorem Spectrum.term (v : V) {j : ℤ} (h : P j) :
    Spectrum d P (fun t => character d j t • v) :=
  ⟨{j},fun k hk => by rwa [Finset.mem_singleton.mp hk],fun _ => v,by simp⟩

theorem Spectrum.zero : Spectrum d P (fun _ => (0:V)) :=
  ⟨∅,by simp,fun _ => 0,by simp⟩

theorem Spectrum.add (u : Spectrum d P f) (v : Spectrum d P g) :
    Spectrum d P (fun t => f t + g t) := by
  obtain ⟨s,hs,a,e⟩ := u
  obtain ⟨r,hr,b,k⟩ := v
  refine ⟨s ∪ r,fun j hj => (Finset.mem_union.mp hj).elim (hs j) (hr j),
    fun j => (if j ∈ s then a j else 0) + (if j ∈ r then b j else 0),fun t => ?_⟩
  simp only [e,k,smul_add,Finset.sum_add_distrib]
  congr 1
  · rw [←Finset.sum_subset (Finset.subset_union_left (s₁ := s) (s₂ := r))
        (fun j _ h => by simp [h])]
    exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj]
  · rw [←Finset.sum_subset (Finset.subset_union_right (s₁ := s) (s₂ := r))
        (fun j _ h => by simp [h])]
    exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj]

theorem Spectrum.map (u : Spectrum d P f) (L : V →ₗ[ℂ] W) :
    Spectrum d P (fun t => L (f t)) := by
  obtain ⟨s,h,a,e⟩ := u
  exact ⟨s,h,fun j => L (a j),fun t => by simp only [e,map_sum,map_smul]⟩

theorem Spectrum.mono (u : Spectrum d P f) (h : ∀ i, P i → Q' i) :
    Spectrum d Q' f := by
  obtain ⟨s,k,b⟩ := u
  exact ⟨s,fun i hi => h i (k i hi),b⟩

#print axioms char_distinct
#print axioms Spectrum.add
#print axioms Spectrum.map
end Order

end ADM.Quantum.Response
