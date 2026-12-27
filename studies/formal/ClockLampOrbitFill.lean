import Formal.ClockLampOrbitAngles

/-!
A complete pattern on the five occupied bands extends to all
28. One independent finite phase rule on the collapsed integer
code removes exactly the remaining off-diagonal terms.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrbit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
variable {A B : Type} [Fintype A] [Fintype B] (p : Pattern A (Fin 5))

abbrev book := univ.image tag
def key (i : Fin 28) : ↥book := ⟨tag i,mem_image_of_mem _ (mem_univ i)⟩

def extended : Pattern A (Fin 28) where
  toDraw := p.toDraw
  z k i := rotation (offset (p.z k) i) 1
  unit k i := by rw [Complex.normSq_eq_norm_sq,mod_one,one_pow]

theorem kept (i j : Fin 5) :
    (extended p).corr (idx2 i) (idx2 j) = p.corr i j := by
  simp only [Pattern.corr,extended,active _ (p.unit _),map_mul]
  congr 1
  funext k
  have l : ∀ d : ℝ, rotation d 1 * conj (rotation d 1) = 1 := by
    intro d
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,mod_one,one_pow,Complex.ofReal_one]
  rw [mul_mul_mul_comm,l,mul_one]

variable (R : Rule (fun i : ↥book => i.val) 1 B)

def tags : Pattern B (↥book) where
  toDraw := ⟨R.prob,R.positive,R.total⟩
  z k i := rotation i.val (R.time k)
  unit k i := by rw [Complex.normSq_eq_norm_sq,mod_one,one_pow]

theorem washed : (tags R).Complete := by
  intro i j e
  exact (Onset.Past.integral R i j).trans (if_neg e)

def fill := expand key (tags R) (extended p)

theorem all (h : p.Complete) : (fill p R).Complete := by
  apply LampFrame.complete _ _ _ (washed R)
  intro i j d e
  obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := unique i j d (congrArg Subtype.val e)
  rw [kept,h x y (fun w => d (congrArg _ w))]

end ClockNetwork.LampOrbit
