import ExpandingCutoff
import ExpandingAlgebra

/-! # Multiplication by the combined complex phase as a limit on the polynomial core -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Taylor
open Filter
open scoped Topology

def phase (c a m : ℝ) : Phase where
  op := (Complex.I * c) • mult metric.v + (Complex.I * a) • mult Conformal.curvature +
    exponentH c m • mult square
  value z := Complex.I * c * (region.calculus.value z metric.v:ℂ) +
    Complex.I * a * (region.calculus.value z Conformal.curvature:ℂ) +
    exponentH c m * (region.calculus.value z square:ℂ)
  mult p z := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul,Submodule.coe_add,Pi.add_apply,mult_apply]
    ring

variable (c a m : ℝ) {A : Op}

theorem phase_order (h : Twice A) :
    br (br (br A (phase c a m).op) (phase c a m).op) (phase c a m).op = 0 := by
  unfold Twice at h
  simp only [phase,left_smul,right_smul,left_add,right_add,h,smul_zero,add_zero]

theorem phase_transform (h : Twice A) :
    transform (phase c a m).op A = frame c a m A := by
  have e (x y : L) : br (br A (mult x)) (mult y) = br (br A (mult y)) (mult x) :=
    swap_right A _ _ (br_mult x y)
  unfold Twice at h
  simp only [phase,transform,frame,tilt,left_smul,right_smul,left_add,right_add,h,
    smul_zero,add_zero,e Conformal.curvature metric.v,e square metric.v,
    e square Conformal.curvature]
  module

theorem Graph.next {L M : Op} (g : Graph (phase c a m) L M) (h : Twice A) :
    Graph (phase c a m) (L*A) (M * frame c a m A) := by
  rw [← phase_transform c a m h]
  exact g.append A (phase_order c a m h)

def run (B : Op → Op) (A : List Op) : Op := A.foldl (fun L X => L * B X) 1

theorem graph_word (xs : List Op) (h : ∀ A ∈ xs, Twice A) :
    Graph (phase c a m) (run id xs) (run (frame c a m) xs) := by
  have k (ys : List Op) (p : ∀ A ∈ ys, Twice A) (L M : Op) (g : Graph (phase c a m) L M) :
      Graph (phase c a m) (ys.foldl (fun X Y => X*Y) L)
        (ys.foldl (fun X Y => X*frame c a m Y) M) := by
    induction ys generalizing L M with
    | nil => exact g
    | cons A ys ih =>
      exact ih (fun B b => p B (List.mem_cons_of_mem A b)) _ _
        (g.next _ _ _ (p A List.mem_cons_self))
  exact k xs h _ _ (Graph.unit _)

theorem all_words (xs : List Op) (h : ∀ A ∈ xs, Twice A) (p : Wave) (z : Q) :
    Tendsto (fun k => (run id xs (cutoff (phase c a m) p k)).val z) atTop
      (𝓝 (Complex.exp ((phase c a m).value z) * (run (frame c a m) xs p).val z)) :=
  graph_word c a m xs h p z

#print axioms phase_order
#print axioms phase_transform
#print axioms Graph.next
#print axioms graph_word
#print axioms all_words
end Taylor

end ADM.Quantum.Response
