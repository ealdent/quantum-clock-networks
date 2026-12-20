import Formal.ClockLampOrbitFill

/-!
Every full row obeys the orbit constraints and has exactly
the same five-band contrast as its parent. The added code
randomness only changes their common phase.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampOrbit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampFrame PhaseCode FiniteDial Spectrum Arithmetic Storage Density
open scoped ComplexConjugate
variable {A B : Type} [Fintype A] [Fintype B] (p : Pattern A (Fin 5))
variable (R : Rule (fun i : ↥book => i.val) 1 B)

def Reachable (a : ℝ) (D : Pattern A (Fin 28)) :=
  ∀ k, ∃ ν, Compatible (fun i => -(a*levels i)) ν ∧
    ∀ i, D.z k i = rotation (ν i) 1

theorem usable {a : ℝ} (h : a ≠ 0) : Reachable a (fill p R) := by
  intro k
  refine ⟨angles (p.z k.2) (R.time k.1),compatible h _ _,?_⟩
  intro i
  rw [by_tag,mul_comm]
  rfl

def part (z : Fin 28 → ℂ) := z ∘ idx2

theorem shared (k : B × A) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧ ∀ i, part ((fill p R).z k) i = c * p.z k.2 i := by
  refine ⟨rotation (12/5) (R.time k.1) * rotation (-center (p.z k.2)) 1,?_,?_⟩
  · simp only [Complex.normSq_eq_norm_sq,norm_mul,mod_one,one_mul,one_pow]
  intro i
  change rotation (tag (idx2 i)) (R.time k.1) * rotation (offset (p.z k.2) (idx2 i)) 1 = _
  rw [together,active _ (p.unit _)]
  ring

theorem same_intensity (u : Fin 5 → ℂ) (k : B × A) :
    Complex.normSq (pulse u (part ((fill p R).z k))) = Complex.normSq (pulse u (p.z k.2)) := by
  obtain ⟨c,h,m⟩ := shared p R k
  have w : pulse u (part ((fill p R).z k)) = c*pulse u (p.z k.2) := by
    simp only [pulse,m,mul_sum,mul_left_comm _ c]
  rw [w,Complex.normSq_mul,h,one_mul]

def signal (u v : Fin 5 → ℂ) (z : Fin 28 → ℂ) := |contrast u v (part z)|/2

def gain (D : Pattern A (Fin 28)) (u v : Fin 5 → ℂ) :=
  D.toDraw.real (fun k => signal u v (D.z k))

theorem unchanged (u v : Fin 5 → ℂ) : gain (fill p R) u v = p.gain u v := by
  simp only [LampOrbit.gain,LampOrbit.signal,LampFrame.contrast,same_intensity]
  simp only [Draw.real,fill,LampFrame.expand,Draw.prod,Fintype.sum_prod_type,tags,extended,Pattern.gain,
    LampFrame.contrast,mul_assoc,← mul_sum,← sum_mul,R.total,one_mul]
  simp only [← mul_div_assoc,← sum_div]

end ClockNetwork.LampOrbit
