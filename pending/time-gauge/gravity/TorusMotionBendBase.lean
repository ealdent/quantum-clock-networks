import TorusMotionJoint

/-! # Factoring out a single position wave

A factored scalar is a contraction with the position wave. Its coefficient
is jointly analytic and vanishes at the centre as a spatial field. A secant
allows the same factorization after multiplication by a vanishing weight.
The product rule below retains the weight at both endpoints. -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter TorusSpace Wheeler
open scoped Topology
open TorusAtlas (Atlas)
open TorusAtlas.Local (JointAt)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 800000

variable {s c : ℝ}

/-- The change of the kinetic coefficient with both momenta held at the
homogeneous state. -/
def lowDiff (u : Atlas s c) (d : Input) :=
  diffK (u.core d) (u.core (low d)) (u.P (low d)) (u.P (low d))

namespace Bend
variable {F H A : Input → R}

def Factored (s : ℝ) (F : Input → R) : Prop :=
  ∃ C : Input → Tensor R, (∀ i j, JointAt (center s) (fun d => C d i j)) ∧
    C (center s) = 0 ∧ ∀ᶠ d in 𝓝 (center s), F d = pair (C d) (waveQ d)

namespace Factored

theorem congr (h : Factored s F) (e : ∀ᶠ d in 𝓝 (center s), H d = F d) :
    Factored s H := by
  obtain ⟨C,hC,hz,he⟩ := h
  refine ⟨C,hC,hz,?_⟩
  filter_upwards [e,he] with d hd hd' using hd.trans hd'

theorem entry (ha : JointAt (center s) A) (hz : A (center s) = 0) (i j : I) :
    Factored s (fun d => A d * waveQ d i j) := by
  let C : Input → Tensor R := fun d k l => if k = i ∧ l = j then A d else 0
  refine ⟨C,?_,?_,Eventually.of_forall fun d => ?_⟩
  · intro k l
    by_cases h : k = i ∧ l = j
    · simpa only [C,if_pos h] using ha
    · simpa only [C,if_neg h] using (JointAt.zero (a:=center s))
  · funext k l
    simp [C,hz]
  · simp [C,pair,ite_and]

theorem add (hf : Factored s F) (hh : Factored s H) :
    Factored s (fun d => F d + H d) := by
  obtain ⟨C,hC,hz,he⟩ := hf
  obtain ⟨D,hD,hw,hg⟩ := hh
  refine ⟨fun d => C d + D d,fun i j => (hC i j).add (hD i j),by simp [hz,hw],?_⟩
  filter_upwards [he,hg] with d hd hd'
  rw [hd,hd',add_pair]

theorem sub (hf : Factored s F) (hh : Factored s H) :
    Factored s (fun d => F d - H d) := by
  obtain ⟨C,hC,hz,he⟩ := hf
  obtain ⟨D,hD,hw,hg⟩ := hh
  refine ⟨fun d => C d - D d,fun i j => (hC i j).sub (hD i j),by simp [hz,hw],?_⟩
  filter_upwards [he,hg] with d hd hd'
  rw [hd,hd',sub_pair]

theorem mul (hf : Factored s F) (ha : JointAt (center s) A) :
    Factored s (fun d => A d * F d) := by
  obtain ⟨C,hC,hz,he⟩ := hf
  refine ⟨fun d => A d • C d,fun i j => ha.mul (hC i j),by simp [hz],?_⟩
  filter_upwards [he] with d hd
  rw [hd,scale_pair]

theorem sum {f : I → Input → R} (h : ∀ i, Factored s (f i)) :
    Factored s (fun d => ∑ i, f i d) := by
  simpa only [I,Fin.sum_univ_three,add_assoc] using (((h 0).add (h 1)).add (h 2))

#print axioms congr
#print axioms entry
#print axioms add
#print axioms sub
#print axioms mul
#print axioms sum
end Factored

structure Secant (s : ℝ) (F : Input → R) : Prop where
  joint : JointAt (center s) F
  weighted : ∀ {A : Input → R}, JointAt (center s) A → A (center s) = 0 →
    Factored s (fun d => A d * (F d - F (low d)))

namespace Secant

theorem add (hf : Secant s F) (hh : Secant s H) :
    Secant s (fun d => F d + H d) := by
  refine ⟨hf.joint.add hh.joint,?_⟩
  intro A ha hz
  refine ((hf.weighted ha hz).add (hh.weighted ha hz)).congr ?_
  exact Eventually.of_forall fun d => by ring

theorem sub (hf : Secant s F) (hh : Secant s H) :
    Secant s (fun d => F d - H d) := by
  refine ⟨hf.joint.sub hh.joint,?_⟩
  intro A ha hz
  refine ((hf.weighted ha hz).sub (hh.weighted ha hz)).congr ?_
  exact Eventually.of_forall fun d => by ring

theorem mul (hf : Secant s F) (hh : Secant s H) :
    Secant s (fun d => F d * H d) := by
  refine ⟨hf.joint.mul hh.joint,?_⟩
  intro A ha hz
  have h₁ := hf.weighted (ha.mul hh.joint) (by simp [hz])
  have h₂ := hh.weighted (ha.mul hf.joint.low) (by simp [hz])
  refine (h₁.add h₂).congr ?_
  exact Eventually.of_forall fun d => by ring

theorem metric (u : Atlas s c) (i j : I) :
    Secant s (fun d => (g (u.core d)).q i j) := by
  refine ⟨joint_q u i j,?_⟩
  intro A ha hz
  refine (Factored.entry ha hz i j).congr ?_
  filter_upwards [u.near] with d hd
  rw [split_metric hd,Pi.add_apply,Pi.add_apply,add_sub_cancel_left]

#print axioms add
#print axioms sub
#print axioms mul
#print axioms metric
end Secant
end Bend
end ADM.Quantum.Motion
