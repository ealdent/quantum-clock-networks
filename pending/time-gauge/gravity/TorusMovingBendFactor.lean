import TorusMovingBendJoint

/-! # Factor out exactly one free position difference

Secants use independent endpoints. Products retain every contribution to
the metric dependence, including the volume factor on the diagonal.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball frame)
open TorusAtlas.Local (JointAt)
open TorusAtlas.Complementary (mid)
open TorusLapse (Cap)
open Real (exp)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000

variable {s c ε : ℝ} {u : Atlas s c} {d z : Input}

namespace Factor

variable {F H A : Duo → R}

def Factored (s : ℝ) (F : Duo → R) : Prop :=
  ∃ C : Duo → Tensor R, (∀ i j, Joint s (fun p => C p i j)) ∧
    C (diagonal s) = 0 ∧ ∀ᶠ p in 𝓝 (diagonal s), F p = pair (C p) (displacement p.1 p.2)

namespace Factored

theorem congr (h : Factored s F) (e : ∀ᶠ p in 𝓝 (diagonal s), H p = F p) :
    Factored s H := by
  obtain ⟨C,hC,hz,he⟩ := h
  exact ⟨C,hC,hz,(e.and he).mono fun _ hp => hp.1.trans hp.2⟩

theorem entry (ha : Joint s A) (hz : A (diagonal s) = 0) (i j : I) :
    Factored s (fun p => A p * displacement p.1 p.2 i j) := by
  let C : Duo → Tensor R := fun p k l => if k = i ∧ l = j then A p else 0
  refine ⟨C,?_,?_,Eventually.of_forall fun p => ?_⟩
  · intro k l
    by_cases h : k = i ∧ l = j
    · simpa only [C,if_pos h] using ha
    · simpa only [C,if_neg h] using (Joint.zero (s:=s))
  · funext k l
    simp [C,hz]
  · simp [C,pair,ite_and]

theorem add (hf : Factored s F) (hh : Factored s H) : Factored s (fun p => F p + H p) := by
  obtain ⟨C,hC,hz,he⟩ := hf
  obtain ⟨D,hD,hw,hg⟩ := hh
  refine ⟨fun p => C p + D p,fun i j => (hC i j).add (hD i j),by simp [hz,hw],?_⟩
  filter_upwards [he,hg] with p hp hp'
  rw [hp,hp',add_pair]

theorem sub (hf : Factored s F) (hh : Factored s H) : Factored s (fun p => F p - H p) := by
  obtain ⟨C,hC,hz,he⟩ := hf
  obtain ⟨D,hD,hw,hg⟩ := hh
  refine ⟨fun p => C p - D p,fun i j => (hC i j).sub (hD i j),by simp [hz,hw],?_⟩
  filter_upwards [he,hg] with p hp hp'
  rw [hp,hp',sub_pair]

theorem mul (hf : Factored s F) (ha : Joint s A) : Factored s (fun p => A p * F p) := by
  obtain ⟨C,hC,hz,he⟩ := hf
  refine ⟨fun p => A p • C p,fun i j => ha.mul (hC i j),by simp [hz],?_⟩
  filter_upwards [he] with p hp
  rw [hp,scale_pair]

theorem sum {f : I → Duo → R} (h : ∀ i, Factored s (f i)) :
    Factored s (fun p => ∑ i, f i p) := by
  simpa only [I,Fin.sum_univ_three,add_assoc] using (((h 0).add (h 1)).add (h 2))

end Factored

structure Secant (s : ℝ) (F : Input → R) : Prop where
  joint : JointAt (center s) F
  weighted : ∀ {A : Duo → R}, Joint s A → A (diagonal s) = 0 →
    Factored s (fun p => A p * (F p.1 - F p.2))

namespace Secant

variable {f g₀ : Input → R}

theorem add (hf : Secant s f) (hh : Secant s g₀) : Secant s (fun t => f t + g₀ t) := by
  refine ⟨hf.joint.add hh.joint,?_⟩
  intro V hv hz
  refine ((hf.weighted hv hz).add (hh.weighted hv hz)).congr ?_
  exact Eventually.of_forall fun p => by ring

theorem sub (hf : Secant s f) (hh : Secant s g₀) : Secant s (fun t => f t - g₀ t) := by
  refine ⟨hf.joint.sub hh.joint,?_⟩
  intro V hv hz
  refine ((hf.weighted hv hz).sub (hh.weighted hv hz)).congr ?_
  exact Eventually.of_forall fun p => by ring

theorem mul (hf : Secant s f) (hh : Secant s g₀) : Secant s (fun t => f t * g₀ t) := by
  refine ⟨hf.joint.mul hh.joint,?_⟩
  intro V hv hz
  have h₁ := hf.weighted (hv.mul (Joint.left hh.joint)) (by simp [hz])
  have h₂ := hh.weighted (hv.mul (Joint.right hf.joint)) (by simp [hz])
  refine (h₁.add h₂).congr ?_
  exact Eventually.of_forall fun p => by ring

theorem metric (u : Atlas s c) (i j : I) :
    Secant s (fun t => (g (u.core t)).q i j) := by
  refine ⟨joint_q u i j,?_⟩
  intro V hv hz
  refine (Factored.entry hv hz i j).congr ?_
  filter_upwards [u.near.prod_nhds u.near] with p hp
  rw [displacement_metric hp.1 hp.2,Pi.add_apply,Pi.add_apply,add_sub_cancel_left]

#print axioms add
#print axioms sub
#print axioms mul
#print axioms metric
end Secant
end Factor
end ADM.Quantum.Motion.Moving
