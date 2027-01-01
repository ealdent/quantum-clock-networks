import SplitADMGeometry
import ADMPotential

/-! Interpret ADM dual-number arithmetic as actual smooth first variations. -/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

structure Tracks (F : ℝ → R) (a : Jet R) : Prop where
  start : F 0 = a.1
  rate : JetVariation F a.2

namespace Tracks

variable {F G : ℝ → R} {a b : Jet R}

theorem const (f : R) : Tracks (fun _ => f) (f,0) := ⟨rfl, JetVariation.const _⟩

theorem line (f h : R) : Tracks (fun t : ℝ => f + t • h) (f,h) :=
  ⟨by simp, JetVariation.line _ _⟩

theorem add (h : Tracks F a) (k : Tracks G b) : Tracks (fun t => F t + G t) (a+b) :=
  ⟨by rw [h.start,k.start]; rfl, h.rate.add k.rate⟩

theorem sub (h : Tracks F a) (k : Tracks G b) : Tracks (fun t => F t - G t) (a-b) :=
  ⟨by rw [h.start,k.start]; rfl, h.rate.sub k.rate⟩

theorem mul (h : Tracks F a) (k : Tracks G b) : Tracks (fun t => F t * G t) (a ⋆ b) := by
  refine ⟨by rw [h.start,k.start]; rfl, ?_⟩
  have hu := h.rate.mul k.rate
  rw [k.start,h.start] at hu
  exact hu

theorem d (h : Tracks F a) (i : I) :
    Tracks (fun t => chart.d i (F t)) (jetD chart i a) :=
  ⟨congrArg _ h.start, h.rate.d i⟩

theorem congr (h : Tracks F a) (he : F =ᶠ[𝓝 0] G) : Tracks G a :=
  ⟨he.self_of_nhds.symm.trans h.start, h.rate.congr he⟩

theorem sum {ι : Type} (S : Finset ι) {A : ι → ℝ → R} {B : ι → Jet R}
    (h : ∀ i, Tracks (A i) (B i)) :
    Tracks (fun t => ∑ i ∈ S, A i t) (∑ i ∈ S, B i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem fifth {f h : R} (u : Tracks F (f,h)) :
    Tracks (fun t => F t ^ 5) (f ^ 5, 5 * f ^ 4 * h) := by
  have y := (((u.mul u).mul u).mul u).mul u
  have h1 (x : R) : x ^ 5 = x*x*x*x*x := by ring
  have e : (f,h) ⋆ (f,h) ⋆ (f,h) ⋆ (f,h) ⋆ (f,h) = (f^5, 5 * f^4 * h) := by
    apply Prod.ext <;> simp only [jetMul] <;> ring
  rw [e] at y
  simpa only [h1] using y

theorem average (h : Tracks F a) :
    HasDerivAt (fun t => avg (F t)) (avg a.2) 0 := h.rate.base.average

end Tracks

def TracksT (F : ℝ → Tensor R) (A : Tensor (Jet R)) :=
  ∀ i j, Tracks (fun t => F t i j) (A i j)

namespace TracksT
variable {F G : ℝ → Tensor R} {A B : Tensor (Jet R)}

theorem line (a h : Tensor R) :
    TracksT (fun t : ℝ => a + t • h) (jetT a h) := fun _ _ => Tracks.line _ _

theorem transpose (u : TracksT F A) :
    TracksT (fun t => ADM.transpose (F t)) (ADM.transpose A) := fun i j => u j i

theorem act (u : TracksT F A) (v : TracksT G B) :
    TracksT (fun t => ADM.act (F t) (G t)) (actJ A B) := by
  intro i j
  exact Tracks.sum Finset.univ (A := fun k t => F t i k * G t k j)
    (B := fun k => A i k ⋆ B k j) (fun k => (u i k).mul (v k j))

theorem pair (u : TracksT F A) (v : TracksT G B) :
    Tracks (fun t => ADM.pair (F t) (G t)) (jetPair A B) :=
  Tracks.sum Finset.univ (A := fun i t => ∑ j, F t i j * G t i j)
    (B := fun i => ∑ j, A i j ⋆ B i j) fun i =>
      Tracks.sum Finset.univ (A := fun j t => F t i j * G t i j)
        (B := fun j => A i j ⋆ B i j) fun j => (u i j).mul (v i j)

theorem lie (u : TracksT F A) (X : Vec R) :
    TracksT (fun t => ADM.lie chart X (F t)) (lieJet chart X A) := by
  intro i j
  unfold ADM.lie lieJet
  refine Tracks.sum Finset.univ
    (A := fun k t => X k * chart.d k (F t i j) + F t k j * chart.d i (X k) +
      F t i k * chart.d j (X k)) ?_
  intro k
  exact (((Tracks.const _).mul ((u i j).d k)).add ((u k j).mul (Tracks.const _))).add
    ((u i k).mul (Tracks.const _))

end TracksT

#print axioms Tracks.const
#print axioms Tracks.line
#print axioms Tracks.add
#print axioms Tracks.sub
#print axioms Tracks.mul
#print axioms Tracks.d
#print axioms Tracks.congr
#print axioms Tracks.sum
#print axioms Tracks.fifth
#print axioms Tracks.average
#print axioms TracksT.line
#print axioms TracksT.transpose
#print axioms TracksT.act
#print axioms TracksT.pair
#print axioms TracksT.lie

end ADM.SplitADM
