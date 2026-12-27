import Formal.ClockSevenStepsAverage

/-!
All seven steps are positive and at most a quarter period when the scale is at most one sixty-fourth. Even these steps exclude any fourteen-port reader for the four known populations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SevenSteps
open Readout Resonance Register Offset Apparatus Grouped

open PortCut (candidates Ordered)
open PortPoly (skew)
open LagMoment (Terms)
open BlindStep (Reads Physical)
open scoped Real
variable {a e n : ℕ} {i : Fin 4} {j : Fin 7} {t p δ : ℝ}
variable {f g : ℝ → ℝ → ℝ} {S T : Set ℝ}

def gap (δ : ℝ) (j : Fin 7) := Real.arccos (1 - δ * value j)
def steps (δ : ℝ) := Set.range (gap δ)

theorem range (u : δ ∈ Set.Ioc (0:ℝ) (1/64)) (j : Fin 7) :
    gap δ j ∈ Set.Ioo (0:ℝ) π ∧ PortRead.gain (gap δ j) = δ * value j := by
  have v : ∀ j, 0 < value j ∧ value j ≤ 64 := by decide
  have y : 0 < δ * value j := mul_pos u.1 (by exact_mod_cast (v j).1)
  have b : δ * value j ≤ 1 := by
    have h : (value j:ℝ) ≤ 64 := by exact_mod_cast (v j).2
    nlinarith [u.1,u.2]
  have c : Real.cos (gap δ j) = 1-δ*value j :=
    Real.cos_arccos (by linarith) (by linarith)
  refine ⟨⟨Real.arccos_pos.mpr (by linarith),?_⟩,by rw [PortRead.gain,c];ring⟩
  apply (show gap δ j ≤ π from Real.arccos_le_pi _).lt_of_ne
  intro e
  rw [e,Real.cos_pi] at c
  linarith

theorem listed (i : Fin 4) : population i ∈ family ∧ population i ∈ Set.Icc (0:ℝ) 1 := by
  fin_cases i <;> norm_num [population,family,PortCut.candidates]

theorem excluded (w : Terms n f) (k : n ≤ 11) (u : δ ∈ Set.Ioc (0:ℝ) (1/64))
    (m : ∀ p ∈ family, ∀ t ∈ steps δ, 0 < skew p * f p (PortRead.gain t)) : False := by
  have q (i : Fin 4) : 0 < skew (population i) * row δ f i := by
    apply preserve
    intro j
    rw [← (range u j).2]
    exact m _ (listed i).1 _ ⟨j,rfl⟩
  have r := balance δ w k
  have o := q 0
  have b := q 1
  have c := q 2
  have d := q 3
  rw [show population 2 = 3/10 from rfl] at c
  rw [show population 3 = 3/5 from rfl] at d
  norm_num [population,PortPoly.skew,PortPoly.overlap] at o b c d
  linarith

theorem valid : family ⊆ Set.Icc (0:ℝ) 1 := by
  intro p h
  simp only [family,PortCut.candidates,Set.mem_setOf_eq,List.mem_cons,List.not_mem_nil,
    or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> norm_num

theorem short (u : δ ∈ Set.Ioc (0:ℝ) (1/64)) : steps δ ⊆ Set.Ioo (0:ℝ) π := by
  rintro _ ⟨j,rfl⟩
  exact (range u j).1

theorem lower (g : Reads family (steps δ) n) (u : δ ∈ Set.Ioc (0:ℝ) (1/64)) : 15 ≤ n := by
  by_contra! h
  obtain ⟨l,k,M,_,a⟩ := g
  obtain ⟨f,w,m⟩ := BlindCost.physical M l.label
  unfold BlindStep.width at k
  exact excluded w (by omega) u (fun p y t r => m p (valid y) t (short u r) (a p y t r))

theorem exact_cost (u : δ ∈ Set.Ioc (0:ℝ) (1/64)) (n : ℕ) :
    (Reads family (steps δ) n ↔ 15 ≤ n) ∧ (Physical family (steps δ) n ↔ 15 ≤ n) := by
  have p : 15 ≤ n → Physical family (steps δ) n := by
    intro h
    obtain ⟨l,k,M,g,q⟩ := (BlindCost.quartet n).2.mpr h
    refine ⟨l,k,M,g,fun x e t b => ?_⟩
    obtain ⟨j,rfl⟩ := b
    exact q x e _ (range u j).1
  exact ⟨⟨fun w => lower w u,fun r => BlindStep.forget (p r)⟩,
    ⟨fun w => lower (BlindStep.forget w) u,p⟩⟩

end ClockNetwork.SevenSteps
