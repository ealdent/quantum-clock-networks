import Formal.ClockRayFrameSquare

/-!
Fill in a disconnected overlap graph one kernel support at a time. Normalize only at nonzero coordinates, leaving no assumption of nonvanishing pairwise overlaps.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}

theorem magnitude {u v p q : ℂ} (e : Complex.normSq p = Complex.normSq q)
    (a : u*p = v*q) (h : p ≠ 0) : ‖u‖ = ‖v‖ := by
  have d : ‖p‖ = ‖q‖ := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at e
    nlinarith [norm_nonneg p,norm_nonneg q]
  have b := congrArg norm a
  rw [norm_mul,norm_mul,← d] at b
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr h) b

def normalize (z : ℂ) := z / (‖z‖:ℂ)

theorem normalized (h : a ≠ 0) : Complex.normSq (normalize a) = 1 := by
  rw [normalize,Complex.normSq_div,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq,← pow_two]
  exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr h))

theorem carry {u v p q k l : ℂ} (e : Complex.normSq p = Complex.normSq q)
    (a : u*p = v*q) (b : u = 0 → v = 0 → k*p = l*q) :
    (if u = 0 then k else normalize u) * p =
      (if v = 0 then l else normalize v) * q := by
  by_cases h : p = 0
  · have f : q = 0 := Complex.normSq_eq_zero.mp (e.symm.trans (by simp [h]))
    rw [h,f,mul_zero,mul_zero]
  have n := magnitude e a h
  have m : u = 0 ↔ v = 0 := by rw [← norm_eq_zero (a:=u),n,norm_eq_zero]
  by_cases z : u = 0
  · rw [if_pos z,if_pos (m.mp z)]
    exact b z (m.mp z)
  rw [if_neg z,if_neg (mt m.mpr z),normalize,normalize,n,div_mul_eq_mul_div,
    div_mul_eq_mul_div,a]

theorem parts (u : Normal f) (v : Normal g) (p : Paired f g)
    (h : ∀ t, loopValue t f = loopValue t g) (s : Finset Y) :
    ∃ d : Y → ℂ, (∀ i, Complex.normSq (d i) = 1) ∧
      ∀ i ∈ s, ∀ j ∈ s, d i * dot (f i) (f j) = d j * dot (g i) (g j) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|a
    · exact ⟨fun _ => 1,by simp⟩
    obtain ⟨c,⟨i,e,z⟩,q⟩ := kernel u v h a
    let t := s.filter (fun j => c j = 0)
    have r : t ⊂ s := by
      refine ⟨filter_subset _ _,fun k => z ?_⟩
      exact (mem_filter.mp (k e)).2
    obtain ⟨d,w,b⟩ := ih t r
    refine ⟨fun j => if c j = 0 then d j else normalize (c j),?_,?_⟩
    · intro j
      dsimp only
      split
      · exact w _
      · exact normalized (by assumption)
    intro j y k m
    apply carry (p j k) (consistency p q j y k m)
    exact fun x l => b j (mem_filter.mpr ⟨y,x⟩) k (mem_filter.mpr ⟨m,l⟩)

theorem compatible (u : Normal f) (v : Normal g) (p : Paired f g)
    (h : ∀ t, loopValue t f = loopValue t g) : ∃ c, Compatible f g c := by
  obtain ⟨d,a,b⟩ := parts u v p h univ
  refine ⟨d,a,fun i j => ?_⟩
  rw [mul_assoc,← b i (mem_univ i) j (mem_univ j),← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self,a,Complex.ofReal_one,one_mul]

end ClockNetwork.RayFrame
