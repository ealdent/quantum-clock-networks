import Formal.ClockSignWindowSpan

/-!
Gluing overlapping windows. Local phase compatibility at distances at most d already forces one unitary matching the infinite list of rays.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}
variable {r : ℕ → ℂ}

def Agrees (f g : ℕ → X → ℂ) (c : ℕ → ℂ) (i j : ℕ) :=
  dot (f i) (f j) = conj (c i) * c j * dot (g i) (g j)

def Strip (d : ℕ) (f g : ℕ → X → ℂ) (c : ℕ → ℂ) :=
  (∀ i, Complex.normSq (c i) = 1) ∧
  ∀ i j, i ≤ j → j ≤ i+d → Agrees f g c i j

theorem phased : Agrees f g c i j ↔
    dot (f i) (f j) = dot (c i • g i) (c j • g j) := by
  rw [dot_scale_l,dot_scale_r,← mul_assoc,Agrees]

theorem other (h : Agrees f g c i j) : Agrees f g c j i := by
  rw [phased,← dual,phased.mp h,dual]

theorem begin_frame (h : Strip d f g c) :
    ∃ U, BasisChange U ∧ ∀ i < d, U *ᵥ f i = c i • g i := by
  have a : ∀ i j : Fin d, dot (f i.val) (f j.val) =
      dot (c i.val • g i.val) (c j.val • g j.val) := by
    intro i j
    apply phased.mp
    rcases le_total i.val j.val with t|t
    · exact h.2 _ _ t (by omega)
    exact other (h.2 _ _ t (by omega))
  obtain ⟨V,u,z⟩ := (gram (f:=sectionOf f d)
    (g:=fun i => c i.val • g i.val)).mpr a
  exact ⟨V,u,fun i l => z ⟨i,l⟩⟩

theorem advance (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (h : Strip d f g c) (e : BasisChange U) (p : d ≤ n)
    (a : ∀ i < n, U *ᵥ f i = c i • g i) :
    U *ᵥ f n = c n • g n := by
  let y := U *ᵥ f n - c n • g n
  have z (i : ℕ) (l : i < n) (k : n ≤ i+d) : dot y (U *ᵥ f i) = 0 := by
    rw [← dual]
    have m := phased.mp (h.2 i n l.le k)
    unfold y
    rw [dot_sub_r,preserve e,m,a i l,sub_self,map_zero]
  have r := past (frame u e) b p z
  have t : dot y (g n) = 0 := by
    apply past v b p
    intro i l k
    have m := z i l k
    have ne : c i ≠ 0 := fun q => by simpa [q] using h.1 i
    rw [a i l,dot_scale_r] at m
    exact (mul_eq_zero.mp m).resolve_left ne
  have w : dot y y = 0 := by
    change dot y (U *ᵥ f n - c n • g n) = _
    rw [dot_sub_r,r,dot_scale_r,t,mul_zero,sub_zero]
  rw [dot_self,Complex.ofReal_eq_zero,weight_zero] at w
  exact sub_eq_zero.mp w

end ClockNetwork.SignWindow
