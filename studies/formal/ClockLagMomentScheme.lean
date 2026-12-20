import Formal.ClockLagMomentPick

/-!
Choose moments that remove half the powers of the population overlap. The weights may depend on the population because they are used to test a claimed uniform sign, never by the physical detector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagMoment
open Readout Resonance Register Offset Apparatus Grouped

open Filter Topology
open scoped Real Matrix
variable {N i j e a b k m n : ℕ} {h u δ p t x : ℝ} {S : Set ℝ}
open PortPoly (Witness)
open PortCut (Ordered changes candidates)

def reduceBy (e : ℕ) := (e+1)/2

structure Scheme (S : Set ℝ) (N : ℕ) where
  ratio : ℝ
  coeff : ℕ → ℝ
  mass : ℝ → Keys N → ℝ
  positive : 0 < ratio
  small : ratio < 1
  good : ∀ p ∈ S, ∀ j, 0 < mass p j
  exact_moments : ∀ p (δ : ℝ) (e : ℕ), e ≤ N →
    (∑ j, mass p j * (node N ratio δ j)^e) =
      δ^e * coeff e * ((PortPoly.overlap p)^reduceBy e)⁻¹

theorem exists_scheme (s : S.Finite) (u : S ⊆ Set.Ioo (0:ℝ) 1) (N : ℕ) :
    Nonempty (Scheme S N) := by
  let v (p : ℝ) (i : Keys N) := ((PortPoly.overlap p)^reduceBy i)⁻¹
  have g (p : ℝ) (a : p ∈ S) (i : Keys N) : 0 < v p i :=
    inv_pos.mpr (pow_pos (mul_pos (u a).1 (sub_pos.mpr (u a).2)) _)
  obtain ⟨h,m,w,a,b,_,o,j⟩ := fit N s v g
  refine ⟨⟨h,fun e => if k : e ≤ N then m ⟨e,by omega⟩ else 0,w,a,b,o,?_⟩⟩
  intro p δ e k
  simp only [dif_pos k]
  exact j p δ ⟨e,by omega⟩

variable (A : Scheme S N)

def Scheme.avg (δ : ℝ) (f : ℝ → ℝ → ℝ) (p : ℝ) :=
  ∑ j, A.mass p j * f p (node N A.ratio δ j)

theorem Scheme.pos {f : ℝ → ℝ → ℝ} (g : p ∈ S) (a : ℝ)
    (h : ∀ j, 0 < a * f p (node N A.ratio δ j)) : 0 < a * A.avg δ f p := by
  rw [Scheme.avg,Finset.mul_sum]
  apply Finset.sum_pos _ univ_nonempty
  intro j _
  rw [mul_left_comm]
  exact mul_pos (A.good _ g _) (h j)

end ClockNetwork.LagMoment
