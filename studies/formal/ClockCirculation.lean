import Formal.ClockReversal

/-!
Each elementary blank-to-blank slide is an actual off-diagonal
entry of the wall Hamiltonian. Its current can be read with two
quadrature outcomes. A single ring suffices to distinguish the two
stationary preparations related by complex conjugation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate

def dock (i : Wall.Index n q) := coordinate (i,start n)
def dockWeight (n : ℕ) [NeZero n] [Fact (2 < n)] := profile n (baseRate n) (start n)

theorem quadrature (a b : ℂ) :
    (Complex.normSq (a-Complex.I*b) - Complex.normSq (a+Complex.I*b))/2 = flow a b := by
  simp only [Complex.normSq_apply,flow,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
  ring

variable (b : Bool)
omit [Fact (2 < n)] in
theorem phase_pair (a : ℝ) (t : ZMod n) :
    flow (a * phase b t) (a * phase b (t+1)) = 2*a^2*(phase b (1:ZMod n)).im := by
  have k : conj (a * phase b t) * (a * phase b (t+1)) = ↑(a^2) * phase b (1:ZMod n) := by
    rw [map_mul,Complex.conj_ofReal,phase_add,Complex.ofReal_pow]
    linear_combination (↑a:ℂ)^2 * phase b (1:ZMod n) * phase_norm b t
  rw [flow,k,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]; ring

variable (e : (n:ZMod q) ≠ 0)
include e
omit [NeZero q] in
theorem slide (i : Wall.Index n q) : Wall.Bond (rule n) (dock i) (dock (i+1)) :=
  (moves e ..).mpr (Or.inr ⟨Or.inr rfl,rfl,rfl⟩)

omit [NeZero q] in
theorem dock_wave (i : Wall.Index n q) :
    travel b n q (dock i) = ↑(scale n q * dockWeight n) * phase b i.1 := by
  rw [dock,travel,locate_value e,pattern,tone,dockWeight,Complex.ofReal_mul]
  ring

theorem slide_current (i : Wall.Index n q) :
    marginal (joint b n q) (dock i) (dock (i+1)) =
    (scale n q * dockWeight n)^2 * (phase b (1:ZMod n)).im := by
  rw [marginal_entry b _ _ e,current,if_pos (slide e i),dock_wave b e,dock_wave b e]
  change flow _ (↑(scale n q * dockWeight n) * phase b (i.1+1)) / 2 = _
  rw [phase_pair]; ring

def circulation (w : Twin (Basis n q)) :=
  ∑ i : Wall.Index n q, marginal w (dock i) (dock (i+1))

theorem flux_law : circulation (joint b n q) = dockWeight n^2 * (phase b (1:ZMod n)).im := by
  simp only [circulation,slide_current b e,sum_const,card_univ,Wall.Index,Fintype.card_prod,
    ZMod.card,nsmul_eq_mul,Nat.cast_mul,mul_pow]
  linear_combination dockWeight n^2 * (phase b (1:ZMod n)).im * scaling (n:=n) (q:=q)

theorem direction :
    0 < circulation (joint false n q) ∧
    circulation (joint true n q) = -circulation (joint false n q) ∧
    (∀ x y, Complex.normSq (joint true n q x y) = Complex.normSq (joint false n q x y)) := by
  rw [flux_law false e,flux_law true e]
  refine ⟨mul_pos (sq_pos_of_pos (positive ..)) forward_im,?_,fun x y => same_picture false x y e⟩
  rw [← Bool.not_false,phase_conj,Complex.conj_im,mul_neg]

end ClockNetwork.Resonance
