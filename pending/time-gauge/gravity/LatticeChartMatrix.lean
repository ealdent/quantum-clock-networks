import LatticeChartComplete
import LatticeChartProduct
import LatticeLiftExtension

/-! # Matrix families and their Fourier bounds -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open LatticeLift

abbrev Mat (E : Type) := E → Tensor R
abbrev RHS (E : Type) := (Family E) × (I → (Family E))

def Mcost (X : (Mat E)) (r : ℝ) : Prop := ∀ i j, Cost (fun s => X s i j) r

variable {X Y : (Mat E)} {r u : ℝ} {h : Tensor R}

theorem Mcost.zero : Mcost (0 : Mat E) 0 := fun _ _ => Fits.zero

theorem Mcost.nonneg (hx : Mcost X r) : 0 ≤ r := (hx 0 0).nonneg

theorem Mcost.mono (hx : Mcost X r) (he : r ≤ u) : Mcost X u := fun i j => (hx i j).mono he

theorem Mcost.add (hx : Mcost X r) (hy : Mcost Y u) : Mcost (X+Y) (r+u) :=
  fun i j => (hx i j).add (hy i j)

theorem Mcost.fixed (hh : Fourier h) : ∃ r, 0 < r ∧ Mcost (fun _ : E => h) r := by
  choose b hb using fun i j => Cost.fixed (E:=E) (hh i j)
  have he (i j : I) : 0 ≤ b i j := (hb i j).nonneg
  refine ⟨1 + ∑ i, ∑ j, b i j,add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => he i j),fun i j => (hb i j).mono ?_⟩
  refine le_trans ?_ (le_add_of_nonneg_left one_pos.le)
  have h₁ : b i j ≤ ∑ l, b i l := Finset.single_le_sum (f := b i) (fun l _ => he i l)
    (Finset.mem_univ j)
  exact h₁.trans (Finset.single_le_sum (f := fun l => ∑ k, b l k)
    (fun l _ => Finset.sum_nonneg fun k _ => he l k) (Finset.mem_univ i))

theorem Mcost.trace (hx : Mcost X r) : Cost (fun s => pair delta (X s)) (3*r) := by
  simp only [pair_delta,diag]
  exact Fits.entries fun i => hx i i

theorem Mcost.pair (hx : Mcost X r) (hy : Mcost Y u) :
    Cost (fun s => ADM.pair (X s) (Y s)) (9*r*u) := by
  rw [show 9*r*u=3*(3*(r*u)) by ring]
  unfold ADM.pair
  exact Fits.entries fun i => Fits.entries fun j => (hx i j).mul (hy i j)

theorem Mcost.both (hx : Mcost X r) (hy : Mcost Y u) :
    Mcost (fun s => ADM.both (X s) (Y s)) (9*r*r*u) := by
  intro i j
  rw [show 9*r*r*u=3*(r*(3*(r*u))) by ring]
  unfold ADM.both
  exact Fits.entries fun k => (hx i k).mul (Fits.entries fun l => (hx j l).mul (hy k l))

theorem Mcost.kin {q : (Mat E)} {v : ℝ} (hq : Mcost q v) (hx : Mcost X r) (hy : Mcost Y u) :
    Cost (fun s => LatticeLift.kin (q s) (X s) (Y s)) (122*v*v*r*u) := by
  have h₀ := (hx.pair (hq.both hy)).sub
    ((Cost.real (1/2)).mul ((hq.pair hx).mul (hq.pair hy)))
  refine h₀.mono ?_
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hn := hx.nonneg
  have hm := hy.nonneg
  linarith [mul_nonneg (sq_nonneg v) (mul_nonneg hn hm)]

theorem Mcost.div (hx : Mcost X r) (j : I) :
    Weak (fun s => divT chart (X s) j) (3*r) := by
  unfold divT
  exact Fits.entries fun i => (hx i j).d i

theorem Cost.times {f : E → ℝ} {g : (Family E)}
    (hf : Cost (fun s => f s • (1:R)) r) (hg : Cost g u) :
    Cost (fun s => f s • g s) (r*u) := by
  have e : (fun s => f s • (1:R)) * g = fun s => f s • g s := by
    funext s
    simp only [Pi.mul_apply,smul_mul_assoc,one_mul]
  rw [← e]
  exact hf.mul hg

theorem Mcost.times {f : E → ℝ} (hx : Mcost X r)
    (hf : Cost (fun s => f s • (1:R)) u) : Mcost (fun s => f s • X s) (u*r) :=
  fun i j => hf.times (hx i j)

#print axioms Mcost.kin
#print axioms Mcost.fixed
end ADM.Quantum.LatticeChart
