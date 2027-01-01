import LatticeExactSource
import LatticeExactParam

/-! # Uniform analytic bounds for the prescribed variation and flux -/
noncomputable section
namespace ADM.Quantum.LatticeExact
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 500000
open LatticeLift
open LatticeCharge (Site Data charge)

structure Control (h : Tensor R) (H : ℝ) : Prop where
  cost : Mcost (fun _ => h) H
  gradient : ∀ k, Mcost (fun _ => dT chart k h) H

variable {h k : Tensor R} {X : Mat} {H K a p : ℝ}

theorem control (hh : Fourier h) : ∃ H, Control h H := by
  obtain ⟨b,hb,hv⟩ := Mcost.fixed hh
  choose g hg hd using fun j => Mcost.fixed (h := dT chart j h) (fun l m => (hh l m).d j)
  refine ⟨b + ∑ i, g i,hv.mono (le_add_of_nonneg_right
    (Finset.sum_nonneg (fun i _ => (hg i).le))),fun j => (hd j).mono ?_⟩
  exact (Finset.single_le_sum (f := g) (fun i _ => (hg i).le) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left hb.le)

theorem Control.flux (hh : Control h H) (hx : Mcost X a) (j : I) :
    Weak (fun s => LatticeLift.flux h (X s) j) (27*H*a) := by
  rw [show 27*H*a = 3*(3*(a*H+(a*H+a*H))) by ring]
  unfold LatticeLift.flux
  exact Fits.entries fun i => Fits.entries fun l =>
    ((hx i l).mul (hh.gradient j i l)).weak.sub
      ((((hx i l).mul (hh.cost j l)).d i).add (((hx i l).mul (hh.cost i j)).d l))

theorem cost_delta : Mcost (fun _ => delta) 1 := by
  intro i j
  by_cases hj : i=j
  · subst j
    simp only [delta,if_true]
    exact Cost.one
  · simp only [delta,if_neg hj]
    exact Fits.zero.mono zero_le_one

theorem Control.metric (hh : Control h H) {δ : ℝ}
    (hp : Cost (param δ) p) (hle : p ≤ 1)
    (he : ∀ s, (g (path h (amp δ s))).q = delta + amp δ s • h) :
    Mcost (fun s => (g (path h (amp δ s))).q) (1+H) := by
  simp only [he]
  have hx : Mcost (fun s => amp δ s • h) (p*H) := hh.cost.times (f := amp δ) hp
  exact (cost_delta.add hx).mono (by nlinarith [hh.cost.nonneg])

theorem amp_square {δ : ℝ} (hp : Cost (param δ) p) :
    Cost (fun s => (amp δ s)^2 • (1:R)) (p*p) := by
  have e : (fun s => (amp δ s)^2 • (1:R)) = param δ * param δ := by
    funext s
    rw [Pi.mul_apply,param,smul_mul_assoc,one_mul,smul_smul,sq]
  rw [e]
  exact hp.mul hp

theorem Mcost.moved {δ : ℝ} (hk : Mcost (fun _ => k) K) (hx : Mcost X a)
    (hp : Cost (param δ) p) :
    Mcost (fun s => amp δ s • k + (amp δ s)^2 • X s) (p*K+p*p*a) :=
  (hk.times (f := amp δ) hp).add (hx.times (f := fun s => (amp δ s)^2) (amp_square hp))

#print axioms Control.flux
#print axioms Mcost.moved
end ADM.Quantum.LatticeExact
