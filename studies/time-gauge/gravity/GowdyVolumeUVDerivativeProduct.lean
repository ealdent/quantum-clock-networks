import GowdyVolumeUVDerivativeLimit

/-! # Strong derivative of a vacuum-based infinite product on finite words -/
noncomputable section
namespace ADM.Gowdy.VolumeUVProduct
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Vacuum Op Word Space cutoff ket slot cutoff_ket change_apply)
open scoped InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {h : Vacuum H}

theorem product_derivative {f : Word h} {U : ℝ → ℕ → Op H} {Y : ℝ → Space h}
    {a : ℝ} {d : ℕ → H} {w : ℕ → ℝ}
    (hs : ∀ n x, U a n x = x) (hc : ∀ n x, Continuous (fun b => U b n x))
    (hd : ∀ n, HasDerivAt (fun b => U b n (f.val n)) (d n) a)
    (hy : ∀ b, Tendsto (fun N => cutoff h (U b) N (ket f)) atTop (𝓝 (Y b)))
    (hw : Summable w)
    (hb : ∀ᶠ b in 𝓝 a, ∀ n : ℕ, ‖⟪h.val,U b n h.val⟫_ℂ - 1‖ ≤ w n * |b-a|^2) :
    ∃ y : Space h, Tendsto (fun N => ∑ n ∈ Finset.range N, slot f n (d n))
      atTop (𝓝 y) ∧ HasDerivAt Y y a := by
  have ha (N : ℕ) : cutoff h (U a) N (ket f) = ket f := by
    rw [cutoff_ket]
    apply congrArg ket
    apply Subtype.ext
    funext n
    simp [change_apply,hs]
  have he : ket f = Y a := tendsto_nhds_unique
    ((tendsto_const_nhds (x := ket f)).congr (fun n => (ha n).symm)) (hy a)
  exact pass_derivative (X := fun N b => cutoff h (U b) N (ket f))
    (cutoff_derivative (f := f) hs hc hd) (fun N => (ha N).trans he)
    (fun _ hε => derivative_tail (f := f) hy hw hb hε)

#print axioms product_derivative

end ADM.Gowdy.VolumeUVProduct
