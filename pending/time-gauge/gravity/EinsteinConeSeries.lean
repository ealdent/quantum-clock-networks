import DeSitterBurstDecay

/-! # Single-site radial powers on the full three-dimensional lattice

The comparison includes the coordinate planes by assigning the value
one to the isolated zero of each one-dimensional majorant.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Shell
open Filter Flow.DeSitter.Torus
open Real
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 850000
open Flow.DeSitter (Label freq freq_ge freq_pos freq_sq)
variable {w : ℝ}

private def sliceBound (w : ℝ) (i : ℤ) :=
  |(i:ℝ)| ^ (-(w/3)) + if i = 0 then (1:ℝ) else 0

private theorem slice_nonneg (w : ℝ) : 0 ≤ sliceBound w := by
  intro i
  change 0 ≤ sliceBound w i
  unfold sliceBound
  split <;> positivity

private theorem slice_sum (hw : 3 < w) : Summable (sliceBound w) := by
  have hz : Summable (fun i : ℤ => if i = 0 then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by intro i hi; simp_all)
  exact (Real.summable_abs_int_rpow (b := w/3) (by linarith)).add hz

private theorem slice_le (hw : 3 < w) {k : ℝ} (i : ℤ) (hk : 1 ≤ k)
    (h : (i:ℝ)^2 ≤ k^2) : k ^ (-(w/3)) ≤ sliceBound w i := by
  unfold sliceBound
  by_cases hi : i = 0
  · rw [if_pos hi]
    exact (rpow_le_one_of_one_le_of_nonpos hk (by linarith)).trans
      (le_add_of_nonneg_left (by positivity))
  rw [if_neg hi,add_zero]
  refine rpow_le_rpow_of_nonpos (abs_pos.mpr (Int.cast_ne_zero.mpr hi)) ?_ (by linarith)
  exact (sq_le_sq₀ (abs_nonneg _) (zero_le_one.trans hk)).mp (by rwa [sq_abs])

private theorem radial (hw : 3 < w) : Summable (fun m : Label => freq m ^ (-w)) := by
  have p := slice_nonneg w
  have h := slice_sum hw
  have cube := h.mul_of_nonneg (h.mul_of_nonneg h p p) p (fun _ => mul_nonneg (p _) (p _))
  have nz := cube.comp_injective
    (Subtype.val_injective (p := fun x : Flow.DeSitter.Triple => x ≠ 0))
  have all := nz.mul_of_nonneg (hasSum_fintype (fun _ : Fin 2 => (1:ℝ))).summable
    (fun _ => mul_nonneg (p _) (mul_nonneg (p _) (p _))) (fun _ => zero_le_one)
  refine Summable.of_nonneg_of_le (fun m => rpow_nonneg (freq_pos m).le _) ?_ all
  intro m
  let x := m.1.val
  change freq m ^ (-w) ≤ sliceBound w x.1 * (sliceBound w x.2.1 * sliceBound w x.2.2) * 1
  have hm := freq_ge m
  have eq : freq m ^ 2 = (x.1:ℝ)^2 + (x.2.1:ℝ)^2 + (x.2.2:ℝ)^2 := freq_sq m
  have a := slice_le hw x.1 hm (by nlinarith [sq_nonneg (x.2.1:ℝ),sq_nonneg (x.2.2:ℝ)])
  have b := slice_le hw x.2.1 hm (by nlinarith [sq_nonneg (x.1:ℝ),sq_nonneg (x.2.2:ℝ)])
  have c := slice_le hw x.2.2 hm (by nlinarith [sq_nonneg (x.1:ℝ),sq_nonneg (x.2.1:ℝ)])
  rw [mul_one,show -w = -(w/3)*(↑(3:ℕ):ℝ) by push_cast; ring,
    rpow_mul_natCast (freq_pos m).le,pow_succ',pow_two]
  have hp := rpow_nonneg (freq_pos m).le (-(w/3))
  exact mul_le_mul a (mul_le_mul b c hp (p _)) (mul_nonneg hp hp) (p _)

theorem site_sum (hw : 3 < w) : Summable (fun s : Site => siteK s ^ (-w)) := by
  have hi : Function.Injective (fun s : Site => indices (idx s 0)) := by
    intro a b h
    have hh := indices.injective h
    exact Prod.ext (congrArg (fun z : TensorForm.Index => z.1) hh)
      (congrArg (fun z => z.2.1) hh)
  simpa only [Function.comp_def,indices_freq,siteK] using (radial hw).comp_injective hi

def pairBound (w : ℝ) (z : (Site × Site) × Fin 2) :=
  siteK z.1.1 ^ (-w) * siteK z.1.2 ^ (-w)

theorem pair_sum (hw : 3 < w) : Summable (pairBound w) := by
  have p : 0 ≤ (fun s : Site => siteK s ^ (-w)) := fun s => rpow_nonneg (siteK_pos s).le _
  have h := (site_sum hw).mul_of_nonneg (site_sum hw) p p
  simpa only [mul_one,pairBound] using h.mul_of_nonneg
    (hasSum_fintype (fun _ : Fin 2 => (1:ℝ))).summable
    (fun _ => mul_nonneg (p _) (p _)) (fun _ => zero_le_one)

#print axioms site_sum
#print axioms pair_sum

end ADM.Quantum.HJ.TensorCubic.Shell
