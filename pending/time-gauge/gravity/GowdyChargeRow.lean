import GowdyChargeRowWeight

/-! # Scalar coefficient equations at every fixed charge magnitude -/

noncomputable section
namespace ADM.Gowdy.VolumeUV.Charged
open Weyl (phase)
open scoped Topology
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

private theorem label_fst_ne (z : Labels) : z.val.1 ≠ 0 := by
  have h : ‖z.val.1‖^2 - ‖z.val.2‖^2 = 1 := z.property
  exact norm_pos_iff.mp (by nlinarith only [norm_nonneg z.val.1,sq_nonneg ‖z.val.2‖,h])

/-- The phase offset restores the frequency of the extra unpaired quanta. -/
theorem amp_deriv (d : ℕ) (w a b : ℝ) (z : Labels) (j : ℕ) :
    HasDerivAt (fun t => phase (offset d w a t) * amp d (labelStep w a t z) j)
      (row d w b (fun i => phase (offset d w a b) * amp d (labelStep w a b z) i) j) b := by
  let u (t : ℝ) := (labelStep w a t z).val.1
  let v (t : ℝ) := (labelStep w a t z).val.2
  let W := -Complex.I * (w:ℂ) * (Real.exp b:ℂ)
  let P (t : ℝ) := phase (offset d w a t)
  let A (t : ℝ) := P t * (u t)⁻¹^(d+1)
  let R (t : ℝ) := v t / u t
  have hu : u b ≠ 0 := label_fst_ne _
  have h : Evolves w u v := transport_evolves w a z.val
  have hi : HasDerivAt (fun t => (u t)⁻¹) (-(u b)⁻¹ * R b / 2) b := by
    have he := (hasDerivAt_const b (1:ℂ)).div (h.du b) hu
    simp only [Pi.div_def,one_div] at he
    refine he.congr_deriv ?_
    unfold R
    field_simp
    ring
  have hp : HasDerivAt P (P b * ((d:ℂ)/2 * W)) b := by
    have he := ((Real.hasDerivAt_exp b).const_sub (Real.exp a)).const_mul ((d:ℝ)/2*w)
    refine (VolumeSubtract.phase_deriv he).congr_deriv ?_
    unfold P offset W
    push_cast
    ring
  have hA : HasDerivAt A (((d:ℂ)/2 * W + ((d:ℂ)+1)*(-1/2)*R b) * A b) b := by
    refine (hp.fun_mul (hi.fun_pow (d+1))).congr_deriv ?_
    simp only [A,Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
    ring
  have hR : HasDerivAt R (1/2 + W*R b + (-1/2)*(R b)^2) b := by
    refine ((h.dv b).div (h.du b) hu).congr_deriv ?_
    unfold R W
    field_simp
    ring
  have hf (t : ℝ) (i : ℕ) :
      phase (offset d w a t) * amp d (labelStep w a t z) i =
        coeff d i * A t * R t ^ i := by
    unfold amp A R P u v
    ring
  simp only [row,hf]
  refine (weighted_deriv d j (L := 1/2) (U := -1/2)
    (D := (d:ℂ)/2 * W) (V := W) hA hR).congr_deriv ?_
  unfold W
  ring

/-- The generator of the uncentered shear is `i/2` times the full
quadrature square. Its diagonal includes the unit vacuum term. -/
def pushRow (d : ℕ) (x : ℕ → ℂ) (j : ℕ) : ℂ :=
  Complex.I/2 * ((2*(j:ℂ)+(d:ℂ)+1)*x j + link d j * x (j-1) + link d (j+1) * x (j+1))

theorem push_amp_deriv (d : ℕ) (g : ℝ) (z : Labels) (j : ℕ) :
    HasDerivAt (fun t => amp d (kickLabel t z) j) (pushRow d (amp d (kickLabel g z)) j) g := by
  let u (t : ℝ) := (kickLabel t z).val.1
  let v (t : ℝ) := (kickLabel t z).val.2
  let A (t : ℝ) := (u t)⁻¹^(d+1)
  let R (t : ℝ) := v t / u t
  have hu : u g ≠ 0 := label_fst_ne _
  have hs : u g + v g = z.val.1 + z.val.2 := by
    simp only [u,v,kickLabel_val,kick]
    ring
  have hd := (((hasDerivAt_id' g).ofReal_comp.const_mul Complex.I).div_const 2).mul_const
    (z.val.1 + z.val.2)
  have du : HasDerivAt u (-(Complex.I/2 * (u g + v g))) g := by
    rw [hs]
    exact (hd.const_sub z.val.1).congr_deriv (by simp)
  have dv : HasDerivAt v (Complex.I/2 * (u g + v g)) g := by
    rw [hs]
    exact (hd.const_add z.val.2).congr_deriv (by simp)
  have hi : HasDerivAt (fun t => (u t)⁻¹) (Complex.I/2 * (u g)⁻¹ * (1+R g)) g := by
    have he := (hasDerivAt_const g (1:ℂ)).div du hu
    simp only [Pi.div_def,one_div] at he
    refine he.congr_deriv ?_
    unfold R
    field_simp
    ring
  have hA : HasDerivAt A ((((d:ℂ)+1)*(Complex.I/2) + ((d:ℂ)+1)*(Complex.I/2)*R g) * A g) g := by
    refine (hi.fun_pow (d+1)).congr_deriv ?_
    simp only [A,Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
    ring
  have hR : HasDerivAt R (Complex.I/2 + Complex.I*R g + (Complex.I/2)*(R g)^2) g := by
    refine (dv.div du hu).congr_deriv ?_
    unfold R
    field_simp
    ring
  have hf (t : ℝ) (i : ℕ) : amp d (kickLabel t z) i = coeff d i * A t * R t ^ i := rfl
  simp only [pushRow,hf]
  refine (weighted_deriv d j (L := Complex.I/2) (U := Complex.I/2)
    (D := ((d:ℂ)+1)*(Complex.I/2)) (V := Complex.I) hA hR).congr_deriv ?_
  ring

#print axioms amp_deriv
#print axioms pushRow
#print axioms push_amp_deriv

end ADM.Gowdy.VolumeUV.Charged
