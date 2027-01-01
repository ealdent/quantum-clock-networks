import DeSitterFlowPlane
import Mathlib.Analysis.PSeries

/-! # The full nonzero momentum lattice on the three-torus

The two signs of a nonzero wave vector count the two real quadratures
of the ± pair (cosine and sine), once per polarization. No zero mode is
included. A frequency law on these labels retains all degeneracies. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter
open ADM.Gowdy.UV (Step)
open Real Filter
open scoped Topology
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 220000

abbrev Triple := ℤ × ℤ × ℤ
abbrev Vector := {m : Triple // m ≠ 0}
abbrev Label := Vector × Fin 2

def lengthSq (m : Triple) : ℝ :=
  (m.1:ℝ)^2 + (m.2.1:ℝ)^2 + (m.2.2:ℝ)^2

def freq (m : Label) := √(lengthSq m.1.val)

def Square (M : ℝ → Step) : Prop := Summable (fun m : Label => ‖(M (freq m)).beta‖^2)

theorem length_ge (m : Vector) : 1 ≤ lengthSq m.val := by
  have h (x : ℤ) (hx : x ≠ 0) : 1 ≤ (x:ℝ)^2 := by
    have e : 1 ≤ |(x:ℝ)| := by exact_mod_cast Int.one_le_abs hx
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) e 2
  obtain ⟨⟨x,y,z⟩,hm⟩ := m
  change 1 ≤ (x:ℝ)^2 + (y:ℝ)^2 + (z:ℝ)^2
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · have hz : z ≠ 0 := fun he => hm (by rw [hx,hy,he]; rfl)
      nlinarith [h z hz,sq_nonneg (x:ℝ),sq_nonneg (y:ℝ)]
    · nlinarith [h y hy,sq_nonneg (x:ℝ),sq_nonneg (z:ℝ)]
  · nlinarith [h x hx,sq_nonneg (y:ℝ),sq_nonneg (z:ℝ)]

theorem freq_ge (m : Label) : 1 ≤ freq m := one_le_sqrt.mpr (length_ge m.1)
theorem freq_pos (m : Label) : 0 < freq m := lt_of_lt_of_le zero_lt_one (freq_ge m)
theorem freq_sq (m : Label) : freq m ^ 2 = lengthSq m.1.val :=
  sq_sqrt (zero_le_one.trans (length_ge m.1))

def axis (n : ℕ) : Label :=
  (⟨((n:ℤ)+1,0,0),fun h => by
    have e := congrArg Prod.fst h
    change (n:ℤ)+1 = 0 at e
    omega⟩,0)

theorem axis_injective : Function.Injective axis := by
  intro n m h
  have e := congrArg (fun x : Label => x.1.val.1) h
  change (n:ℤ) + 1 = m + 1 at e
  omega

theorem axis_freq (n : ℕ) : freq (axis n) = (n:ℝ)+1 := by
  simp only [freq,axis,lengthSq,Int.cast_add,Int.cast_natCast,Int.cast_one,
    Int.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
  exact sqrt_sq (by positivity)

instance label_infinite : Infinite Label := Infinite.of_injective axis axis_injective

private def kernel (x : ℤ) := |(x:ℝ)| ^ (-(4/3:ℝ)) + (if x = 0 then (1:ℝ) else 0)

private theorem kernel_nonneg : 0 ≤ kernel := by
  intro x
  change 0 ≤ kernel x
  unfold kernel
  split <;> positivity

private theorem kernel_sum : Summable kernel := by
  have h : Summable (fun x : ℤ => if x = 0 then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by intro i hi; simp_all)
  exact (Real.summable_abs_int_rpow (b := 4/3) (by norm_num)).add h

private theorem kernel_bound {k : ℝ} (x : ℤ) (hk : 1 ≤ k) (h : (x:ℝ)^2 ≤ k^2) :
    k ^ (-(4/3:ℝ)) ≤ kernel x := by
  unfold kernel
  by_cases hx : x = 0
  · rw [if_pos hx]
    exact (rpow_le_one_of_one_le_of_nonpos hk (by norm_num)).trans
      (le_add_of_nonneg_left (by positivity))
  rw [if_neg hx,add_zero]
  refine rpow_le_rpow_of_nonpos (abs_pos.mpr (Int.cast_ne_zero.mpr hx)) ?_ (by norm_num)
  exact (sq_le_sq₀ (abs_nonneg _) (zero_le_one.trans hk)).mp (by rwa [sq_abs])

/-- A product of three one-dimensional p-series majorizes the radial sum. -/
theorem fourth_sum : Summable (fun m : Label => 1 / freq m ^ 4) := by
  have two := kernel_sum.mul_of_nonneg kernel_sum kernel_nonneg kernel_nonneg
  have tree := kernel_sum.mul_of_nonneg two kernel_nonneg
    (fun m => mul_nonneg (kernel_nonneg m.1) (kernel_nonneg m.2))
  have sup := tree.comp_injective (Subtype.val_injective (p := fun x : Triple => x ≠ 0))
  have all := sup.mul_of_nonneg (hasSum_fintype (fun _ : Fin 2 => (1:ℝ))).summable
    (fun m => mul_nonneg (kernel_nonneg _) (mul_nonneg (kernel_nonneg _) (kernel_nonneg _)))
    (fun _ => zero_le_one)
  refine Summable.of_nonneg_of_le (fun m => by positivity) ?_ all
  intro m
  let x := m.1.val
  change 1 / freq m ^ 4 ≤ kernel x.1 * (kernel x.2.1 * kernel x.2.2) * 1
  have h := freq_ge m
  have hp := freq_pos m
  have eq : freq m ^ 2 = (x.1:ℝ)^2 + (x.2.1:ℝ)^2 + (x.2.2:ℝ)^2 := freq_sq m
  have a := kernel_bound x.1 h (by nlinarith [sq_nonneg (x.2.1:ℝ),sq_nonneg (x.2.2:ℝ)])
  have b := kernel_bound x.2.1 h (by nlinarith [sq_nonneg (x.1:ℝ),sq_nonneg (x.2.2:ℝ)])
  have c := kernel_bound x.2.2 h (by nlinarith [sq_nonneg (x.1:ℝ),sq_nonneg (x.2.1:ℝ)])
  rw [mul_one]
  calc
    _ = (freq m ^ (-(4/3:ℝ)))^3 := by
      rw [← rpow_mul_natCast hp.le,show -(4/3:ℝ)*(↑(3:ℕ):ℝ) = -(↑(4:ℕ):ℝ) by norm_num,
        rpow_neg hp.le,rpow_natCast,one_div]
    _ ≤ _ := by
      rw [pow_succ',pow_two]
      exact mul_le_mul a (mul_le_mul b c (by positivity) (kernel_nonneg _))
        (by positivity) (kernel_nonneg _)

#print axioms axis_injective
#print axioms axis_freq
#print axioms length_ge
#print axioms fourth_sum

end ADM.Quantum.HJ.Flow.DeSitter
