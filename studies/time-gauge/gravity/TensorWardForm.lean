import TensorWardMixed

/-!
# Symmetric rank-two tensor tests have no invariant bilinear kernel

A label indexed by i,j is paired with a covariant tensor test, with
the indicated external density weight w. Only Lie derivatives enter.
We assume neither exchange symmetry of the two arguments nor positivity.
-/
noncomputable section
namespace ADM.Quantum.TensorWard
open TorusSpace DensityCov
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 900000

abbrev Kernel := Fin 3 → Fin 3 → Fin 3 → Fin 3 → Form
abbrev Family := Fin 3 → Fin 3 → R →ₗ[ℝ] ℝ

/-- Lie derivative on a single component, paired against a fixed second argument. -/
def side (w : ℝ) (F : Family) (X : Fin 3 → R) (i j : Fin 3) (f : R) : ℝ :=
  F i j (chart.dir X f + w • (chart.div X * f)) +
    ∑ k, (F k j (f * chart.d k (X i)) + F i k (f * chart.d k (X j)))

def Ward (w : ℝ) (B : Kernel) : Prop :=
  ∀ X i j f m n g, side w (fun r s => (B r s m n).flip g) X i j f +
    side w (fun r s => B i j r s f) X m n g = 0

def along (k : Fin 3) (a : R) (j : Fin 3) : R := if j = k then a else 0

def degree (w : ℝ) (i j k : Fin 3) : ℝ :=
  w + (if i = k then 1 else 0) + (if j = k then 1 else 0)

theorem along_dir (k : Fin 3) (a f : R) :
    chart.dir (along k a) f = a * chart.d k f := by
  simp [Electric.Chart.dir,along,ite_mul]

theorem along_div (k : Fin 3) (a : R) :
    chart.div (along k a) = chart.d k a := by
  simp [Electric.Chart.div,along,apply_ite]

/-- Two matching test indices add two units of weight to the external w. -/
theorem side_axis (w : ℝ) (F : Family) {k : Fin 3} {a : R} (ha : Axial k a)
    (i j : Fin 3) (f : R) :
    side w F (along k a) i j f = F i j (ρ (degree w i j k) k a f) := by
  rw [side,along_div,along_dir,Finset.sum_eq_single k]
  · by_cases hi : i = k <;> by_cases hj : j = k
    all_goals
      simp [along,ρ,degree,hi,hj,add_smul,map_add,mul_comm f]
      <;> abel
  · intro l _ hl
    have e (m : Fin 3) : chart.d l (along k a m) = 0 := by
      by_cases hm : m = k <;> simp [along,hm,ha l hl]
    rw [e,e,mul_zero,map_zero,map_zero,add_zero]
  · simp

variable {w : ℝ} {B : Kernel}

namespace Ward

theorem mixed (H : Ward w B) (k i j m n : Fin 3) :
    Mixed k (degree w i j k) (degree w m n k) (B i j m n) := by
  intro a ha f g
  have e := H (along k a) i j f m n g
  rwa [side_axis w _ ha,side_axis w _ ha] at e

/-- A diagonal index can pair with no component. If the external
weight is nonnegative, test along the diagonal axis. Otherwise use
a different axis missing at least one index of the second argument. -/
theorem diagonal (H : Ward w B) (i m n : Fin 3) (f g : R) : B i i m n f g = 0 := by
  by_cases hw : 0 ≤ w
  · have h : 2 ≤ degree w i i i := by simp [degree]; linarith
    have h' : 0 ≤ degree w m n i := by unfold degree; split_ifs <;> linarith
    exact (H.mixed i i i m n).zero (by linarith) (by linarith) (by linarith) (by linarith) f g
  · have hx : ∃ k : Fin 3, k ≠ i ∧ k ≠ m := by fin_cases i <;> fin_cases m <;> decide
    obtain ⟨k,hi,hm⟩ := hx
    have h : degree w i i k < 0 := by simp [degree,hi.symm]; linarith
    have h' : degree w m n k < 1 := by
      simp only [degree,if_neg hm.symm,add_zero]
      split <;> linarith
    exact (H.mixed k i i m n).zero (by linarith) (by linarith) (by linarith) (by linarith) f g

/-- An off-axis shear of a diagonal label recovers the mixed coefficient. -/
theorem shear (H : Ward w B) (hs : ∀ i j m n f g, B i j m n f g = B j i m n f g)
    {j : Fin 3} {a : R} (ha : Axial j a) (i m n : Fin 3) (f g : R) :
    B i j m n (f * chart.d j a) g = 0 := by
  have e := H (along i a) i i f m n g
  simp only [side,LinearMap.flip_apply,H.diagonal,zero_add,Finset.sum_const_zero,add_zero] at e
  rw [Finset.sum_eq_single j] at e
  · rw [along,if_pos rfl,hs j i] at e
    linarith
  · intro k _ hk
    rw [along,if_pos rfl,ha k hk,mul_zero,map_zero,map_zero,LinearMap.zero_apply,zero_add]
  · simp

theorem zero (H : Ward w B) (hs : ∀ i j m n f g, B i j m n f g = B j i m n f g)
    (i j m n : Fin 3) (f g : R) : B i j m n f g = 0 := by
  have hc := H.shear hs (axial_sn j) i m n (f * cs j) g
  have hsn := H.shear hs (axial_cs j) i m n (f * sn j) g
  rw [d_sn,if_pos rfl] at hc
  rw [d_cs,if_pos rfl] at hsn
  have h : f * cs j * cs j - f * sn j * -sn j = f := by
    apply eval_ext
    intro x
    have e := congrArg (eval x) (circle j)
    rw [map_add,map_pow,map_pow,map_one] at e
    simp only [map_sub,map_mul,map_neg]
    linear_combination eval x f * e
  have e := congrArg (fun a => B i j m n a g) h
  simpa only [map_sub,LinearMap.sub_apply,hc,hsn,sub_zero] using e.symm

#print axioms mixed
#print axioms diagonal
#print axioms shear
#print axioms zero
end Ward
end ADM.Quantum.TensorWard
