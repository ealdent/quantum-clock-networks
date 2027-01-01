import ModularTime.AreaMarkBlur

/-! Two descriptions of the same taper. The positive matrix is
obtained from coherent window projections. Its entries also follow
by averaging the transmitted phases with the Fejér law. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Marks
open Matrix Real Finset MeasureTheory Read
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1400000

variable {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}

def mask (n b : ℕ) (i : Fin m) : ℂ :=
  if i.val ≤ b ∧ b < i.val+n then 1 else 0

def part (n b : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) :=
  let P := diagonal (mask (m:=m) n b)
  Pᴴ*A*P

def taper (n : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) :=
  (n:ℝ)⁻¹ • (∑ b ∈ range (m+n), part n b A)

theorem taper_positive (ha : A.PosSemidef) (n : ℕ) : (taper n A).PosSemidef := by
  have hs : 0 ≤ ∑ b ∈ range (m+n), part n b A :=
    sum_nonneg (fun b _ => (ha.conjTranspose_mul_mul_same _).nonneg)
  exact hs.posSemidef.smul (by positivity : 0 ≤ (n:ℝ)⁻¹)

theorem part_apply (A : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m)
    (h : i.val ≤ j.val) (b n : ℕ) :
    part n b A i j = if j.val ≤ b ∧ b < i.val+n then A i j else 0 := by
  have hp : (diagonal (mask (m:=m) n b))ᴴ = diagonal (mask n b) := by
    ext a c
    by_cases hc : a = c
    · subst c
      simp [conjTranspose_apply,mask]
    simp [conjTranspose_apply,diagonal_apply_ne _ hc,diagonal_apply_ne _ (Ne.symm hc)]
  unfold part
  rw [hp,mul_diagonal,diagonal_mul,mask,mask]
  split_ifs <;> first | omega | ring

theorem taper_apply (A : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m)
    (h : i.val ≤ j.val) (n : ℕ) :
    taper n A i j = (n:ℝ)⁻¹ • (↑(n-(j.val-i.val) : ℕ)*A i j) := by
  rw [taper,Matrix.smul_apply,Matrix.sum_apply]
  simp_rw [part_apply A i j h]
  rw [← sum_filter]
  have he : {b ∈ range (m+n) | j.val ≤ b ∧ b < i.val+n} = Ico j.val (i.val+n) := by
    ext b
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [he,sum_const,Nat.card_Ico,show i.val+n-j.val = n-(j.val-i.val) by omega,
    nsmul_eq_mul]

theorem taper_diag (A : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) (n : ℕ) [NeZero n] :
    taper n A i i = A i i := by
  rw [taper_apply A i i le_rfl,Nat.sub_self,Nat.sub_zero,Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_natCast,inv_mul_cancel_left₀ (by exact_mod_cast NeZero.ne n)]

theorem taper_phase (A : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m)
    (h : i.val ≤ j.val) (n : ℕ) :
    taper n A i j = (n:ℝ)⁻¹ • (∫ t, harmonic (↑(j.val-i.val : ℕ)) t *
      (fejer n t : ℂ) * A i j ∂circle) := by
  rw [taper_apply A i j h,integral_mul_const,fejer_coefficient]

end ModularTime.Gowdy.HistoryReader.Marks
