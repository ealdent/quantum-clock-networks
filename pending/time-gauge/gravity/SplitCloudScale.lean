import SplitSystem

/-! # Normalized lattice fields and homogeneous Wick rescaling -/
noncomputable section
namespace ADM.Split.Cloud
open SplitLimit SplitWick Filter Topology
open Wave.Cube (side siteScale Frequency)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

abbrev t (j : ℕ) : ℝ := siteScale (side j)
abbrev Word (j : ℕ) (κ : Type) := List (Addr (W.index j) κ)

theorem one_le_t (j : ℕ) : 1 ≤ t j := by
  rw [t,siteScale,Real.one_le_sqrt]
  have h : (21 : ℝ) ≤ side j := by exact_mod_cast (show 21 ≤ side j by unfold side; omega)
  linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 21) h 3]

theorem t_pos (j : ℕ) : 0 < t j := lt_of_lt_of_le zero_lt_one (one_le_t j)

theorem t_top : Tendsto t atTop atTop :=
  tendsto_atTop_mono (fun j => by
    have h : (2:ℝ) ≤ side j := by exact_mod_cast (show 2 ≤ side j by unfold side; omega)
    have k : (j:ℝ) ≤ side j := by exact_mod_cast (show j ≤ side j by unfold side; omega)
    apply k.trans
    apply Real.le_sqrt_of_sq_le
    rw [pow_succ,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)) tendsto_natCast_atTop_atTop

theorem inv_t_zero : Tendsto (fun j => (t j)⁻¹) atTop (𝓝 0) := t_top.inv_tendsto_atTop

variable {ι A : Type} [Ring A] [Algebra ℂ A]

/-- Products of Wick words keep their input order. -/
def ordered (F : Family ι A) (ls : List (List ι)) : A := (ls.map F.W).prod

@[simp] theorem ordered_nil (F : Family ι A) : ordered F [] = 1 := rfl

@[simp] theorem ordered_cons (F : Family ι A) (l : List ι) (ls : List (List ι)) :
    ordered F (l::ls) = F.W l * ordered F ls := rfl

theorem ordered_append (F : Family ι A) (ls ms : List (List ι)) :
    ordered F (ls ++ ms) = ordered F ls * ordered F ms := by
  simp [ordered,List.prod_append]

private theorem rescale (F G : Family ι A) (r : ℂ)
    (hφ : ∀ a, G.φ a = r • F.φ a) (hc : ∀ a b, G.C a b = r^2 * F.C a b)
    (n : ℕ) (l : List ι) (hl : l.length ≤ n) : G.W l = r^l.length • F.W l := by
  induction n generalizing l with
  | zero => simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)]
  | succ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      have h := Nat.le_of_succ_le_succ hl
      rw [Family.W_cons,Family.W_cons,hφ,ih l h,smul_mul_assoc,mul_smul_comm,smul_smul,
        List.length_cons,smul_sub,←pow_succ']
      congr 1
      rw [contract,contract,←slots_smul]
      apply slots_congr
      intro b m hm
      rw [hc,ih m ((cut_info hm).2.1.le.trans h),smul_smul,smul_smul]
      obtain ⟨p,s,rfl,rfl⟩ := cut_iff.mp hm
      rw [show (p ++ b :: s).length + 1 = 2 + (p ++ s).length by simp; omega,pow_add]
      congr 1
      ring

variable {κ : Type} [DecidableEq κ]

private theorem scale_C (j : ℕ) (a b : Addr (W.index j) κ) :
    Grid.C 1 a b = (t j : ℂ)⁻¹ ^ 2 * (W.system (W.index j) κ).C a b := by
  have h : (t j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (t_pos j).ne'
  change Grid.C 1 a b = _ * Grid.C (t j) a b
  rcases a with ⟨x,i,_|_⟩ <;> rcases b with ⟨y,k,_|_⟩ <;>
    by_cases e : x = y ∧ i = k <;> simp [Grid.C,e] <;> field_simp

/-- Both quadratures are divided by the site amplitude, giving covariance C 1. -/
def S (j : ℕ) (κ : Type) [DecidableEq κ] :
    Family (Addr (W.index j) κ) (Grid.Op Frequency κ) where
  φ a := (t j : ℂ)⁻¹ • (W.system (W.index j) κ).φ a
  C := Grid.C 1
  ccr a b := by
    rw [scale_C,scale_C,←mul_sub,mul_smul,←Family.ccr,sq,mul_smul,smul_sub,smul_sub]
    simp only [smul_mul_assoc,mul_smul_comm]

@[simp] theorem S_C (j : ℕ) (a b : Addr (W.index j) κ) :
    (S j κ).C a b = Grid.C 1 a b := rfl

theorem S_φ (j : ℕ) (a : Addr (W.index j) κ) :
    (S j κ).φ a = (t j : ℂ)⁻¹ • (W.system (W.index j) κ).φ a := rfl

theorem S_W (j : ℕ) (l : Word j κ) :
    (S j κ).W l = ((t j : ℂ)⁻¹ ^ l.length) • (W.system (W.index j) κ).W l :=
  rescale _ _ _ (S_φ j) (scale_C j) l.length l le_rfl

#print axioms one_le_t
#print axioms t_pos
#print axioms t_top
#print axioms inv_t_zero
#print axioms ordered_nil
#print axioms ordered_cons
#print axioms ordered_append
#print axioms S
#print axioms S_C
#print axioms S_φ
#print axioms S_W

end ADM.Split.Cloud
