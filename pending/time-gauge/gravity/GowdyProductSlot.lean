import GowdyProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # One free entry in a tensor word

Holding all other entries fixed gives a bounded linear map from the
one-site space. Its adjoint lets us test arbitrary bounded operators
on the completed product by one-site matrix coefficients. -/
noncomputable section
namespace ADM.Gowdy.Product
open scoped InnerProductSpace
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 190000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {h : Vacuum H}

def fill (f : Word h) (i : ℕ) (x : H) : Word h :=
  ⟨fun n => if n = i then x else f.val n, by
    refine ⟨max (i+1) (level f),fun n hn => ?_⟩
    have hi : i < n := (le_max_left _ _).trans hn
    simp only [if_neg hi.ne',after_level f n ((le_max_right _ _).trans hn)]⟩

omit [InnerProductSpace ℂ H] in
theorem fill_self (f : Word h) (i : ℕ) : fill f i (f.val i) = f := by
  apply Subtype.ext
  funext n
  by_cases hn : n = i <;> simp [fill,hn]

theorem inner_fill (f g : Word h) (i : ℕ) (x y : H) :
    ⟪ket (fill f i x),ket (fill g i y)⟫_ℂ =
    ⟪ket (fill f i h.val),ket (fill g i h.val)⟫_ℂ * ⟪x,y⟫_ℂ := by
  let N := max (i+1) (max (level f) (level g))
  have hi : i ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_succ_le (le_max_left _ _))
  have hf (v : H) (n : ℕ) (hn : N ≤ n) : (fill f i v).val n = h.val := by
    have hne := ((Finset.mem_range.mp hi).trans_le hn).ne'
    simp only [fill,if_neg hne,after_level f n
      ((le_max_left _ (level g)).trans ((le_max_right _ _).trans hn))]
  have hg (v : H) (n : ℕ) (hn : N ≤ n) : (fill g i v).val n = h.val := by
    have hne := ((Finset.mem_range.mp hi).trans_le hn).ne'
    simp only [fill,if_neg hne,after_level g n
      ((le_max_right (level f) _).trans ((le_max_right _ _).trans hn))]
  have hp (a b : H) :
      ⟪ket (fill f i a),ket (fill g i b)⟫_ℂ =
      (∏ n ∈ (Finset.range N).erase i, ⟪f.val n,g.val n⟫_ℂ) * ⟪a,b⟫_ℂ := by
    rw [inner_ket _ _ (hf a) (hg b),← Finset.prod_erase_mul _ _ hi]
    congr 1
    · refine Finset.prod_congr rfl fun n hn => ?_
      simp only [fill,if_neg (Finset.mem_erase.mp hn).1]
    · simp [fill]
  rw [hp,hp,vacuum_inner,mul_one]

theorem inner_fill_right (f g : Word h) (i : ℕ) (y : H) :
    ⟪ket f,ket (fill g i y)⟫_ℂ =
    ⟪ket (fill f i h.val),ket (fill g i h.val)⟫_ℂ * ⟪f.val i,y⟫_ℂ := by
  simpa only [fill_self] using inner_fill f g i (f.val i) y

theorem norm_fill (f : Word h) (i : ℕ) (x : H) :
    ‖ket (fill f i x)‖ = ‖ket (fill f i h.val)‖ * ‖x‖ := by
  have he := inner_fill f f i x x
  simp only [inner_self_eq_norm_sq_to_K] at he
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  exact_mod_cast he

def slotLinear (f : Word h) (i : ℕ) : H →ₗ[ℂ] Space h where
  toFun x := ket (fill f i x)
  map_add' x y := by
    refine ext_ket fun g => ?_
    rw [inner_add_right,inner_fill_right g f,inner_fill_right g f,inner_fill_right g f,inner_add_right,mul_add]
  map_smul' c x := by
    refine ext_ket fun g => ?_
    change ⟪ket g,ket (fill f i (c • x))⟫_ℂ = ⟪ket g,c • ket (fill f i x)⟫_ℂ
    rw [inner_smul_right,inner_fill_right g f,inner_fill_right g f,inner_smul_right,mul_left_comm]

def slot (f : Word h) (i : ℕ) : H →L[ℂ] Space h :=
  (slotLinear f i).mkContinuous ‖ket (fill f i h.val)‖ (fun x => (norm_fill f i x).le)

theorem slot_apply (f : Word h) (i : ℕ) (x : H) : slot f i x = ket (fill f i x) := rfl

theorem slot_self (f : Word h) (i : ℕ) : slot f i (f.val i) = ket f := by
  rw [slot_apply,fill_self]

theorem site_slot (f : Word h) (i : ℕ) (W : Op H) (x : H) :
    site h i W (slot f i x) = slot f i (W x) := by
  rw [slot_apply,site_ket,slot_apply]
  apply congrArg ket
  apply Subtype.ext
  funext n
  by_cases hn : n = i <;> simp [fill,change_apply,hn]

variable [CompleteSpace H]

def block (f g : Word h) (i : ℕ) (A : Space h →L[ℂ] Space h) : H →L[ℂ] H :=
  (ContinuousLinearMap.adjoint (slot f i)).comp (A.comp (slot g i))

theorem inner_block (f g : Word h) (i : ℕ) (A : Space h →L[ℂ] Space h) (x y : H) :
    ⟪x,block f g i A y⟫_ℂ = ⟪slot f i x,A (slot g i y)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (slot f i) x _

theorem block_commutes (f g : Word h) (i : ℕ) (A : Space h →L[ℂ] Space h) (W : Op H)
    (ha : ∀ x, A (site h i W x) = site h i W (A x)) (y : H) :
    block f g i A (W y) = W (block f g i A y) := by
  refine ext_inner_left ℂ fun z => ?_
  obtain ⟨x,rfl⟩ := W.surjective z
  rw [W.inner_map_map,inner_block,inner_block,← site_slot,← site_slot,ha,
    LinearIsometryEquiv.inner_map_map]

#print axioms inner_fill
#print axioms slot
#print axioms block_commutes
end ADM.Gowdy.Product
