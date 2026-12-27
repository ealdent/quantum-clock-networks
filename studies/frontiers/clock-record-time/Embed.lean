import Frontiers.clock_record_time.extensions.Turn

/-! One embedding of a material bit and the code coordinates works
simultaneously for the whole calibrated sector. -/
namespace BinaryRecord
open Matrix
open scoped InnerProductSpace Kronecker
noncomputable section
variable {M L : Type*} [Fintype M] {P : Submodule ℂ (Space M)}

def columns (P : Submodule ℂ (Space M)) : P →ₗ[ℂ] Pair M where
  toFun v := unpack v.val * R
  map_add' x y := by
    change unpack (x.val + y.val) * R = _
    rw [show unpack (x.val + y.val) = unpack x.val + unpack y.val from rfl, Matrix.add_mul]
  map_smul' c x := by
    change unpack (c • x.val) * R = _
    rw [show unpack (c • x.val) = c • unpack x.val from rfl, Matrix.smul_mul]
    rfl

theorem coordinates (hp : Calibrated P) (x : P) (hx : ‖x‖ = 1) :
    (columns P x)ᴴ * columns P x = 1 ∧ pack (columns P x * C) = x.val := by
  obtain ⟨a,b⟩ := factor (hp x.val x.property hx)
  exact ⟨a, (congrArg pack b).trans (pack_unpack _)⟩

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem columns_norm (T : X →ₗ[ℂ] Pair M) (hp : ∀ x, ‖x‖ = 1 → (T x)ᴴ * T x = 1) (x : X) :
    (T x)ᴴ * T x = ⟪x,x⟫_ℂ • (1 : Bit) := by
  by_cases hx : x = 0
  · simp [hx]
  have pos := norm_pos_iff.mpr hx
  let c : ℂ := ‖x‖
  have nz : c ≠ 0 := by dsimp [c]; exact_mod_cast pos.ne'
  have unit : ‖c⁻¹ • x‖ = 1 := by
    rw [norm_smul]
    simp [c, Complex.norm_real, pos.ne']
  have iso := hp _ unit
  have e : T x = c • T (c⁻¹ • x) := by rw [← map_smul, smul_inv_smul₀ nz]
  rw [e, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, iso, smul_smul,
    inner_self_eq_norm_sq_to_K]
  change (star c * c) • (1 : Bit) = c^2 • (1 : Bit)
  simp [c, sq]

theorem different (T : X →ₗ[ℂ] Pair M) (hp : ∀ x, ‖x‖ = 1 → (T x)ᴴ * T x = 1) (x y : X) (h : ⟪x,y⟫_ℂ = 0)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (T x)ᴴ * T y = 0 := by
  have xy : ⟪y,x⟫_ℂ = 0 := by rw [← inner_conj_symm, h, map_zero]
  apply MemoryRecord.cross
  constructor
  · exact (hp x hx).trans (hp y hy).symm
  · rw [← map_add, columns_norm T hp, columns_norm T hp, columns_norm T hp,
      inner_add_left, inner_add_right, inner_add_right, h, xy, zero_add, add_zero, add_smul]
  · rw [← map_smul, ← map_add, columns_norm T hp, columns_norm T hp, columns_norm T hp,
      inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_left, inner_smul_left, h, xy, mul_zero, mul_zero, zero_add, add_zero]
    rw [← mul_assoc, Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_mul, add_smul]

variable [Fintype L]

def embedding (T : X →ₗ[ℂ] Pair M) (b : OrthonormalBasis L ℂ X) : Matrix M (L × B) ℂ :=
  Matrix.of fun m li => T (b li.1) m li.2

variable [DecidableEq L]

theorem isometry (T : X →ₗ[ℂ] Pair M) (hp : ∀ x, ‖x‖ = 1 → (T x)ᴴ * T x = 1) (b : OrthonormalBasis L ℂ X) :
    (embedding T b)ᴴ * embedding T b = 1 := by
  ext ⟨i,r⟩ ⟨j,s⟩
  change ((T (b i))ᴴ * T (b j)) r s = _
  by_cases e : i = j
  · subst j
    rw [hp _ (b.orthonormal.1 i)]
    simp [Matrix.one_apply]
  · rw [different T hp _ _ (b.orthonormal.inner_eq_zero e)
      (b.orthonormal.1 i) (b.orthonormal.1 j)]
    simp [e]

def act (L : Type*) [DecidableEq L] (K : Bit) : Matrix (L × B) (L × B) ℂ :=
  (1 : Matrix L L ℂ) ⊗ₖ K

def put (i : L) : Matrix (L × B) B ℂ :=
  Matrix.of fun jr t => if jr.1 = i ∧ jr.2 = t then 1 else 0

omit [Fintype M] in
theorem inserted (T : X →ₗ[ℂ] Pair M) (b : OrthonormalBasis L ℂ X) (i : L) :
    embedding T b * put i = T (b i) := by
  ext m t
  simp [mul_apply, Fintype.sum_prod_type, put, embedding, ite_and]

theorem act_put (K : Bit) (i : L) : act L K * put i = put i * K := by
  ext ⟨j,r⟩ s
  by_cases e : j = i <;>
    simp [act, put, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, e, ite_and]

theorem replicated {K J : Bit} (h : Channel K J) :
    (act L K)ᴴ * act L K + (act L J)ᴴ * act L J = 1 := by
  unfold act
  rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← kronecker_add,
    show Kᴴ*K + Jᴴ*J = 1 from h, Matrix.one_mul, one_kronecker_one]

/-- Compress a bit operation into the code span. -/
def lift (D : Matrix M (L × B) ℂ) (K : Bit) : Matrix M M ℂ := D * act L K * Dᴴ

theorem action (T : X →ₗ[ℂ] Pair M) (hp : ∀ x, ‖x‖ = 1 → (T x)ᴴ * T x = 1)
    (b : OrthonormalBasis L ℂ X) (K : Bit) (x : X) :
    lift (embedding T b) K * T x = T x * K := by
  have each (i : L) : lift (embedding T b) K * T (b i) = T (b i) * K := by
    rw [← inserted T b i, lift, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (embedding T b),
        isometry T hp b, Matrix.mul_one, Matrix.mul_assoc, act_put, Matrix.mul_assoc]
  rw [← b.sum_repr x, map_sum, Matrix.mul_sum, Matrix.sum_mul]
  simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, each]

theorem support (T : X →ₗ[ℂ] Pair M) (hp : ∀ x, ‖x‖ = 1 → (T x)ᴴ * T x = 1)
    (b : OrthonormalBasis L ℂ X) (x : X) :
    embedding T b * (embedding T b)ᴴ * T x = T x := by
  simpa only [lift, act, one_kronecker_one, Matrix.mul_one] using action T hp b 1 x

variable [DecidableEq M]

theorem extend {D : Matrix M (L × B) ℂ} (hd : Dᴴ * D = 1) {K J : Bit} (h : Channel K J) :
    let S := lift D K + (1 - D * Dᴴ)
    let T := lift D J
    Sᴴ * S + Tᴴ * T = 1 := by
  let W := 1 - D * Dᴴ
  have adj : Wᴴ = W := by simp [W]
  have kill : Dᴴ * W = 0 := by rw [show W = 1 - D*Dᴴ from rfl, Matrix.mul_sub,
    Matrix.mul_one, ← Matrix.mul_assoc, hd, Matrix.one_mul, sub_self]
  have kill' : W * D = 0 := by
    have e := congrArg Matrix.conjTranspose kill
    simpa [adj] using e
  have sq : W * W = W := by
    calc
      W * W = W * (1 - D*Dᴴ) := rfl
      _ = W := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, kill', Matrix.zero_mul, sub_zero]
  have off : W * lift D K = 0 := by
    rw [lift, ← Matrix.mul_assoc, ← Matrix.mul_assoc, kill', Matrix.zero_mul, Matrix.zero_mul]
  have off' : (lift D K)ᴴ * W = 0 := by
    have e := congrArg Matrix.conjTranspose off
    rw [conjTranspose_mul, adj, conjTranspose_zero] at e
    exact e
  have on (A : Bit) : (lift D A)ᴴ * lift D A = D * ((act L A)ᴴ * act L A) * Dᴴ := by
    simp only [lift, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Dᴴ, hd, Matrix.one_mul]
  change (lift D K + W)ᴴ * (lift D K + W) + _ = 1
  rw [conjTranspose_add, adj, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, off, off',
    sq, zero_add, add_zero, on K, on J, add_right_comm, ← Matrix.add_mul, ← Matrix.mul_add,
    replicated h, Matrix.mul_one, add_sub_cancel]

end
end BinaryRecord
