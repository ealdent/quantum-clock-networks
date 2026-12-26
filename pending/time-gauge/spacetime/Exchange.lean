import Four
import Mathlib.Data.Matrix.Block

/- Two parts with two levels each that exchange one excitation. -/
namespace Exchange
open Matrix Light Model Four
open scoped ComplexOrder

/-! ## Identities for two-by-two matrices -/

section numbers
variable (t x y z t' x' y' z' a b c p q r a' b' c' p' q' r' : ℝ)

/-- The Hermitian matrix with coordinates t, x, y, z. -/
noncomputable def her : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨t + z, 0⟩, ⟨x, -y⟩; ⟨x, y⟩, ⟨t - z, 0⟩]
/-- The same with the positions reversed. -/
noncomputable def ver : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨t - z, 0⟩, ⟨-x, y⟩; ⟨-x, -y⟩, ⟨t + z, 0⟩]
/-- The change of basis with stretches a, b, c and rotations p, q, r. -/
noncomputable def gam : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨c / 2, -r / 2⟩, ⟨(a - q) / 2, (-p - b) / 2⟩; ⟨(a + q) / 2, (b - p) / 2⟩, ⟨-c / 2, r / 2⟩]

theorem gam_star : (gam a b c p q r)ᴴ =
    !![⟨c / 2, r / 2⟩, ⟨(a + q) / 2, (p - b) / 2⟩; ⟨(a - q) / 2, (p + b) / 2⟩, ⟨-c / 2, -r / 2⟩] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [gam] <;> ring

/-- Two matrices are equal if their eight numbers are. -/
theorem eight {A B : Matrix (Fin 2) (Fin 2) ℂ} (h1 : (A 0 0).re = (B 0 0).re) (h2 : (A 0 0).im = (B 0 0).im)
    (h3 : (A 0 1).re = (B 0 1).re) (h4 : (A 0 1).im = (B 0 1).im) (h5 : (A 1 0).re = (B 1 0).re)
    (h6 : (A 1 0).im = (B 1 0).im) (h7 : (A 1 1).re = (B 1 1).re) (h8 : (A 1 1).im = (B 1 1).im) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact Complex.ext h1 h2
  · exact Complex.ext h3 h4
  · exact Complex.ext h5 h6
  · exact Complex.ext h7 h8

theorem gam_her : gam a b c p q r * her t x y z + her t x y z * (gam a b c p q r)ᴴ =
    her (a * x + b * y + c * z) (a * t - r * y + q * z) (b * t + r * x - p * z) (c * t - q * x + p * y) := by
  rw [gam_star, gam, her, her, mul_fin_two, mul_fin_two]
  apply eight <;> simp only [add_apply, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring

theorem gam_ver : (gam a b c p q r)ᴴ * ver t x y z + ver t x y z * gam a b c p q r =
    -ver (a * x + b * y + c * z) (a * t - r * y + q * z) (b * t + r * x - p * z) (c * t - q * x + p * y) := by
  rw [gam_star, gam, ver, ver, mul_fin_two, mul_fin_two]
  apply eight <;> simp only [add_apply, neg_apply, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.mul_im] <;> ring

theorem gam_gam : gam a b c p q r * gam a' b' c' p' q' r' - gam a' b' c' p' q' r' * gam a b c p q r =
    gam (c' * q - b' * r + b * r' - c * q') (a' * r - c' * p + c * p' - a * r') (b' * p - a' * q + a * q' - b * p')
      (b' * c - c' * b + q * r' - r * q') (c' * a - a' * c + r * p' - p * r') (a' * b - b' * a + p * q' - q * p') := by
  rw [gam, gam, gam, mul_fin_two, mul_fin_two]
  apply eight <;> simp only [sub_apply, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im] <;> ring

theorem her_ver : her t x y z * ver t' x' y' z' - her t' x' y' z' * ver t x y z =
    (4 : ℝ) • gam (t' * x - t * x') (t' * y - t * y') (t' * z - t * z') (y * z' - z * y') (z * x' - x * z')
      (x * y' - y * x') := by
  rw [gam, her, her, ver, ver, mul_fin_two, mul_fin_two]
  apply eight <;> simp only [sub_apply, smul_apply, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

theorem gam_add : gam (a + a') (b + b') (c + c') (p + p') (q + q') (r + r') =
    gam a b c p q r + gam a' b' c' p' q' r' := by
  rw [gam, gam, gam]
  apply eight <;> simp only [add_apply, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, Complex.add_re, Complex.add_im] <;> ring

theorem gam_smul : gam (t * a) (t * b) (t * c) (t * p) (t * q) (t * r) = t • gam a b c p q r := by
  rw [gam, gam]
  apply eight <;> simp only [smul_apply, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

end numbers

/-! ## Motions of spacetime as changes of basis -/

/-- The six numbers of a motion that keeps the interval: three boosts and
    three rotations. -/
def Six (A : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (a b c p q r : ℝ) : Prop :=
  ∀ v, A v = ![a * v 1 + b * v 2 + c * v 3, a * v 0 - r * v 2 + q * v 3, b * v 0 + r * v 1 - p * v 3,
    c * v 0 - q * v 1 + p * v 2]

theorem six (h : Skew 3) : Six h.1 (h.1 (Pi.single 0 1) 1) (h.1 (Pi.single 0 1) 2) (h.1 (Pi.single 0 1) 3)
    (h.1 (Pi.single 2 1) 3) (h.1 (Pi.single 3 1) 1) (h.1 (Pi.single 1 1) 2) := by
  intro x
  have e : ∀ i j, Light.sign 3 i * h.1 (Pi.single j 1) i + Light.sign 3 j * h.1 (Pi.single i 1) j = 0 := fun i j => by
    have := h.2 (Pi.single i 1) (Pi.single j 1)
    rwa [form_single, form_single] at this
  have s0 : Light.sign 3 0 = 1 := rfl
  have s1 : Light.sign 3 1 = -1 := rfl
  have s2 : Light.sign 3 2 = -1 := rfl
  have s3 : Light.sign 3 3 = -1 := rfl
  have x4 : x = x 0 • (Pi.single 0 1 : Fin 4 → ℝ) + x 1 • (Pi.single 1 1 : Fin 4 → ℝ) +
      x 2 • (Pi.single 2 1 : Fin 4 → ℝ) + x 3 • (Pi.single 3 1 : Fin 4 → ℝ) := by
    funext i; fin_cases i <;> simp
  have e00 := e 0 0; have e11 := e 1 1; have e22 := e 2 2; have e33 := e 3 3
  have e01 := e 0 1; have e02 := e 0 2; have e03 := e 0 3
  have e12 := e 1 2; have e13 := e 1 3; have e23 := e 2 3
  simp only [s0, s1, s2, s3] at e00 e11 e22 e33 e01 e02 e03 e12 e13 e23
  have y : h.1 x = x 0 • h.1 (Pi.single 0 1) + x 1 • h.1 (Pi.single 1 1) + x 2 • h.1 (Pi.single 2 1) +
      x 3 • h.1 (Pi.single 3 1) := by
    conv_lhs => rw [x4]
    simp only [map_add, map_smul]
  rw [y]
  funext i
  fin_cases i
  · show x 0 * h.1 (Pi.single 0 1) 0 + x 1 * h.1 (Pi.single 1 1) 0 + x 2 * h.1 (Pi.single 2 1) 0 +
      x 3 * h.1 (Pi.single 3 1) 0 = _ * x 1 + _ * x 2 + _ * x 3
    linear_combination (1 / 2 * x 0) * e00 + x 1 * e01 + x 2 * e02 + x 3 * e03
  · show x 0 * h.1 (Pi.single 0 1) 1 + x 1 * h.1 (Pi.single 1 1) 1 + x 2 * h.1 (Pi.single 2 1) 1 +
      x 3 * h.1 (Pi.single 3 1) 1 = _ * x 0 - _ * x 2 + _ * x 3
    linear_combination (-(1 / 2) * x 1) * e11 - x 2 * e12
  · show x 0 * h.1 (Pi.single 0 1) 2 + x 1 * h.1 (Pi.single 1 1) 2 + x 2 * h.1 (Pi.single 2 1) 2 +
      x 3 * h.1 (Pi.single 3 1) 2 = _ * x 0 + _ * x 1 - _ * x 3
    linear_combination (-(1 / 2) * x 2) * e22 - x 3 * e23
  · show x 0 * h.1 (Pi.single 0 1) 3 + x 1 * h.1 (Pi.single 1 1) 3 + x 2 * h.1 (Pi.single 2 1) 3 +
      x 3 * h.1 (Pi.single 3 1) 3 = _ * x 0 - _ * x 1 + _ * x 2
    linear_combination (-(1 / 2) * x 3) * e33 - x 1 * e13

/-- The change of basis of a two-level system that belongs to a motion. -/
noncomputable def gen : Skew 3 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun h := gam (h.1 (Pi.single 0 1) 1) (h.1 (Pi.single 0 1) 2) (h.1 (Pi.single 0 1) 3) (h.1 (Pi.single 2 1) 3)
    (h.1 (Pi.single 3 1) 1) (h.1 (Pi.single 1 1) 2)
  map_add' _ _ := gam_add ..
  map_smul' _ _ := gam_smul ..

theorem gen_of {h : Skew 3} {a b c p q r : ℝ} (e : Six h.1 a b c p q r) : gen h = gam a b c p q r := by
  show gam _ _ _ _ _ _ = _
  rw [e, e, e, e]
  simp

/-- The positions reversed. -/
noncomputable def rev : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := ver (v 0) (v 1) (v 2) (v 3)
  map_add' v w := by
    rw [ver, ver, ver]
    apply eight <;> simp <;> ring
  map_smul' c v := by
    rw [ver, ver]
    apply eight <;> simp <;> ring

theorem pauli_her (v : Fin 4 → ℝ) : pauli v = her (v 0) (v 1) (v 2) (v 3) := by
  rw [her]
  apply eight <;> simp [pauli]

theorem gen_pauli (h : Skew 3) (v : Fin 4 → ℝ) : gen h * pauli v + pauli v * (gen h)ᴴ = pauli (h.1 v) := by
  rw [gen_of (six h), pauli_her, pauli_her, gam_her, six h v]
  rfl

theorem gen_rev (h : Skew 3) (v : Fin 4 → ℝ) : (gen h)ᴴ * rev v + rev v * gen h = -rev (h.1 v) := by
  rw [gen_of (six h)]
  show _ * ver _ _ _ _ + ver _ _ _ _ * _ = -ver _ _ _ _
  rw [gam_ver, six h v]
  rfl

theorem Six.comm {A B : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)} {a b c p q r a' b' c' p' q' r' : ℝ}
    (hA : Six A a b c p q r) (hB : Six B a' b' c' p' q' r') : Six (A ∘ₗ B - B ∘ₗ A)
      (c' * q - b' * r + b * r' - c * q') (a' * r - c' * p + c * p' - a * r') (b' * p - a' * q + a * q' - b * p')
      (b' * c - c' * b + q * r' - r * q') (c' * a - a' * c + r * p' - p * r') (a' * b - b' * a + p * q' - q * p') := by
  intro v
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, hB v, hA v, hA, hB]
  funext i
  fin_cases i <;> simp only [Pi.sub_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val] <;> ring

theorem gen_comm (h k : Skew 3) : gen (comm h k) = gen h * gen k - gen k * gen h := by
  rw [gen_of (six h), gen_of (six k), gam_gam]
  exact gen_of ((six h).comm (six k))

theorem gen_wedge (a c : Fin 4 → ℝ) : (4 : ℝ) • gen (wedge a c) = pauli a * rev c - pauli c * rev a := by
  rw [pauli_her, pauli_her]
  show _ = her _ _ _ _ * ver _ _ _ _ - her _ _ _ _ * ver _ _ _ _
  rw [her_ver]
  congr 1
  refine gen_of fun v => ?_
  have s0 : Light.sign 3 0 = 1 := rfl
  have s1 : Light.sign 3 1 = -1 := rfl
  have s2 : Light.sign 3 2 = -1 := rfl
  have s3 : Light.sign 3 3 = -1 := rfl
  rw [wedge_apply, form_apply, form_apply, Fin.sum_univ_four, Fin.sum_univ_four, s0, s1, s2, s3]
  funext i
  fin_cases i <;> simp <;> ring

/-! ## The exchange -/

/-- Two parts with two levels each share one excitation. A state has two
    numbers for the excitation in the first part and two for the second. A
    constraint has a block for each part and two blocks that move the
    excitation from one part to the other. -/
noncomputable def exchange (Λ : ℝ) : Moves 3 →ₗ[ℝ] Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ where
  toFun x := fromBlocks (gen x.2) (pauli x.1) ((Λ / 4) • rev x.1) (-(gen x.2)ᴴ)
  map_add' x y := by
    simp only [Prod.snd_add, Prod.fst_add, map_add, conjTranspose_add, neg_add, smul_add, fromBlocks_add]
  map_smul' c x := by
    simp only [Prod.smul_snd, Prod.smul_fst, map_smul, conjTranspose_smul, fromBlocks_smul, RingHom.id_apply,
      smul_neg, smul_comm c (Λ / 4), star_trivial]

theorem exchange_apply (Λ : ℝ) (x : Moves 3) :
    exchange Λ x = fromBlocks (gen x.2) (pauli x.1) ((Λ / 4) • rev x.1) (-(gen x.2)ᴴ) := rfl

/-- **The constraints have the commutators of a spacetime with curvature
    Λ.** -/
theorem exchange_comm (Λ : ℝ) (x y : Moves 3) :
    exchange Λ (table Λ x y) = exchange Λ x * exchange Λ y - exchange Λ y * exchange Λ x := by
  have sub : ∀ A B C D A' B' C' D' : Matrix (Fin 2) (Fin 2) ℂ,
      fromBlocks A B C D - fromBlocks A' B' C' D' = fromBlocks (A - A') (B - B') (C - C') (D - D') :=
    fun A B C D A' B' C' D' => by
      rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
      simp only [sub_eq_add_neg]
  have w : Λ • gen (wedge x.1 y.1) = (Λ / 4) • (pauli x.1 * rev y.1 - pauli y.1 * rev x.1) := by
    rw [← gen_wedge, smul_smul]; congr 1; ring
  have star : ∀ v, (pauli v)ᴴ = pauli v := fun v => pauli_hermitian v
  have star' : ∀ v, (rev v)ᴴ = rev v := fun v => by
    show (ver _ _ _ _)ᴴ = ver _ _ _ _
    rw [ver]
    apply eight <;> simp
  have h1 : gen (table Λ x y).2 = gen x.2 * gen y.2 - gen y.2 * gen x.2 +
      (Λ / 4) • (pauli x.1 * rev y.1 - pauli y.1 * rev x.1) := by
    show gen (comm x.2 y.2 + Λ • wedge x.1 y.1) = _
    rw [map_add, map_smul, gen_comm, w]
  have h2 : (table Λ x y).1 = x.2.1 y.1 - y.2.1 x.1 := rfl
  rw [exchange_apply, exchange_apply, exchange_apply, fromBlocks_multiply, fromBlocks_multiply, sub, h1, h2]
  congr 1
  · simp only [Matrix.mul_smul, smul_sub]; abel
  · rw [map_sub, ← gen_pauli, ← gen_pauli]; simp only [Matrix.mul_neg]; abel
  · have e1 := gen_rev x.2 y.1
    have e2 := gen_rev y.2 x.1
    rw [map_sub, smul_sub, ← neg_eq_iff_eq_neg.mpr e1, ← neg_eq_iff_eq_neg.mpr e2]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, smul_neg, smul_add]; abel
  · simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_mul, conjTranspose_smul, star, star',
      star_trivial, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_sub]
    abel

/-- **The parts and spacetime.** Nothing is exchanged in a constraint exactly
    when it leaves the point where it is, and it moves the point later
    exactly when the matrix of the exchange is positive. -/
theorem parts (Λ : ℝ) (x : Moves 3) :
    ((exchange Λ x).toBlocks₁₂ = 0 ∧ (exchange Λ x).toBlocks₂₁ = 0 ↔ x.1 = 0) ∧
      ((exchange Λ x).toBlocks₁₂.PosSemidef ↔ x.1 ∈ cone 3) := by
  rw [exchange_apply, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁]
  refine ⟨⟨fun h => ?_, fun h => by rw [h]; simp⟩, positive _⟩
  refine (cone_order 3).noloop _ ((positive _).mp (by rw [h.1]; exact PosSemidef.zero)) ((positive _).mp ?_)
  rw [map_neg, h.1, neg_zero]; exact PosSemidef.zero

/-- Different constraints are different matrices. -/
theorem faithful (Λ : ℝ) : Function.Injective (exchange Λ) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have h1 : x.1 = 0 := (parts Λ x).1.mp (by rw [hx]; exact ⟨rfl, rfl⟩)
  have h2 : gen x.2 = 0 := by
    have := congrArg toBlocks₁₁ hx
    rwa [exchange_apply, toBlocks_fromBlocks₁₁] at this
  have inj : ∀ v, pauli v = 0 → v = 0 := fun v hv =>
    (cone_order 3).noloop _ ((positive _).mp (by rw [hv]; exact PosSemidef.zero)) ((positive _).mp (by
      rw [map_neg, hv, neg_zero]; exact PosSemidef.zero))
  refine Prod.ext h1 (Subtype.ext <| LinearMap.ext fun v => inj _ ?_)
  rw [← gen_pauli, h2]; simp

#print axioms six
#print axioms gen_pauli
#print axioms gen_comm
#print axioms gen_wedge
#print axioms exchange_comm
#print axioms parts
#print axioms faithful
end Exchange
