import Frontiers.clock_record_time.extensions.Repair

/-! A sector with the calibrated clock marginal. We include all work
coordinates in M. Only the normalized vectors in the sector are
restricted. The projected output may depend on the report. -/
namespace BinaryRecord
open Matrix
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {M : Type*} [Fintype M]

abbrev Table (M : Type*) := Matrix M (Fin 4) ℂ
abbrev Space (M : Type*) := EuclideanSpace ℂ (M × Fin 4)

def R : Matrix (Fin 4) B ℂ := Matrix.of fun j i =>
  if j = 0 ∧ i = 0 ∨ j = 1 ∧ i = 1 then 2 else 0

theorem right_inverse : C * R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [C, R, mul_apply, Matrix.one_apply, Fin.sum_univ_four,
      show (2:Fin 4) ≠ 0 by decide, show (2:Fin 4) ≠ 1 by decide,
      show (3:Fin 4) ≠ 0 by decide, show (3:Fin 4) ≠ 1 by decide]

/-- No choice of isometry for each unit vector is assumed. The calibrated
marginal determines one directly from the first two columns. -/
theorem factor {A : Table M} (h : Aᴴ * A = Cᴴ * C) :
    (A*R)ᴴ * (A*R) = 1 ∧ (A*R)*C = A := by
  constructor
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A, h,
      Matrix.mul_assoc Cᴴ C, right_inverse, Matrix.mul_one, ← conjTranspose_mul,
      right_inverse, conjTranspose_one]
  · let W := 1 - R*C
    have e : C * W = 0 := by
      simp only [W, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, right_inverse,
        Matrix.one_mul, sub_self]
    have z : A * W = 0 := by
      apply conjTranspose_mul_self_eq_zero.mp
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A, h,
        Matrix.mul_assoc Cᴴ C, e, Matrix.mul_zero, Matrix.mul_zero]
    rw [show W = 1 - R*C from rfl, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc] at z
    exact (sub_eq_zero.mp z).symm

def pack (A : Table M) : Space M := WithLp.toLp 2 fun mi => A mi.1 mi.2

def unpack (v : Space M) : Table M := Matrix.of fun m i => v (m,i)

omit [Fintype M] in
theorem pack_unpack (v : Space M) : pack (unpack v) = v := by
  ext ⟨m,i⟩
  rfl

theorem packed (A D : Table M) :
    ⟪pack A, pack D⟫_ℂ = (Aᴴ * D).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct, Fintype.sum_prod_type,
    Finset.sum_comm]
  rfl

def Calibrated (P : Submodule ℂ (Space M)) : Prop :=
  ∀ v ∈ P, ‖v‖ = 1 → (unpack v)ᴴ * unpack v = Cᴴ * C

def acceptance (P : Submodule ℂ (Space M)) (X : Pair M) : ℝ :=
  ‖P.starProjection (pack (X*C))‖^2

theorem test_vector {P : Submodule ℂ (Space M)} (hp : Calibrated P)
    (v : Space M) (mem : v ∈ P) (unit : ‖v‖ = 1) :
    ∃ Y : Pair M, Yᴴ * Y = 1 ∧ pack (Y*C) = v := by
  obtain ⟨iso,e⟩ := factor (hp v mem unit)
  exact ⟨_, iso, by rw [e, pack_unpack]⟩

theorem projected {P : Submodule ℂ (Space M)} (v w : Space M) (mem : v ∈ P) :
    ⟪v, w⟫_ℂ = ⟪v, P.starProjection w⟫_ℂ := by
  have e := (P.sub_starProjection_mem_orthogonal w)
  have eq := (P.mem_orthogonal _).mp e _ mem
  rwa [inner_sub_right, sub_eq_zero] at eq

/-- Normalizing the projected branch realizes its norm as an overlap.
An arbitrary isometric pair suffices if the branch never returns. -/
theorem accepted {P : Submodule ℂ (Space M)} (hp : Calibrated P)
    {V : Pair M} (initial : Vᴴ * V = 1) (X : Pair M) :
    ∃ Y : Pair M, Yᴴ * Y = 1 ∧ acceptance P X ≤ ‖amplitude Y X‖^2 := by
  let w := pack (X*C)
  let v := P.starProjection w
  by_cases hz : v = 0
  · refine ⟨V, initial, ?_⟩
    change ‖v‖^2 ≤ _
    simpa only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (‖amplitude V X‖)
  have hv := P.starProjection_apply_mem w
  have h0 := norm_pos_iff.mpr hz
  let q : ℂ := (‖v‖ : ℂ)⁻¹
  have unit : ‖q • v‖ = 1 := by
    rw [norm_smul]
    simp [q, Complex.norm_real, h0.ne']
  obtain ⟨Y,iso,e⟩ := test_vector hp (q • v) (P.smul_mem q hv) unit
  refine ⟨Y,iso,le_of_eq ?_⟩
  have amp : amplitude Y X = (‖v‖ : ℂ) := by
    rw [amplitude, ← packed, e, projected _ _ (P.smul_mem q hv), inner_smul_left]
    change (starRingEnd ℂ) q * ⟪v,v⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K]
    change (starRingEnd ℂ) q * (‖v‖ : ℂ)^2 = _
    simp only [q, map_inv₀, Complex.conj_ofReal]
    have nz : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp
  change ‖v‖^2 = _
  rw [amp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]

theorem departure {P : Submodule ℂ (Space M)} (hp : Calibrated P)
    {V X Z : Pair M} (initial : Vᴴ*V = 1) (channel : Channel X Z) :
    loss (error X Z) ≤ 1 - (acceptance P X + acceptance P Z) := by
  obtain ⟨Y,iso,a⟩ := accepted hp initial X
  obtain ⟨W,iso',b⟩ := accepted hp initial Z
  exact (bound channel iso iso').trans (sub_le_sub_left (add_le_add a b) 1)

theorem encoding_unit {V : Pair M} (iso : Vᴴ * V = 1) : ‖pack (V*C)‖ = 1 := by
  have h : ⟪pack (V*C),pack (V*C)⟫_ℂ = 1 := by
    rw [packed, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ,
      iso, Matrix.one_mul, trace_mul_comm, calibration]
    norm_num [G, trace, Fin.sum_univ_two]
  have e : ‖pack (V*C)‖^2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), h]
    rfl
  nlinarith [norm_nonneg (pack (V*C))]

theorem achievable_amplitude {P : Submodule ℂ (Space M)} {V : Pair M}
    (iso : Vᴴ*V = 1) (mem : pack (V*C) ∈ P) (K : Bit) :
    ‖(K*G).trace‖^2 ≤ acceptance P (V*K) := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (pack (V*C)) (P.starProjection (pack ((V*K)*C)))
  rw [← projected _ _ mem, packed, encoding_unit iso, one_mul] at h
  change ‖amplitude V (V*K)‖ ≤ _ at h
  rw [compress, ← Matrix.mul_assoc, ← Matrix.mul_assoc, iso, Matrix.one_mul] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem physical {N : Type*} [Fintype N] [DecidableEq N]
    {U : Pair M} (room : Uᴴ*U = 1) {P : Submodule ℂ (Space M)} (hp : Calibrated P)
    {V : Pair N} (iso : Vᴴ*V = 1) {S T : Matrix M N ℂ}
    (complete : Sᴴ * S + Tᴴ * T = 1) :
    loss (error (S*V) (T*V)) ≤ 1 - (acceptance P (S*V) + acceptance P (T*V)) := by
  apply departure hp room
  unfold Channel
  rw [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_add, ← Matrix.mul_assoc Sᴴ, ← Matrix.mul_assoc Tᴴ,
    ← Matrix.add_mul, complete, Matrix.one_mul, iso]

end
end BinaryRecord
