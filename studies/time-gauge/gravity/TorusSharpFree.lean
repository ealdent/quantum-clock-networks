import TorusSharpFreeMoments

/-! # Unbounded canonical shears on the actual physical Fock sector -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc neutral momentum ket ket_unit vacuum)
open NormalField (Op move)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

/-- Sharp operators on the common core, with size measured after Hilbert insertion. -/
def Unbounded (A : Op D) : Prop := ∀ C : ℝ, ∃ x : D, ‖j x‖ = 1 ∧ C < ‖j (A x)‖

private theorem occupation (i : Fin 5) (n : ℕ) : ∃ μ : Occ, num i μ = n := by
  induction n with
  | zero => exact ⟨empty,num_empty _⟩
  | succ n ih =>
    obtain ⟨μ,hμ⟩ := ih
    exact ⟨up i μ,by rw [num_up,hμ]⟩

private theorem norm_gt {x : ↥neutral} {C : ℝ} (h : C^2 < ‖x‖^2) : C < ‖x‖ := by
  by_contra! he
  exact (not_le_of_gt h) (pow_le_pow_left₀ (norm_nonneg _) he 2)

/-- The same unit number states make both operators arbitrarily large. -/
theorem simultaneous {h : ℝ} (hh : h ≠ 0) (i : Fin 5) (C : ℝ) :
    ∃ μ : Occ, ‖j (e μ)‖ = 1 ∧ C < ‖j (Q i (e μ))‖ ∧ C < ‖j (P h i (e μ))‖ := by
  have hp : 0 < h^2 := sq_pos_of_ne_zero hh
  obtain ⟨n,hn⟩ := exists_nat_gt (max (4*C^2) (C^2/h^2))
  obtain ⟨μ,hμ⟩ := occupation i n
  obtain ⟨hq,hm⟩ := max_lt_iff.mp hn
  have hl := (div_lt_iff₀ hp).mp hm
  refine ⟨μ,j_e_unit _,norm_gt ?_,norm_gt ?_⟩
  · rw [Q_norm_sq,hμ]
    nlinarith [sq_nonneg C]
  · rw [P_norm_sq,hμ]
    nlinarith [sq_nonneg C]

theorem Q_unbounded (i : Fin 5) : Unbounded (Q i) := by
  intro C
  obtain ⟨μ,hu,hq,_⟩ := simultaneous one_ne_zero i C
  exact ⟨e μ,hu,hq⟩

theorem P_unbounded {h : ℝ} (hh : h ≠ 0) (i : Fin 5) : Unbounded (P h i) := by
  intro C
  obtain ⟨μ,hu,_,hp⟩ := simultaneous hh i C
  exact ⟨e μ,hu,hp⟩

/-- No bounded detector can even have bounded *uniform* error on the core unit sphere. -/
theorem Unbounded.gap {A : Op D} (hu : Unbounded A) (B : ↥neutral →L[ℂ] ↥neutral)
    (C : ℝ) : ∃ x : D, ‖j x‖ = 1 ∧ C < ‖j (A x) - B (j x)‖ := by
  obtain ⟨x,hx,hs⟩ := hu (C + ‖B‖)
  have hb := B.le_opNorm (j x)
  rw [hx,mul_one] at hb
  refine ⟨x,hx,?_⟩
  linarith [norm_sub_norm_le (j (A x)) (B (j x))]

/-- Independent real choices of shear units, with inverse units for momentum. -/
theorem scaled {h : ℝ} (hh : 0 < h) {b : Fin 5 → ℝ} (hb : ∀ i, b i ≠ 0) (i k : Fin 5) :
    NormalField.Sym j ((b k : ℂ) • Q k) ∧
    NormalField.Sym j (((b i : ℂ)⁻¹) • P h i) ∧
    ShearLift.actAt h (((b i : ℂ)⁻¹) • P h i) ((b k : ℂ) • Q k) =
      if i = k then 1 else 0 := by
  refine ⟨(Q_sym k).scale _ (Complex.conj_ofReal _),
    (P_sym h i).scale _ (by rw [map_inv₀,Complex.conj_ofReal]),?_⟩
  rw [ShearLift.actAt,NormalField.smul_move,NormalField.move_smul,move_eq]
  split
  · subst k
    rw [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (hb i)),
      inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hh.ne')]
  · simp

/-- A single dense, vacuum-containing realization of all five pairs.
The equality in the last line holds as operators on the invariant algebraic core. -/
theorem realization {h : ℝ} (hh : 0 < h) :
    Function.Injective j ∧ DenseRange j ∧ j ground = vacuum ∧
    (∀ i, NormalField.Sym j (Q i) ∧ NormalField.Sym j (P h i) ∧
      Unbounded (Q i) ∧ Unbounded (P h i)) ∧
    (∀ i k, Q i * Q k = Q k * Q i ∧ P h i * P h k = P h k * P h i ∧
      ShearLift.actAt h (P h i) (Q k) = if i = k then 1 else 0) :=
  ⟨j_injective,j_dense,j_ground,
    fun i => ⟨Q_sym i,P_sym h i,Q_unbounded i,P_unbounded hh.ne' i⟩,
    fun i k => ⟨Q_comm i k,P_comm h i k,canonical hh i k⟩⟩

#print axioms simultaneous
#print axioms Unbounded.gap
#print axioms scaled
#print axioms realization

end ADM.Quantum.Sharp.Free
