import TorusCanonicalAutonomousConstraint
/-! # Normalized histories and exact kernel characterization -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι κ : Type} {A : ι → Type} [Fintype ι] [∀ i, Fintype (A i)]
open ContinuousLinearMap (adjoint)

abbrev Pathway {ι : Type} (A : ι → Type) [∀ i, Fintype (A i)] :=
  ∀ i, System →ₗᵢ[ℂ] Bank (A i)

/-- The initial record has no extra free data. Every instruction takes
the corresponding coherent prefix to the next one. -/
structure Solves (m : Program A κ) (V : Pathway A) : Prop where
  onto : Function.Surjective (V m.root)
  next : ∀ (e : κ) (x : System), V (m.link e).dst x = (m.link e).gate (V (m.link e).src x)

def factor (ι : Type) [Fintype ι] : ℂ := (Real.sqrt (Fintype.card ι : ℝ) : ℂ)⁻¹

theorem factor_ne (i : ι) : factor ι ≠ 0 := by
  letI : Nonempty ι := ⟨i⟩
  unfold factor
  exact inv_ne_zero (by exact_mod_cast Real.sqrt_ne_zero'.mpr (by positivity : 0 < (Fintype.card ι : ℝ)))

theorem balance (i : ι) : Fintype.card ι * ‖factor ι‖^2 = (1:ℝ) := by
  letI : Nonempty ι := ⟨i⟩
  have hp : 0 < (Fintype.card ι : ℝ) := by positivity
  rw [factor,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    inv_pow,Real.sq_sqrt hp.le,mul_inv_cancel₀ hp.ne']

/-- Each program layer has the same total probability. -/
def encode (m : Program A κ) (V : Pathway A) : System →ₗᵢ[ℂ] Book A where
  toFun x := WithLp.toLp 2 (fun i => factor ι • V i x)
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp only [PiLp.toLp_apply,map_add,smul_add,PiLp.add_apply]
  map_smul' c x := by
    apply PiLp.ext
    intro i
    simp only [PiLp.toLp_apply,map_smul,PiLp.smul_apply,RingHom.id_apply]
    exact smul_comm _ _ _
  norm_map' x := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    change ‖WithLp.toLp 2 (fun i => factor ι • V i x)‖^2 = _
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.toLp_apply,norm_smul,LinearIsometry.norm_map,mul_pow,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,balance m.root,one_mul]

theorem encode_at (m : Program A κ) (V : Pathway A) (x : System) (i : ι) :
    encode m V x i = factor ι • V i x := rfl

variable {m : Program A κ} {V : Pathway A}

theorem Solves.consistent (H : Solves m V) (x : System) : Consistent m (encode m V x) := by
  intro e
  rw [encode_at,encode_at,map_smul,H.next]

variable [Fintype κ]

theorem Solves.ground (H : Solves m V) (x : System) :
    constraint m (encode m V x) = 0 := (constraint_zero ..).mpr (H.consistent x)

theorem Solves.kernel (H : Solves m V) (z : Book A) :
    constraint m z = 0 ↔ ∃ x : System, encode m V x = z := by
  constructor
  · intro hz
    obtain ⟨x,hx⟩ := H.onto ((factor ι)⁻¹ • z m.root)
    refine ⟨x,(H.consistent x).unique ((constraint_zero ..).mp hz) ?_⟩
    rw [encode_at,hx,smul_smul,mul_inv_cancel₀ (factor_ne m.root),one_smul]
  rintro ⟨x,rfl⟩
  exact H.ground x

#print axioms factor_ne
#print axioms balance
#print axioms encode_at
#print axioms Solves.consistent
#print axioms Solves.ground
#print axioms Solves.kernel

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
