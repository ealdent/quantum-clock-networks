import ADMLocalTransport

/-! # Dust normal and spatial generators

We use the underlying real wave space so that the lapse argument
is real linear. The operators on waves still come from complex-linear
ones. The signs are G(a) = −i H(a) and P(X) = i D(X).
-/
noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

variable (u : Interaction) (Λ : ℝ)

def gen : L →ₗ[ℝ] Module.End ℝ Wave where
  toFun a := (-Complex.I • linearH u Λ a).restrictScalars ℝ
  map_add' a b := by
    apply LinearMap.ext
    intro ψ
    change -Complex.I • (linearH u Λ (a + b) ψ) =
      -Complex.I • (linearH u Λ a ψ) + -Complex.I • (linearH u Λ b ψ)
    rw [map_add, LinearMap.add_apply, smul_add]
  map_smul' c a := by
    apply LinearMap.ext
    intro ψ
    change -Complex.I • (linearH u Λ (c • a) ψ) = c • (-Complex.I • (linearH u Λ a ψ))
    rw [map_smul, LinearMap.smul_apply, smul_comm]

def spatial (X : Vec R) : Module.End ℝ Wave :=
  (Complex.I • D X).restrictScalars ℝ

theorem gen_apply (a : L) (ψ : Wave) :
    gen u Λ a ψ = -Complex.I • (localH u Λ a ψ) := rfl

theorem spatial_apply (X : Vec R) (ψ : Wave) : spatial X ψ = Complex.I • (D X ψ) := rfl

theorem gen_at (z : Q) (a b : L) (ψ : Wave) (he : region.read z a = region.read z b) :
    (gen u Λ a ψ).val z = (gen u Λ b ψ).val z := by
  change -Complex.I * (localH u Λ a ψ).val z = -Complex.I * (localH u Λ b ψ).val z
  rw [localH_at, localH_at, he]

theorem transport_gen {X : Vec R} {a c : L} (h : Transport X a c) (ψ : Wave) :
    spatial X (gen u Λ a ψ) = gen u Λ a (spatial X ψ) - gen u Λ c ψ := by
  have t := LinearMap.congr_fun (local_DH u Λ h) ψ
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply] at t
  simp only [spatial_apply, gen_apply, map_smul, smul_smul, mul_neg, neg_mul, Complex.I_mul_I,
    neg_neg, one_smul]
  have n : -Complex.I • (localH u Λ c ψ) = -(Complex.I • (localH u Λ c ψ)) :=
    neg_smul Complex.I (localH u Λ c ψ)
  rw [n, sub_neg_eq_add]
  exact (sub_eq_iff_eq_add'.mp t)

#print axioms gen
#print axioms spatial
#print axioms gen_at
#print axioms transport_gen
end ADM.Quantum.Dust
