import ADMIntrinsic

/-!
# The metric-dependent bracket is outside the algebra of fixed shifts

Every finite complex linear combination of products of prescribed
spatial generators and the identity commutes with dilation. The shift
in a nonzero normal-normal bracket cannot have such a presentation.
A smeared volume detects a nonzero example even on the flat metric.
-/

noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

private theorem scale_bracket {A : Type} [Ring A] [Algebra ℂ A]
    {x y : A} {s : ℂ} (h : x * y - y * x = s • y) (r : ℂ) :
    (r • x) * y - y * (r • x) = (r * s) • y := by
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h, smul_smul]

/-- The diagnostic only uses the unit-lapse normal, volume and the
shift in the normal-normal bracket. -/
theorem volume_bracket_S (u : Interaction) (Λ : ℝ) (N M : R) :
    Positivity.comm (Positivity.comm (H u Λ 1) volumeMultiplier) (S N M) =
      (-1 / 2 : ℂ) • S N M := by
  change (H u Λ 1 * volumeMultiplier - volumeMultiplier * H u Λ 1) * S N M -
    S N M * (H u Λ 1 * volumeMultiplier - volumeMultiplier * H u Λ 1) = _
  rw [HV]
  have h := scale_bracket (x := E) (y := S N M) (s := Complex.I) (ES N M) (Complex.I / 2)
  rwa [div_mul_eq_mul_div, Complex.I_mul_I] at h

/-- The unital algebra generated using constant complex coefficients. -/
def prescribed : Subalgebra ℂ (Module.End ℂ Wave) := Algebra.adjoin ℂ (Set.range D)

theorem prescribed_commutes {T : Module.End ℂ Wave} (h : T ∈ prescribed) :
    E * T = T * E := by
  have incl : prescribed ≤ Subalgebra.centralizer ℂ ({E} : Set (Module.End ℂ Wave)) := by
    apply Algebra.adjoin_le
    rintro _ ⟨X,rfl⟩
    change ∀ Y ∈ ({E} : Set (Module.End ℂ Wave)), Y * D X = D X * Y
    intro Y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact sub_eq_zero.mp (ED X)
  exact (Subalgebra.mem_centralizer_iff ℂ).mp (incl h) E (Set.mem_singleton _)

private theorem eigen_noncommutes {A : Type} [Ring A] [Algebra ℂ A]
    {x y : A} (h : x * y - y * x = Complex.I • y) (hc : x * y = y * x) : y = 0 := by
  rw [hc, sub_self] at h
  exact (smul_eq_zero.mp h.symm).resolve_left Complex.I_ne_zero

theorem S_prescribed_iff (N M : R) : S N M ∈ prescribed ↔ S N M = 0 := by
  constructor
  · exact fun h => eigen_noncommutes (x := E) (y := S N M) (ES N M) (prescribed_commutes h)
  · intro h
    rw [h]
    exact prescribed.zero_mem

theorem sine_S_ne_zero : S 1 (sn 0) ≠ 0 := by
  intro h
  apply volume_response_ne (flat 0)
  change (S 1 (sn 0) _).val (flat 0) = _
  rw [h]
  rfl

theorem sine_S_noncentral : E * S 1 (sn 0) ≠ S 1 (sn 0) * E :=
  fun hc => sine_S_ne_zero (eigen_noncommutes (x := E) (y := S 1 (sn 0)) (ES 1 (sn 0)) hc)

theorem sine_S_not_prescribed : S 1 (sn 0) ∉ prescribed :=
  fun h => sine_S_ne_zero ((S_prescribed_iff 1 (sn 0)).mp h)

theorem sine_S_ne_shift_scalar (X : Vec R) (c : ℂ) : S 1 (sn 0) ≠ D X + c • (1 : Module.End ℂ Wave) := by
  intro h
  apply sine_S_not_prescribed
  rw [h]
  exact prescribed.add_mem (Algebra.subset_adjoin ⟨X,rfl⟩)
    (prescribed.smul_mem prescribed.one_mem c)

theorem sine_S_ne_shift (X : Vec R) : S 1 (sn 0) ≠ D X := by
  intro h
  apply sine_S_not_prescribed
  rw [h]
  exact Algebra.subset_adjoin ⟨X,rfl⟩

theorem sine_HH_not_prescribed (u : Interaction) (Λ : ℝ) :
    H u Λ 1 * H u Λ (sn 0) - H u Λ (sn 0) * H u Λ 1 ∉ prescribed := by
  rw [HH]
  intro h
  have m := prescribed.smul_mem h (-Complex.I)
  rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at m
  exact sine_S_not_prescribed m

#print axioms volume_bracket_S
#print axioms prescribed_commutes
#print axioms S_prescribed_iff
#print axioms sine_S_ne_zero
#print axioms sine_S_noncentral
#print axioms sine_S_not_prescribed
#print axioms sine_S_ne_shift_scalar
#print axioms sine_S_ne_shift
#print axioms sine_HH_not_prescribed
end ADM.Quantum
