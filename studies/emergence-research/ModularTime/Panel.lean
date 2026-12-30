import ModularTime.Blind

/-! Pairwise observations determine a subspace via null tests.
Use complex coefficients even for a real symmetric table. Constants
added to all entries are invisible to these tests. -/
namespace ModularTime.Comparison
open Real Set Finset MeasureTheory Returns Unwrap Dates
open scoped ComplexConjugate
noncomputable section
variable {d n : ℕ} {J K : Type*}

variable [Fintype J]

def wave (x : ℝ) (T : J → ℝ) (a : J → ℂ) := ∑ i, a i * turn (x*T i)

def quad (D : J → J → ℂ) (a : J → ℂ) := ∑ i, ∑ j, a i * conj (a j) * D i j

def detects (D : J → J → ℂ) (G : K → ℝ) (S : J → ℝ) :=
  ∀ a, (∑ i, a i) = 0 ∧ quad D a = 0 ↔ ∀ k, wave (G k) S a = 0

theorem expand (φ : Module.Dual ℂ (J → ℂ)) (z : J → ℂ) :
    φ z = ∑ i, φ (Pi.basisFun ℂ J i) * z i := by
  have k := congrArg φ ((Pi.basisFun ℂ J).sum_repr z)
  rw [map_sum] at k
  exact k.symm.trans (sum_congr rfl fun i _ => by
    rw [map_smul,Pi.basisFun_repr,smul_eq_mul,mul_comm])

theorem annihilate (G : K → ℝ) (S : J → ℝ) (φ : Module.Dual ℂ (J → ℂ)) :
    φ ∈ (hull G S).dualAnnihilator ↔
      ∀ k, wave (G k) S (fun i => φ (Pi.basisFun ℂ J i)) = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro all k
    exact (expand φ (line G S k)).symm.trans (all _ (Submodule.subset_span (mem_range_self k)))
  intro h
  have m : hull G S ≤ LinearMap.ker φ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change φ (line G S i) = 0
    rw [expand]
    exact h i
  exact fun _ u => m u

theorem same {I : Type*} {F : I → ℝ} {G : K → ℝ} {T S : J → ℝ}
    {D : J → J → ℂ} (a : detects D F T) (b : detects D G S) : hull G S = hull F T := by
  have e : (hull G S).dualAnnihilator = (hull F T).dualAnnihilator := by
    ext φ
    rw [annihilate,annihilate,← a,← b]
  exact le_antisymm (Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp e.ge)
    (Subspace.dualAnnihilator_le_dualAnnihilator_iff.mp e.le)

theorem offset (C : J → J → ℂ) (b : ℂ) {a : J → ℂ} (e : (∑ i, a i) = 0) :
    quad (fun i j => C i j - b) a = quad C a := by
  have z : ∑ j, conj (a j) = 0 := by rw [← map_sum,e,map_zero]
  simp only [quad,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,z,mul_zero,zero_mul,
    sub_zero]

end
end ModularTime.Comparison
