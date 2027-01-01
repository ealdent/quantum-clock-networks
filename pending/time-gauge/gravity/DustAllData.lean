import DustRigidity
import DustTowerSolutions

/-!
# The entire spatial kernel as initial data

The formal solutions include both the dust and field terms in the spatial
equation. At a uniform reading every coefficient belongs to the spatial
kernel separately, so it can be sent through the Hilbert representation.
-/

noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler DustEnergy
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 900000

variable (u : Interaction) (Λ : ℝ) (B : Band) (p : spatialKernel)

theorem history_solution : Solution u Λ (fun T => history u Λ T p.val) :=
  solution_history u Λ p.val (invariant_iff_mem.mpr p.property)

variable {u Λ} {q : R → ℕ → Wave}

/-- Reading off the datum of an arbitrary homogeneous joint solution. -/
def Solution.datum (h : Solution u Λ q) : spatialKernel :=
  ⟨q 0 0, invariant_iff_mem.mp h.invariant⟩

theorem Solution.reconstruct (h : Solution u Λ q) :
    q = (fun T => history u Λ T h.datum.val) := funext h.classify

theorem Solution.datum_unique (h : Solution u Λ q) (x : spatialKernel) :
    q = (fun T => history u Λ T x.val) ↔ h.datum = x := by
  constructor
  · intro e
    apply Subtype.ext
    simpa only [history_zero] using congrFun (congrFun e 0) 0
  · intro e
    exact h.reconstruct.trans (congrArg (fun y : spatialKernel => fun T => history u Λ T y.val) e)

variable (u Λ)

/-- A bijection, without any cyclic restriction or spectral choice. -/
def formalEquiv : spatialKernel ≃ {q // Solution u Λ q} where
  toFun p := ⟨_, history_solution u Λ p⟩
  invFun q := q.property.datum
  left_inv p := Subtype.ext (history_zero u Λ 0 p.val)
  right_inv q := Subtype.ext q.property.reconstruct.symm

theorem formal_iff (q : R → ℕ → Wave) :
    Solution u Λ q ↔ ∃! p : spatialKernel, q = (fun T => history u Λ T p.val) := by
  constructor
  · intro h
    exact ⟨h.datum, h.reconstruct, fun x e => ((h.datum_unique x).mp e).symm⟩
  · rintro ⟨x, rfl, _⟩
    exact history_solution u Λ x

def term (t : ℝ) (n : ℕ) : spatialKernel :=
  (((-Complex.I * (t : ℂ)) ^ n) / (n.factorial : ℂ)) • ((reducedH u Λ ^ n) p)

theorem term_val (t : ℝ) (n : ℕ) :
    (term u Λ p t n).val = history u Λ (constR R t) p.val n := by
  have he : constR R t = t • (1 : R) := Algebra.algebraMap_eq_smul_one t
  rw [he, history_scale, uniform_power, real_wave, smul_smul, term,
    Submodule.coe_smul_of_tower, reducedH_pow_apply, mul_pow, Complex.ofReal_pow]
  congr 1
  ring

theorem uniform_spatial (t : ℝ) (n : ℕ) :
    history u Λ (constR R t) p.val n ∈ spatialKernel :=
  (term_val u Λ p t n) ▸ (term u Λ p t n).property

theorem uniform_sum (t : ℝ) :
    HasSum (fun n => (decomposition u Λ).encode B
      ⟨history u Λ (constR R t) p.val n, uniform_spatial u Λ p t n⟩)
      ((decomposition u Λ).evolve B t ((decomposition u Λ).encode B p)) := by
  have he (n : ℕ) : (⟨history u Λ (constR R t) p.val n,
      uniform_spatial u Λ p t n⟩ : spatialKernel) = term u Λ p t n :=
    Subtype.ext (term_val u Λ p t n).symm
  simp only [he, term, map_smul]
  exact (decomposition u Λ).encoded_series B p t

variable {u Λ}

theorem Solution.uniform_spatial (h : Solution u Λ q) (t : ℝ) (n : ℕ) :
    q (constR R t) n ∈ spatialKernel := by
  rw [h.classify]
  exact Dust.uniform_spatial u Λ h.datum t n

theorem Solution.uniform_sum (h : Solution u Λ q) (t : ℝ) :
    HasSum (fun n => (decomposition u Λ).encode B
      ⟨q (constR R t) n, h.uniform_spatial t n⟩)
      ((decomposition u Λ).evolve B t ((decomposition u Λ).encode B h.datum)) := by
  refine (Dust.uniform_sum u Λ B h.datum t).congr_fun fun n => ?_
  exact congrArg ((decomposition u Λ).encode B) (Subtype.ext (congrFun (h.classify _) _))

#print axioms history_solution
#print axioms Solution.reconstruct
#print axioms Solution.datum_unique
#print axioms formalEquiv
#print axioms formal_iff
#print axioms term_val
#print axioms uniform_spatial
#print axioms uniform_sum
#print axioms Solution.uniform_spatial
#print axioms Solution.uniform_sum
end ADM.Quantum.Dust
