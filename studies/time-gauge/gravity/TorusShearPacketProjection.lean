import TorusShearPacketEntry

/-! # The finite shear projection in the physical Hilbert space -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Shear
open Filter Set
open scoped Topology BigOperators ComplexConjugate InnerProductSpace
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

def window (g : Fin 5) (z : ℂ) (h : ℝ) : Finset AllOcc :=
  (keep (mean z h)).image (occ g)

theorem window_neutral {g : Fin 5} {z : ℂ} {h : ℝ} {μ : AllOcc}
    (hμ : μ ∈ window g z h) : momentum μ = 0 := by
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hμ
  exact occ_neutral g n

theorem projection_neutral (g : Fin 5) (z : ℂ) (h : ℝ) (x : Space) :
    project (window g z h) x ∈ neutral := by
  intro μ hμ
  rw [project_coeff, if_neg (fun he => hμ (window_neutral he))]

/-- Choose the smallest section once. The projection agrees in every enlargement. -/
def raw (g : Fin 5) (z : ℂ) (h : ℝ) : ↥neutral :=
  ⟨project (window g z h) (source (label g z ∘ embed ∅) h), projection_neutral _ _ _ _⟩

theorem raw_eq (S : Finset Site) (g : Fin 5) (z : ℂ) (h : ℝ) :
    (raw g z h).val = project (window g z h) (source (label g z ∘ embed S) h) := by
  apply lp.ext
  funext μ
  simp only [raw, project_coeff]
  by_cases hμ : μ ∈ window g z h
  · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hμ
    rw [source_entry, source_entry]
  · rw [if_neg hμ, if_neg hμ]

theorem raw_support {g : Fin 5} {z : ℂ} {h : ℝ} {μ : AllOcc}
    (hμ : (raw g z h).val μ ≠ 0) : μ ∈ window g z h := by
  by_contra he
  exact hμ (by rw [raw_eq ∅, project_coeff, if_neg he])

theorem project_sq (E : Finset AllOcc) (x : Space) :
    ‖project E x‖ ^ 2 = ∑ μ ∈ E, ‖x μ‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), project_inner, project_twice, project_apply]
  simp only [sum_inner, inner_smul_left, basis_left, Complex.conj_mul',
    RCLike.re_to_complex, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem raw_sq (g : Fin 5) (z : ℂ) (h : ℝ) :
    ‖raw g z h‖ ^ 2 = ∑ n ∈ keep (mean z h), atom (mean z h) n := by
  rw [← Submodule.norm_coe, raw_eq ∅, project_sq, window,
    Finset.sum_image (occ_injective g).injOn]
  exact Finset.sum_congr rfl fun n _ => source_sq _ _ _ _ n

theorem raw_pos (g : Fin 5) {z : ℂ} (hz : z ≠ 0) {h : ℝ} (hh : 0 < h) :
    0 < ‖raw g z h‖ := by
  have hx := mean_pos hz hh
  have hp : 0 < ‖raw g z h‖ ^ 2 := by
    rw [raw_sq]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := atom (mean z h))
      (fun n _ => atom_nonneg hx.le n) (one_mem _))
    unfold atom
    positivity
  exact (sq_pos_iff.mp hp).lt_or_gt.resolve_left (not_lt.mpr (norm_nonneg _))

theorem raw_le (g : Fin 5) (z : ℂ) (h : ℝ) : ‖raw g z h‖ ≤ 1 := by
  rw [← Submodule.norm_coe, raw_eq ∅]
  exact (project_contract _ _).trans_eq (source_unit _ _)

theorem raw_inner (S : Finset Site) (g : Fin 5) (z : ℂ) (h : ℝ) :
    ⟪(raw g z h).val, source (label g z ∘ embed S) h⟫_ℂ = (‖raw g z h‖ : ℂ) ^ 2 := by
  have he (E : Finset AllOcc) (x : Space) : ⟪project E x, project E x⟫_ℂ =
      ⟪project E x, x⟫_ℂ := by rw [project_inner, project_twice]
  rw [← Submodule.norm_coe, raw_eq S, ← he, inner_self_eq_norm_sq_to_K]
  rfl

#print axioms raw_eq
#print axioms raw_sq
#print axioms raw_pos
end ADM.Quantum.AntiWick.Infinite.Packet.Shear
