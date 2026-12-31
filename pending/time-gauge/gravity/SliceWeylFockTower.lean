import SliceWeylFockLabels

/-! # Isometric identification with all signed two-polarization wave occupations -/

noncomputable section
namespace ADM.Slice.Tidal.Fock
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick (basis basis_left)

section
variable {ι κ : Type} {e : Multiset ι → Multiset κ}

private theorem norm_series (x : Quantum.AntiWick.Fock ι) :
    HasSum (fun μ => ‖x μ‖^2) (‖x‖^2) := by
  simpa using lp.hasSum_norm (p:=2) (by norm_num) x

private theorem extended_series (he : Function.Injective e) (x : Quantum.AntiWick.Fock ι) :
    HasSum (fun μ => ‖Function.extend e x 0 μ‖^2) (‖x‖^2) := by
  refine (he.hasSum_iff fun μ hm => ?_).mp ((norm_series x).congr_fun fun μ => ?_)
  · rw [Function.extend_apply' _ _ _ hm,Pi.zero_apply,norm_zero]; norm_num
  · rw [Function.comp_apply,he.extend_apply]

/-- Extend by zero off the image of the occupation map. -/
private def push (he : Function.Injective e) :
    Quantum.AntiWick.Fock ι →ₗᵢ[ℂ] Quantum.AntiWick.Fock κ where
  toFun x := ⟨Function.extend e x 0,memℓp_gen (by simpa using (extended_series he x).summable)⟩
  map_add' x y := by
    apply lp.ext
    funext μ
    change Function.extend e ⇑(x+y) 0 μ = Function.extend e x 0 μ + Function.extend e y 0 μ
    by_cases h : μ ∈ range e
    · obtain ⟨ν,rfl⟩ := h
      rw [he.extend_apply,he.extend_apply,he.extend_apply]; rfl
    · rw [Function.extend_apply' _ _ _ h,Function.extend_apply' _ _ _ h,
        Function.extend_apply' _ _ _ h,Pi.zero_apply,zero_add]
  map_smul' c x := by
    apply lp.ext
    funext μ
    change Function.extend e ⇑(c • x) 0 μ = c • Function.extend e x 0 μ
    by_cases h : μ ∈ range e
    · obtain ⟨ν,rfl⟩ := h
      rw [he.extend_apply,he.extend_apply]; rfl
    · rw [Function.extend_apply' _ _ _ h,Function.extend_apply' _ _ _ h,
        Pi.zero_apply,smul_zero]
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((norm_series _).unique (extended_series he x))

private theorem push_coeff (he : Function.Injective e) (x : Quantum.AntiWick.Fock ι)
    (μ : Multiset ι) : push he x (e μ) = x μ := he.extend_apply x 0 μ

private theorem push_zero (he : Function.Injective e) (x : Quantum.AntiWick.Fock ι)
    {μ : Multiset κ} (hm : μ ∉ range e) : push he x μ = 0 := Function.extend_apply' (f:=e) x (0:Multiset κ → ℂ) μ hm

private theorem push_range (he : Function.Injective e) (y : Quantum.AntiWick.Fock κ)
    (hy : ∀ μ ∉ range e, y μ = 0) : ∃ x, push he x = y := by
  have hs : Summable fun ν => ‖y (e ν)‖^2 := (norm_series y).summable.comp_injective he
  let x : Quantum.AntiWick.Fock ι := ⟨fun μ => y (e μ),memℓp_gen (by simpa using hs)⟩
  refine ⟨x,lp.ext (funext fun μ => ?_)⟩
  by_cases h : μ ∈ range e
  · obtain ⟨ν,rfl⟩ := h
    exact push_coeff he x ν
  rw [push_zero he x h,hy μ h]

private theorem push_basis (he : Function.Injective e) (μ : Multiset ι) :
    push he (basis ι μ) = basis κ (e μ) := by
  classical
  apply lp.ext
  funext ν
  by_cases h : ν ∈ range e
  · obtain ⟨τ,rfl⟩ := h
    rw [push_coeff,← basis_left,← basis_left,orthonormal_iff_ite.mp (basis ι).orthonormal,
      orthonormal_iff_ite.mp (basis κ).orthonormal]
    simp only [he.eq_iff]
  · rw [push_zero he _ h,← basis_left,orthonormal_iff_ite.mp (basis κ).orthonormal,
      if_neg (fun h' => h ⟨μ,h'.symm⟩)]

end

abbrev Waves := Quantum.AntiWick.Fock WaveMode

private def seat : Waves →ₗᵢ[ℂ] Space where
  toFun x := ⟨push slots_injective x,fun μ hm =>
    push_zero slots_injective x (fun hr => (slots_range μ).mp hr hm)⟩
  map_add' x y := incl.injective (map_add (push slots_injective) x y)
  map_smul' c x := incl.injective (map_smul (push slots_injective) c x)
  norm_map' x := (push slots_injective).norm_map x

/-- A genuine Hilbert equivalence. It carries all wave occupations, with no
particle or frequency truncation. -/
def tower : Waves ≃ₗᵢ[ℂ] Space := LinearIsometryEquiv.ofSurjective seat (by
  intro v
  obtain ⟨x,hx⟩ := push_range slots_injective (incl v) fun μ hμ =>
    v.property μ (not_not.mp (mt (slots_range μ).mpr hμ))
  exact ⟨x,incl.injective hx⟩)

theorem tower_coeff (v : Waves) (μ : Multiset WaveMode) :
    incl (tower v) (slots μ) = v μ := push_coeff slots_injective v μ

theorem tower_basis (μ : Multiset WaveMode) :
    incl (tower (basis WaveMode μ)) = basis Momentum (slots μ) :=
  push_basis slots_injective μ

theorem tower_vacuum : tower (basis WaveMode 0) = embed ground :=
  incl.injective (tower_basis 0)

theorem tower_evolution (s : ℝ) (v : Waves) (μ : Multiset WaveMode) :
    tower.symm (flow s (tower v)) μ =
      phase (-((μ.map fun i => Quantum.LatticeTT.freq i.1.1.val).sum * s)) * v μ := by
  rw [← tower_coeff,tower.apply_symm_apply,flow_apply,evolution_coeff,slots_total,tower_coeff]

theorem tower_space (x : X) (v : Waves) (μ : Multiset WaveMode) :
    tower.symm (spatial x (tower v)) μ =
      phase (angle (charge (slots μ)) x) * v μ := by
  rw [← tower_coeff,tower.apply_symm_apply,spatial_apply,space_entry,tower_coeff]

theorem allSlots_injective : Function.Injective allSlots :=
  Multiset.map_injective Sum.inr_injective

/-- The five homogeneous shears are in the zero-occupation state here. -/
def wavesOnly : Waves →ₗᵢ[ℂ] Quantum.AntiWick.Fock Quantum.AntiWick.Infinite.AllMode :=
  push allSlots_injective

theorem wavesOnly_basis (μ : Multiset WaveMode) :
    wavesOnly (basis WaveMode μ) =
      basis Quantum.AntiWick.Infinite.AllMode (allSlots μ) :=
  push_basis allSlots_injective μ

theorem wavesOnly_coeff (x : Waves) (μ : Multiset WaveMode) :
    wavesOnly x (allSlots μ) = x μ := push_coeff allSlots_injective x μ

theorem wavesOnly_zero (x : Waves) {μ : Multiset Quantum.AntiWick.Infinite.AllMode}
    (hm : μ ∉ range allSlots) : wavesOnly x μ = 0 := push_zero allSlots_injective x hm

#print axioms wavesOnly_basis
#print axioms tower
#print axioms tower_vacuum
#print axioms tower_evolution
#print axioms tower_space
end ADM.Slice.Tidal.Fock
