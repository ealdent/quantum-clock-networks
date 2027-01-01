import SliceWeylLiftBase

/-! # Occupation extension and exact particle-number control -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Lift
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick.Infinite (neutral)

namespace Reserve
variable {E : Scheme} (h : Reserve E)

include h in
private theorem mass (R : ℕ) (v : H) :
    HasSum (fun μ => ‖Function.extend (E R) v 0 μ‖^2) (‖v‖^2) := by
  refine ((h.inj R).hasSum_iff fun μ hm => ?_).mp
    ((Particles.mass_sum v).congr_fun fun μ => ?_)
  · rw [Function.extend_apply' _ _ _ hm,Pi.zero_apply,norm_zero]; norm_num
  · rw [Function.comp_apply,(h.inj R).extend_apply]

private def raw (R : ℕ) : H →ₗᵢ[ℂ] H where
  toFun v := ⟨Function.extend (E R) v 0,memℓp_gen (by simpa using (h.mass R v).summable)⟩
  map_add' v w := by
    refine lp.ext (funext fun μ => ?_)
    change Function.extend (E R) ⇑(v+w) 0 μ =
      Function.extend (E R) v 0 μ + Function.extend (E R) w 0 μ
    by_cases hμ : μ ∈ range (E R)
    · obtain ⟨ν,rfl⟩ := hμ
      simp only [(h.inj R).extend_apply,lp.coeFn_add,Pi.add_apply]
    · simp only [Function.extend_apply' _ _ _ hμ,Pi.zero_apply,zero_add]
  map_smul' c v := by
    refine lp.ext (funext fun μ => ?_)
    change Function.extend (E R) ⇑(c • v) 0 μ = c • Function.extend (E R) v 0 μ
    by_cases hμ : μ ∈ range (E R)
    · obtain ⟨ν,rfl⟩ := hμ
      rw [(h.inj R).extend_apply,(h.inj R).extend_apply]; rfl
    · simp only [Function.extend_apply' _ _ _ hμ,Pi.zero_apply,smul_zero]
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((Particles.mass_sum _).unique (h.mass R v))

private theorem raw_coeff (R : ℕ) (x : H) (μ : Occ) : h.raw R x (E R μ) = x μ :=
  (h.inj R).extend_apply x 0 μ

private theorem raw_zero (R : ℕ) (x : H) {μ : Occ} (hm : μ ∉ range (E R)) :
    h.raw R x μ = 0 := Function.extend_apply' (f:=E R) x (0:Occ → ℂ) μ hm

private theorem raw_radiative (R : ℕ) (x : Space) : h.raw R (incl x) ∈ radiative := by
  intro μ hm
  by_cases hμ : μ ∈ range (E R)
  · obtain ⟨ν,rfl⟩ := hμ
    rw [h.raw_coeff]
    exact x.property ν ((h.zero R ν).mp hm)
  exact h.raw_zero R _ hμ

def seat (R : ℕ) : Space →ₗᵢ[ℂ] Space where
  toFun x := ⟨h.raw R (incl x),h.raw_radiative R x⟩
  map_add' x y := incl.injective (map_add (h.raw R) (incl x) (incl y))
  map_smul' c x := incl.injective (map_smul (h.raw R) c (incl x))
  norm_map' x := (h.raw R).norm_map (incl x)

theorem seat_coeff (R : ℕ) (x : Space) (μ : Occ) :
    incl (h.seat R x) (E R μ) = incl x μ := h.raw_coeff R _ μ

theorem seat_zero (R : ℕ) (x : Space) {μ : Occ} (hm : μ ∉ range (E R)) :
    incl (h.seat R x) μ = 0 := h.raw_zero R _ hm

theorem seat_fixed (R : ℕ) (x : Space) (d : X) : spatial d (h.seat R x) = h.seat R x := by
  apply incl.injective
  apply lp.ext
  funext μ
  rw [spatial_apply,space_entry]
  by_cases hμ : μ ∈ range (E R)
  · obtain ⟨ν,rfl⟩ := hμ
    rw [h.charge,show angle 0 d = 0 by simp [angle],Particles.phase_zero,one_mul]
  rw [h.seat_zero R x hμ,mul_zero]

theorem seat_neutral (R : ℕ) (x : Space) : toAmbient (h.seat R x) ∈ neutral :=
  (ambient_neutral_iff _).mpr (h.seat_fixed R x)

def physical (R : ℕ) : Space →ₗᵢ[ℂ] ↥neutral where
  toFun x := ⟨toAmbient (h.seat R x),h.seat_neutral R x⟩
  map_add' x y := Subtype.ext (map_add (toAmbient.comp (h.seat R)) x y)
  map_smul' c x := Subtype.ext (map_smul (toAmbient.comp (h.seat R)) c x)
  norm_map' x := (toAmbient.comp (h.seat R)).norm_map x

theorem physical_val (R : ℕ) (x : Space) : (h.physical R x).val = toAmbient (h.seat R x) := rfl

theorem seat_below (R : ℕ) (x : Space) (N : ℕ) :
    Particles.Below (N+E.extra R) (incl (h.seat R x)) ↔ Particles.Below N (incl x) := by
  constructor
  · intro hx μ hm
    rw [← h.seat_coeff R x μ]
    exact hx _ (by rw [h.count]; omega)
  · intro hx μ hm
    by_cases hμ : μ ∈ range (E R)
    · obtain ⟨ν,rfl⟩ := hμ
      rw [h.seat_coeff]
      rw [h.count] at hm
      exact hx _ (by omega)
    exact h.seat_zero R x hμ

theorem seat_core (R : ℕ) (x : Space) : h.seat R x ∈ core ↔ x ∈ core := by
  constructor
  · rintro ⟨N,hN⟩
    exact ⟨N,(h.seat_below R x N).mp fun μ hm => hN μ (by omega)⟩
  · rintro ⟨N,hN⟩
    exact ⟨N+E.extra R,(h.seat_below R x N).mpr hN⟩

def onCore (R : ℕ) : Core →ₗᵢ[ℂ] Core where
  toFun x := ⟨h.seat R (embed x),(h.seat_core R _).mpr x.property⟩
  map_add' x y := embed.injective (map_add (h.seat R) (embed x) (embed y))
  map_smul' c x := embed.injective (map_smul (h.seat R) c (embed x))
  norm_map' x := (h.seat R).norm_map (embed x)

theorem onCore_val (R : ℕ) (x : Core) :
    embed (h.onCore R x) = h.seat R (embed x) := rfl

theorem ground_coeff (R : ℕ) (μ : Occ) :
    incl (h.seat R (embed ground)) μ = if μ = E R 0 then 1 else 0 := by
  by_cases hμ : μ ∈ range (E R)
  · obtain ⟨ν,rfl⟩ := hμ
    rw [h.seat_coeff]
    simp only [(h.inj R).eq_iff]
    exact Particles.ket_coeff 0 ν
  rw [h.seat_zero R _ hμ,if_neg (fun e => hμ ⟨0,e.symm⟩)]

#print axioms seat_coeff
#print axioms seat_neutral
#print axioms physical_val
#print axioms seat_below
#print axioms seat_core
#print axioms onCore_val
#print axioms ground_coeff
end Reserve
end ADM.Slice.Tidal.Fock.Lift
