import SliceWeylLiftMap

/-! # The relative group is actual free evolution with a common phase removed -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Lift
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open Scalar (omega)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 370000

open Quantum.AntiWick.Infinite (neutral)

open Particles (rot rot_apply turn)
open ContinuousLinearMap

def move (ω : Occ → ℝ) (t : ℝ) : Pair.Op Space :=
  ((rot (fun μ => -(ω μ * t))).toContinuousLinearMap ∘L incl.toContinuousLinearMap).codRestrict
    radiative (fun v => rotation_mem _ v.property)

theorem move_apply (ω : Occ → ℝ) (t : ℝ) (v : Space) :
    incl (move ω t v) = rot (fun μ => -(ω μ * t)) (incl v) := rfl

theorem move_entry (ω : Occ → ℝ) (t : ℝ) (v : Space) (μ : Occ) :
    incl (move ω t v) μ = phase (-(ω μ * t)) * incl v μ := rfl

theorem move_total (t : ℝ) : move total t = flow t := rfl

theorem move_joint :
    Continuous (fun p : ((Occ → ℝ) × ℝ) × Space => move p.1.1 p.1.2 p.2) := by
  let φ := fun (p : (Occ → ℝ) × ℝ) (μ : Occ) => -(p.1 μ * p.2)
  have h : Continuous (fun p : ((Occ → ℝ) × ℝ) × H => rot (φ p.1) p.2) :=
    Particles.jointly (U:=fun p => rot (φ p)) (Particles.rot_continuous φ
      (fun μ => (((continuous_apply μ).comp continuous_fst).mul continuous_snd).neg))
  have hi : Continuous (fun p : ((Occ → ℝ) × ℝ) × Space => (p.1,incl p.2)) :=
    continuous_fst.prodMk (incl.continuous.comp continuous_snd)
  exact (h.comp hi).subtype_mk (fun p => (move p.1.1 p.1.2 p.2).property)

theorem move_law (ω : Occ → ℝ) : GroupLaw (move ω) where
  joint := by
    have h : Continuous (fun p : ℝ × Space => ((ω,p.1),p.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    rw [show (fun p : ℝ × Space => move ω p.1 p.2) =
      (fun p : ((Occ → ℝ) × ℝ) × Space => move p.1.1 p.1.2 p.2) ∘
      (fun p : ℝ × Space => ((ω,p.1),p.2)) from rfl]
    exact move_joint.comp h
  zero := by
    apply ContinuousLinearMap.ext
    intro x
    apply incl.injective
    apply lp.ext
    funext μ
    rw [move_entry,one_apply,mul_zero,neg_zero,Particles.phase_zero,one_mul]
  add t s := by
    apply ContinuousLinearMap.ext
    intro v
    apply incl.injective
    apply lp.ext
    funext μ
    rw [mul_apply,move_entry,move_entry,move_entry,mul_add,neg_add,phase_add,mul_assoc]
  inner t x y := (rot (fun μ => -(ω μ * t))).inner_map_map (incl x) (incl y)

theorem move_below (ω : Occ → ℝ) (t : ℝ) {v : Space} {N : ℕ}
    (hv : Particles.Below N (incl v)) : Particles.Below N (incl (move ω t v)) := by
  intro μ hm
  rw [move_entry,hv _ hm,mul_zero]

theorem move_norm (ω : Occ → ℝ) (t : ℝ) (v : Space) : ‖move ω t v‖ = ‖v‖ :=
  (rot (fun μ => -(ω μ * t))).norm_map (incl v)

def coreMove (ω : Occ → ℝ) (t : ℝ) : Core →ₗᵢ[ℂ] Core where
  toFun x := ⟨move ω t (embed x),(turn (fun μ => -(ω μ * t)) (vector x)).property⟩
  map_add' x y := embed.injective (map_add (move ω t) (embed x) (embed y))
  map_smul' c x := embed.injective (map_smul (move ω t) c (embed x))
  norm_map' x := move_norm ω t (embed x)

theorem coreMove_val (ω : Occ → ℝ) (t : ℝ) (v : Core) :
    embed (coreMove ω t v) = move ω t (embed v) := rfl

def dynamics (E : ℕ → Occ → Occ) (R : ℕ) : ℝ → Pair.Op Space := move (relative E R)

theorem dynamics_law (E : ℕ → Occ → Occ) (R : ℕ) : GroupLaw (dynamics E R) :=
  move_law _

theorem dynamics_entry (E : ℕ → Occ → Occ) (R : ℕ) (t : ℝ) (x : Space) (μ : Occ) :
    incl (dynamics E R t x) μ = phase (-((total (E R μ) - 6*(R:ℝ)) * t)) * incl x μ := rfl

theorem ground_phase (E : ℕ → Occ → Occ) (R : ℕ) (t : ℝ) :
    dynamics E R t (embed ground) = phase (-(relative E R 0 * t)) • embed ground := by
  apply incl.injective
  apply lp.ext
  funext μ
  rw [dynamics,move_entry,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  change phase _ * Particles.j (Particles.ket 0) μ = _ * Particles.j (Particles.ket 0) μ
  rw [Particles.ket_coeff]
  split
  · subst μ; rfl
  · rw [mul_zero,mul_zero]

theorem ground_fixed {E : ℕ → Occ → Occ} {R : ℕ} (h0 : total (E R 0) = 6*(R:ℝ)) (t : ℝ) :
    dynamics E R t (embed ground) = embed ground := by
  rw [ground_phase,relative,h0,sub_self,zero_mul,neg_zero,Particles.phase_zero,one_smul]

namespace Reserve
variable {E : ℕ → Occ → Occ} (h : Reserve E)

theorem intertwine (R : ℕ) (t : ℝ) (x : Space) :
    h.seat R (dynamics E R t x) = phase (6*(R:ℝ)*t) • flow t (h.seat R x) := by
  apply incl.injective
  apply lp.ext
  funext μ
  rw [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,flow_apply,evolution_coeff]
  by_cases hm : μ ∈ range (E R)
  · obtain ⟨ν,rfl⟩ := hm
    rw [h.seat_coeff,h.seat_coeff,dynamics_entry,
      show -((total (E R ν) - 6*(R:ℝ)) * t) = 6*(R:ℝ)*t + -(total (E R ν)*t) by ring,
      phase_add,mul_assoc]
  rw [h.seat_zero _ _ hm,h.seat_zero _ _ hm,mul_zero,mul_zero]

theorem physical_flow (R : ℕ) (t : ℝ) (x : Space) :
    (h.physical R (dynamics E R t x)).val =
      phase (6*(R:ℝ)*t) • toAmbient (flow t (h.seat R x)) := by
  rw [h.physical_val,h.intertwine,map_smul]

theorem core_intertwine (R : ℕ) (t : ℝ) (x : Core) :
    h.onCore R (coreMove (relative E R) t x) =
      phase (6*(R:ℝ)*t) • coreMove total t (h.onCore R x) := by
  apply embed.injective
  rw [map_smul,coreMove_val,h.onCore_val,h.onCore_val,coreMove_val,move_total]
  exact h.intertwine R t (embed x)

end Reserve

#print axioms move_joint
#print axioms dynamics_law
#print axioms ground_phase
#print axioms Reserve.intertwine
#print axioms Reserve.physical_flow
#print axioms Reserve.core_intertwine
end ADM.Slice.Tidal.Fock.Lift
