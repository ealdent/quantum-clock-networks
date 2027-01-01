import HalfStationaryKinetic

/-! # The zero-Λ normal operator and the stationary scalar quotient -/
noncomputable section
namespace ADM.Quantum.Stationary
open TorusSpace Wheeler HJ Weight
open Half (generator Low halfK halfH halfU subleading shiftBy)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

variable (u : Interaction) (r : Critical u) (N M : R)

def kinetic {u : Interaction} (N : R) (p : Test u) : Test u :=
  ⟨halfK N p.val,(lowering u).kinetic_mem N p⟩

theorem split_potential : atom (halfU u 0 N) = atom (subleading N) + atom (generator u N) := by
  have h : generator (Half.effective u 0) N = generator u N := by
    simp [generator,Half.effective,Interaction.plus,Interaction.const,constR]
  rw [Half.split_halfU,h,atom_add]

theorem normal_value (p : Test u) : halfH u 0 N p.val =
    (kinetic N p + (Weight.insert (low u (Half.subleading_low N)) p +
      Weight.insert (energy u N) p)).val := by
  rw [Half.halfH_base,LinearMap.add_apply,← waveMul_atom,split_potential]
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_add,Pi.add_apply,waveMul_apply,insert_val,mult_apply,
    atom_apply,kinetic,add_mul]

theorem normal_mem (p : Wave) (hp : p ∈ domain (Admits u)) :
    halfH u 0 N p ∈ domain (Admits u) := by
  rw [normal_value u N ⟨p,hp⟩]
  exact Subtype.property _

def normalOp (N : R) : Module.End ℂ (Test u) :=
  (halfH u 0 N).restrict (p := domain (Admits u)) (normal_mem u N)

theorem split_normal (p : Test u) : normalOp u N p =
    kinetic N p + (Weight.insert (low u (Half.subleading_low N)) p +
      Weight.insert (energy u N) p) := Subtype.ext (normal_value u N p)

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def Normal {u : Interaction} (J : Test u →ₗ[ℂ] E) : Prop :=
  ∀ N p, J (normalOp u N p) = 0

def EnergyNull {u : Interaction} (J : Test u →ₗ[ℂ] E) : Prop :=
  ∀ N p, J (Weight.insert (energy u N) p) = 0

theorem visible {J : Test u →ₗ[ℂ] E} (hd : Drops J) (p : Test u) :
    J (normalOp u N p) = J (Weight.insert (energy u N) p) := by
  obtain ⟨x,e,hx⟩ := (lowering u).kinetic_silent N p J hd
  have e' : kinetic N p = x := Subtype.ext e.symm
  rw [split_normal,e',map_add,hx,zero_add,map_add,hd (Half.subleading_low N),zero_add]

theorem balance_iff {J : Test u →ₗ[ℂ] E} (hd : Drops J) : Normal J ↔ EnergyNull J := by
  simp only [Normal,EnergyNull,visible u _ hd]

theorem EnergyNull.after {u : Interaction} {J : Test u →ₗ[ℂ] E} (h : EnergyNull J)
    {a : L} (ha : Admits u a) : EnergyNull (J.comp (Weight.insert ha)) := by
  intro N q
  rw [LinearMap.comp_apply,insert_comm]
  exact h N _

theorem surface_drops : Drops (surface u r) := fun {_} => surface_low u r

theorem normal_zero (p : Test u) : surface u r (normalOp u N p) = 0 := by
  rw [visible u _ (surface_drops u r),surface_energy _ _ (energy u N) rfl]

theorem same_insert {a b : L} (ha : Admits u a) (hb : Admits u b) (e : ofLabel a = ofLabel b)
    (p : Test u) : Weight.insert ha p = Weight.insert hb p := by
  apply Subtype.ext
  rw [insert_val,insert_val,← waveMul_atom,← waveMul_atom,Two.same_atom e]

theorem normal_form (p : Test u) : ∀ (J : Test u →ₗ[ℂ] E), Drops J → EnergyNull J →
    J p = J (scalarSection u (surface u r p)) := by
  refine Weight.induction (fun q => ∀ (J : Test u →ₗ[ℂ] E), Drops J → EnergyNull J →
    J q = J (scalarSection u (surface u r q))) ?_ ?_ ?_ ?_ p
  · intro J _ _
    rw [surface_start,scalar_one]
  · intro x y hx hy J h k
    rw [map_add,map_add,map_add,map_add,hx J h k,hy J h k]
  · intro d x hx J h k
    rw [map_smul,map_smul,map_smul,map_smul,hx J h k]
  · intro a ha x hx J h k
    rcases ha with (hl | ⟨f,e⟩) | (hl | ⟨f,e⟩)
    · rw [surface_low u r hl,h hl,map_zero,map_zero]
    · rw [same_insert u _ (clock u f) e,surface_clock u r (clock u f) rfl,scalar_field]
      exact hx _ (h.after _) (k.after _)
    · rw [surface_low u r hl,h hl,map_zero,map_zero]
    · rw [same_insert u _ (energy u f) e,surface_energy u r (energy u f) rfl,k f,map_zero,map_zero]

theorem normal_iff {J : Test u →ₗ[ℂ] E} (hd : Drops J) :
    Normal J ↔ ∀ p, J p = J (scalarSection u (surface u r p)) := by
  refine ⟨fun hn p => normal_form u r p J hd ((balance_iff u hd).mp hn),?_⟩
  intro h f q
  rw [h,normal_zero,map_zero,map_zero]

theorem normal_factor {J : Test u →ₗ[ℂ] E} (hd : Drops J) (hn : Normal J) :
    (J.comp (scalarSection u)).comp (surface u r) = J :=
  LinearMap.ext fun p => ((normal_iff u r hd).mp hn p).symm

#print axioms split_normal
#print axioms visible
#print axioms normal_zero
#print axioms normal_iff
#print axioms normal_factor
end ADM.Quantum.Stationary
