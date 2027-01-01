import HalfNormal
import HalfFockDerivative
import HJProbe

/-! # The spatial constraints survive as infinitesimal half-density transport -/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight HJ.Oscillation
open HalfFock (P)
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1150000

variable {v : Interaction} {a : L} {u : Interaction} {Λ : ℝ}
  (s : Reference (effective u Λ))

theorem shift_step (X : Vec R) (a : L) (p : Wave) :
    D X (mult a p) = waveMul (D X (atom a)) p + mult a (D X p) := by
  have d := LinearMap.congr_fun (shift_mult (tangent X) a) seed
  change D X (mult a seed) - mult a (D X seed) = (-Complex.I) • mult _ seed at d
  rw [mult_seed,D_seed,map_zero,sub_zero,mult_seed] at d
  have e := LinearMap.congr_fun (shift_mult (tangent X) a) p
  change D X (mult a p) - mult a (D X p) = (-Complex.I) • mult _ p at e
  rw [sub_eq_iff_eq_add] at e
  rw [e,d,← waveMul_atom]
  congr 1
  apply Subtype.ext
  funext z
  simp only [waveMul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem low_tangent (X : Vec R) (ha : Low a) :
    Low ((tangent X).S a) := by
  obtain ⟨d,hd,e⟩ := ha
  refine ⟨d,hd,?_⟩
  simpa only [sub_zero] using e.direction (tangent X) 0
    (fun z => by rw [dilation_tangent_bracket,zero_smul])

theorem low_shift (r : Reference v) (X : Vec R) (ha : Low a) :
    Relates r (D X (atom a)) 0 := by
  have d := LinearMap.congr_fun (shift_mult (tangent X) a) seed
  change D X (mult a seed) - mult a (D X seed) = (-Complex.I) • mult _ seed at d
  rw [mult_seed,D_seed,map_zero,sub_zero,mult_seed] at d
  have e := (Relates.low r (low_tangent X ha)).scale (-Complex.I)
  rwa [← d,smul_zero] at e

theorem shift_potential (u : Interaction) (Λ : ℝ) (X : Vec R) (N : R) :
    D X (atom (halfU u Λ N)) =
      Complex.I • atom (halfU u Λ (HalfFock.transport X N)) := by
  have e := LinearMap.congr_fun (half_DH u Λ N X) seed
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    LinearMap.smul_apply,halfH_seed,D_seed,map_zero,sub_zero,halfH_seed] at e
  exact e

theorem high_shift (X : Vec R) {f : R}
    (h : ofLabel a = ofLabel (generator (effective u Λ) f)) :
    Relates s (D X (atom a)) (HalfFock.D X (HalfFock.field f)) := by
  have e : atom a = atom (generator (effective u Λ) f) := by
    apply Subtype.ext
    funext z
    rw [atom_apply,← ofLabel_eval,h,atom_apply,ofLabel_eval]
  have eq : atom a = atom (halfU u Λ f) - atom (subleading f) := by
    rw [e,split_halfU,atom_add,add_sub_cancel_left]
  rw [eq,map_sub,shift_potential,HalfFock.D_field]
  have d := ((potential_image s (HalfFock.transport X f)).scale Complex.I).sub
    (low_shift s X (subleading_low f))
  rwa [sub_zero] at d

theorem shift_image (X : Vec R) (ha : Allowed (effective u Λ) a) :
    ∃ x : P, Relates s (atom a) x ∧ Relates s (D X (atom a)) (HalfFock.D X x) := by
  rcases ha with hl | ⟨f,e⟩
  · exact ⟨0,Relates.low s hl,by rw [map_zero]; exact low_shift s X hl⟩
  · exact ⟨_,Relates.high s e,high_shift s X e⟩

theorem spatial_map (X : Vec R) : Descends s (D X) (HalfFock.D X) := by
  refine Weight.induction (fun p => Relates s (D X p.val) (HalfFock.D X (reduce s p))) ?_ ?_ ?_ ?_
  · change Relates s (D X seed) (HalfFock.D X (reduce s (start _)))
    rw [D_seed,reduce_unit,HalfFock.D_one]
    exact Relates.zero s
  · intro p q h k
    rw [Submodule.coe_add,map_add,map_add,map_add]
    exact h.add k
  · intro c p h
    rw [Submodule.coe_smul_of_tower,map_smul,map_smul,map_smul]
    exact h.scale c
  · intro a ha p hp
    obtain ⟨x,hx,hd⟩ := shift_image s X ha
    have e : reduce s (Weight.insert ha p) = x * reduce s p :=
      (hx.insert (Relates.refl s p)).eq (Weight.insert ha p).property
    rw [insert_val,shift_step,e,HalfFock.D_mul]
    exact (hd.mul (Relates.refl s p)).add (hx.insert hp)

#print axioms shift_step
#print axioms low_shift
#print axioms shift_potential
#print axioms high_shift
#print axioms spatial_map
end ADM.Quantum.Half
