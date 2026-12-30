import TwoImage

/-! # Transport of each ingredient independently of the normal sum -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open Half (generator halfU subleading Low)
set_option synthInstance.maxHeartbeats 245000
set_option maxHeartbeats 1050000

theorem generator_step (v : Interaction) (f : R) :
    atom (generator v f) = atom (halfU v 0 f) - atom (halfU (.const 0) 0 f) := by
  have h : generator (Half.effective v 0) f = generator v f := by
    simp [generator,Half.effective,Interaction.plus,Interaction.const,constR]
  rw [Half.split_halfU v,h,atom_add]
  change _ = atom (subleading f) + _ - atom (subleading f)
  rw [add_sub_cancel_left]

theorem generator_shift (v : Interaction) (X : Vec R) (f : R) :
    D X (atom (generator v f)) =
      Complex.I • atom (generator v (HalfFock.transport X f)) := by
  rw [generator_step,map_sub,Half.shift_potential,Half.shift_potential,
    generator_step v (HalfFock.transport X f),smul_sub]

theorem same_atom {a b : L} (e : ofLabel a = ofLabel b) : atom a = atom b := by
  apply Subtype.ext
  funext z
  rw [atom_apply,← ofLabel_eval,e,atom_apply,ofLabel_eval]

variable {u : Interaction} (r : Independent u) (c : ℝ) (X : Vec R) {a : L}

theorem shift_low (ha : Low a) : Image r c (D X (atom a)) 0 := by
  rw [D_atom]
  have q := (Image.lower r c (Half.low_tangent X ha)).scale (-Complex.I)
  rwa [smul_zero] at q

theorem shift_geo {f : R} (e : ofLabel a = ofLabel (generator bare f)) :
    Image r c (D X (atom a)) (HalfFock.D X (HalfFock.field f)) := by
  rw [same_atom e,generator_shift,HalfFock.D_field]
  exact (Image.geo r c rfl).scale _

theorem shift_mat {f : R} (e : ofLabel a = ofLabel (generator u f)) :
    Image r c (D X (atom a)) (HalfFock.D X ((c:ℂ) • HalfFock.field f)) := by
  rw [same_atom e,generator_shift,map_smul,HalfFock.D_field,smul_comm (c:ℂ)]
  exact (Image.mat r c rfl).scale _

theorem shift_label (ha : Admits u a) :
    ∃ x, Image r c (atom a) x ∧ Image r c (D X (atom a)) (HalfFock.D X x) := by
  rcases ha with (hl | ⟨f,e⟩) | (hl | ⟨f,e⟩)
  · exact ⟨0,Image.lower r c hl,by rw [map_zero]; exact shift_low r c X hl⟩
  · exact ⟨_,Image.geo r c e,shift_geo r c X e⟩
  · exact ⟨0,Image.lower r c hl,by rw [map_zero]; exact shift_low r c X hl⟩
  · exact ⟨_,Image.mat r c e,shift_mat r c X e⟩

#print axioms generator_step
#print axioms generator_shift
#print axioms shift_low
#print axioms shift_label
end ADM.Quantum.Two
