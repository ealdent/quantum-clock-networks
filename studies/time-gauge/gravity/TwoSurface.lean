import TwoCoordinates

/-! # Restriction to matter = c times geometry on half-density profiles -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open Half (generator Low)
open HalfFock (P polys)
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1150000

variable {u : Interaction} (r : Independent u) (c : ℝ) {a : L}

theorem slice_mem (p : Test u) : slice r c p ∈ polys := by
  refine Weight.induction (fun q => slice r c q ∈ polys) ?_ ?_ ?_ ?_ p
  · dsimp only
    rw [slice_start]
    exact polys.one_mem
  · intro x y hx hy
    rw [slice_add]
    exact polys.add_mem hx hy
  · intro z x hx
    rw [slice_scale]
    exact polys.smul_mem hx z
  · intro a ha p hp
    rcases ha with (hl | ⟨f,e⟩) | (hl | ⟨f,e⟩)
    · rw [slice_low r c hl]
      exact polys.zero_mem
    · rw [slice_geo r c _ e]
      exact polys.mul_mem (HalfFock.B_mem f) hp
    · rw [slice_low r c hl]
      exact polys.zero_mem
    · rw [slice_matter r c _ e]
      exact polys.smul_mem (polys.mul_mem (HalfFock.B_mem f) hp) _

def surface : Test u →ₗ[ℂ] P where
  toFun p := ⟨slice r c p,slice_mem r c p⟩
  map_add' _ _ := Subtype.ext (slice_add r c _ _)
  map_smul' _ _ := Subtype.ext (slice_scale r c _ _)

theorem surface_start : surface r c (start (Admits u)) = 1 := Subtype.ext (slice_start r c)

theorem surface_low (ha : Low a) (p : Test u) :
    surface r c (Weight.insert (low u ha) p) = 0 := Subtype.ext (slice_low r c ha p)

theorem surface_geo (ha : Admits u a) {f : R}
    (e : ofLabel a = ofLabel (generator bare f)) (p : Test u) :
    surface r c (Weight.insert ha p) = HalfFock.field f * surface r c p :=
  Subtype.ext (slice_geo r c ha e p)

theorem surface_matter (ha : Admits u a) {f : R}
    (e : ofLabel a = ofLabel (generator u f)) (p : Test u) :
    surface r c (Weight.insert ha p) = (c:ℂ) • (HalfFock.field f * surface r c p) :=
  Subtype.ext (slice_matter r c ha e p)

theorem surface_mul (p q : Test u) : surface r c (OrderTest.times p q) =
    surface r c p * surface r c q := by
  apply HalfFock.ext
  intro h
  exact evalAt_mul (allowed_eval r h (c • h)) p.property q.property

theorem surface_conj (p : Test u) :
    surface r c (OrderTest.adj p) = HalfFock.adj (surface r c p) := by
  apply HalfFock.ext
  intro h
  exact evalAt_conj (allowed_eval r h (c • h)) p.property

theorem surface_surj : Function.Surjective (surface r c) := by
  intro p
  induction p using HalfFock.polys_induction with
  | constant z =>
    refine ⟨z • start _,?_⟩
    rw [map_smul,surface_start,← HalfFock.lit_mul,mul_one]
  | add p q ih ik =>
    obtain ⟨x,rfl⟩ := ih
    obtain ⟨y,rfl⟩ := ik
    exact ⟨x+y,map_add _ _ _⟩
  | step f p ih =>
    obtain ⟨x,rfl⟩ := ih
    exact ⟨_,surface_geo r c (geometry u f) rfl x⟩

#print axioms surface_start
#print axioms surface_geo
#print axioms surface_matter
#print axioms surface_mul
#print axioms surface_conj
#print axioms surface_surj
end ADM.Quantum.Two
