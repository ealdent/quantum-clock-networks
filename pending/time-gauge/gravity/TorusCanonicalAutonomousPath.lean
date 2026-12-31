import TorusCanonicalAutonomousFidelity
/-! # Routes using only the installed instructions -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι κ : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)]
    {m : Program A κ} {V : Pathway A} {idx : ℕ → ι}

def Adjacent (m : Program A κ) (i j : ι) : Prop :=
  i = j ∨ ∃ e, (m.link e).src = i ∧ (m.link e).dst = j

def Route (m : Program A κ) (idx : ℕ → ι) : Prop :=
  idx 0 = m.root ∧ ∀ j, Adjacent m (idx j) (idx (j+1))

/-- No gate synthesized using forecast amplitudes is allowed. A legal
transition is exactly an installed gate or an idle step. -/
def Local (m : Program A κ) {i j : ι} (W : Bank (A i) →ₗᵢ[ℂ] Bank (A j)) : Prop :=
  (i = j ∧ HEq W (LinearIsometry.id (R:=ℂ) (E:=Bank (A i)))) ∨
    ∃ e, (m.link e).src = i ∧ (m.link e).dst = j ∧ HEq W (m.link e).gate

omit [Fintype ι] in
theorem Adjacent.available {i j : ι} (h : Adjacent m i j) :
    ∃ W : Bank (A i) →ₗᵢ[ℂ] Bank (A j), Local m W := by
  rcases h with rfl|⟨e,rfl,rfl⟩
  · exact ⟨LinearIsometry.id,Or.inl ⟨rfl,HEq.rfl⟩⟩
  · exact ⟨(m.link e).gate,Or.inr ⟨e,rfl,rfl,HEq.rfl⟩⟩

def Adjacent.choose {i j : ι} (h : Adjacent m i j) : Bank (A i) →ₗᵢ[ℂ] Bank (A j) :=
  Classical.choose h.available

omit [Fintype ι] in
theorem Adjacent.local_gate {i j : ι} (h : Adjacent m i j) : Local m h.choose :=
  Classical.choose_spec h.available

omit [Fintype ι] in
theorem Local.implements (hv : Solves m V) {i j : ι} {W : Bank (A i) →ₗᵢ[ℂ] Bank (A j)}
    (hw : Local m W) (x : System) : V j x = W (V i x) := by
  rcases hw with ⟨rfl,hw⟩|⟨e,rfl,rfl,hw⟩
  · rw [eq_of_heq hw]
    rfl
  · rw [eq_of_heq hw]
    exact hv.next e x

#print axioms Adjacent.available
#print axioms Adjacent.local_gate
#print axioms Local.implements

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
