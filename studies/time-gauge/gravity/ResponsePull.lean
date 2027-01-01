import RetardedProperScale

/-! # Endpoint rescaling acts on the full algebra of smooth local expressions -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

/-- The pullback of any permitted density is again a permitted density.
Strict positivity is checked at the new configuration. -/
theorem form_subst (U : Q → Q) (hc : ∀ j, ∃ b : L, ∀ z, region.read z b = (U z).val j)
    (a : L) : ∃ b : L, ∀ z, region.read z b = region.read (U z) a := by
  suffices e : ∀ f : Density J, (∀ z, Density.Valid (U z).val f) →
      ∃ b : L, ∀ z, region.read z b = Density.atField (U z).val f by
    simpa only [Region.expr_eval] using e (region.expr a) fun z => region.valid_expr a (U z)
  intro f
  induction f with
  | coeff c => exact fun _ => ⟨region.constant c,fun z => region.read_const z c⟩
  | coord j => exact fun _ => hc j
  | plus f g ih jh =>
    intro h
    obtain ⟨a,ha⟩ := ih fun z => (h z).1
    obtain ⟨b,hb⟩ := jh fun z => (h z).2
    exact ⟨a+b,fun z => by rw [map_add,ha,hb,Density.atField]⟩
  | times f g ih jh =>
    intro h
    obtain ⟨a,ha⟩ := ih fun z => (h z).1
    obtain ⟨b,hb⟩ := jh fun z => (h z).2
    exact ⟨a*b,fun z => by rw [map_mul,ha,hb,Density.atField]⟩
  | spatial i f ih =>
    intro h
    obtain ⟨a,ha⟩ := ih h
    exact ⟨region.diff i a,fun z => by rw [Region.read_diff,ha,Density.atField]⟩
  | invSqrt f ih =>
    intro h
    obtain ⟨a,ha⟩ := ih fun z => (h z).1
    have hp : ∀ z x, 0 < eval x (region.read z a) := fun z x => by
      rw [ha]
      exact (h z).2 x
    exact ⟨region.invRoot a hp,fun z => by rw [Region.read_root,ha,Density.atField]⟩

theorem pull_exists (t : ℝ) (a : L) :
    ∃ b : L, ∀ z, region.read z b = region.read (path z t) a := by
  apply form_subst (fun z => path z t) _ a
  rintro (_|⟨i,j⟩)
  · exact ⟨Real.exp (-t) • scalar, fun z => by rw [map_smul,read_scalar]; rfl⟩
  · exact ⟨Real.exp (4/3*t) • metric.q i j, fun z => by rw [map_smul,read_q]; rfl⟩

def pull (t : ℝ) (a : L) : L := (pull_exists t a).choose

theorem pull_read (t : ℝ) (a : L) (z : Q) :
    region.read z (pull t a) = region.read (path z t) a := (pull_exists t a).choose_spec z

theorem pull_value (t : ℝ) (a : L) (z : Q) :
    region.calculus.value z (pull t a) = region.calculus.value (path z t) a :=
  congrArg avg (pull_read t a z)

def labels (t : ℝ) : Poly L → Poly L
  | .atom a => .atom (pull t a)
  | .lit c => .lit c
  | .mul f g => .mul (labels t f) (labels t g)
  | .add f g => .add (labels t f) (labels t g)

theorem labels_ev (t : ℝ) (z : Q) (p : Poly L) :
    Poly.ev (region.calculus.value z) (labels t p) =
      Poly.ev (region.calculus.value (path z t)) p := by
  induction p <;> simp only [labels,Poly.ev,pull_value, *]

#print axioms form_subst
#print axioms pull_exists
#print axioms pull_read
#print axioms pull_value
#print axioms labels_ev

end ADM.Quantum.Response
