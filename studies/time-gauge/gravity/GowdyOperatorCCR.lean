import GowdyOperatorOrdering
import GowdyWeyl

/-!
# Genuine canonical endomorphisms on the dense packet space
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Renorm Packet
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

def packets : Submodule ℂ H where
  carrier := Set.range Packet.read
  zero_mem' := ⟨.scale 0 ground,by rw [read_scale,zero_smul]⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨.add f g,read_add f g⟩
  smul_mem' := by
    rintro c _ ⟨f,rfl⟩
    exact ⟨.scale c f,read_scale c f⟩

def reading (f : Packet) : packets := ⟨f.read,⟨f,rfl⟩⟩

theorem packets_dense : Dense (packets : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply eq_top_iff.mpr
  have h := vacuum_total
  unfold Weyl.Total at h
  rw [←h]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  exact ⟨.atom z.1 z.2,read_atom z.1 z.2⟩

theorem readable (x : packets) : ∃ f : Packet, f.read = x.val := x.property

def realize (op : Packet → Packet)
    (hc : ∀ {f g : Packet}, f.read = g.read → (op f).read = (op g).read)
    (ha : ∀ f g, (op (.add f g)).read = (op f).read + (op g).read)
    (hs : ∀ c f, (op (.scale c f)).read = c • (op f).read) :
    Module.End ℂ packets where
  toFun x := reading (op (readable x).choose)
  map_add' x y := by
    apply Subtype.ext
    change (op (readable (x+y)).choose).read =
      (op (readable x).choose).read + (op (readable y).choose).read
    rw [←ha]
    apply hc
    rw [read_add,(readable _).choose_spec,(readable _).choose_spec,(readable _).choose_spec]
    rfl
  map_smul' c x := by
    apply Subtype.ext
    change (op (readable (c • x)).choose).read = c • (op (readable x).choose).read
    rw [←hs]
    apply hc
    rw [read_scale,(readable _).choose_spec,(readable _).choose_spec]
    rfl

def Qop := realize Q (@Q_congr) Q_add Q_scale

def Pop := realize P (@P_congr)
  (fun f g => by simp only [P,D,read_scale,read_add,smul_add])
  (fun c f => by simp only [P,D,read_scale]; exact smul_comm _ _ _)

theorem Qop_apply (f : Packet) : Qop (reading f) = reading f.Q :=
  Subtype.ext (Q_congr (g := f) (readable (reading f)).choose_spec)

theorem Pop_apply (f : Packet) : Pop (reading f) = reading f.P :=
  Subtype.ext (P_congr (g := f) (readable (reading f)).choose_spec)

theorem read_surjective : Function.Surjective reading := fun x =>
  ⟨(readable x).choose,Subtype.ext (readable x).choose_spec⟩

theorem canonical_commutator : Qop * Pop - Pop * Qop = Complex.I • (1 : Module.End ℂ packets) := by
  apply LinearMap.ext
  intro x
  obtain ⟨f,rfl⟩ := read_surjective x
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,Qop_apply,Pop_apply,
    Qop_apply,Pop_apply]
  exact Subtype.ext (ccr f)

theorem Qop_symmetric (x y : packets) : ⟪x,Qop y⟫_ℂ = ⟪Qop x,y⟫_ℂ := by
  obtain ⟨f,rfl⟩ := read_surjective x
  obtain ⟨g,rfl⟩ := read_surjective y
  rw [Qop_apply,Qop_apply]
  exact Q_symmetric f g

theorem Pop_symmetric (x y : packets) : ⟪x,Pop y⟫_ℂ = ⟪Pop x,y⟫_ℂ := by
  obtain ⟨f,rfl⟩ := read_surjective x
  obtain ⟨g,rfl⟩ := read_surjective y
  rw [Pop_apply,Pop_apply]
  exact P_symmetric f g

theorem ordered_read (F : Form) (f : Packet) :
    (ordered F Qop Pop (reading f)).val = Packet.energy F f := by
  simp only [ordered,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,
    Qop_apply,Pop_apply,Submodule.coe_add,Submodule.coe_smul_of_tower,Packet.energy_action]
  simp only [Complex.coe_smul]
  rfl

#print axioms packets_dense
#print axioms Qop_apply
#print axioms Pop_apply
#print axioms canonical_commutator
#print axioms Qop_symmetric
#print axioms Pop_symmetric
#print axioms ordered_read
end ADM.Gowdy.Operator
