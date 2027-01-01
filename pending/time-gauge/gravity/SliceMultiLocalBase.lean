import SliceMultiTransportCommute

/-! # Surface dependence of a pointwise commuting extension -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Multi
open Pair Sample
open Sample.Binary (weights site)
variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : ι → Frame} {i₀ : ι} {P : ι → Op E} {h : ℝ} {A R : Surface}
  {S : Finset X} {N M : X → ℝ} {B C : X → X}
  {Ω : Module.End ℂ ↥(domain (chart F i₀) S E)} {L : Op E}

/-- May have arbitrary dependence on the surface. Only dependence on the
section through its value at that surface is required, on one component. -/
def ByValue (f : Frame) (S : Finset X) (A : Surface)
    (Ω : Module.End ℂ ↥(domain f S E)) : Prop :=
  ∀ R, Connected f S A R → ∀ Φ Ψ : ↥(domain f S E), Φ.val R = Ψ.val R → (Ω Φ).val R = (Ω Ψ).val R

def Initial (f : Frame) (S : Finset X) (A : Surface)
    (Ω : Module.End ℂ ↥(domain f S E)) (L : Op E) : Prop :=
  ∀ v : E, (Ω ⟨fun _ => v,Test.const f S v⟩).val A = L v

def Intertwines (F : ι → Frame) (i₀ : ι) (P : ι → Op E) (h : ℝ)
    (Ω : Module.End ℂ ↥(domain (chart F i₀) S E)) : Prop :=
  ∀ {N : X → ℝ} {B : X → X} (hn : Regular S ℝ N) (hb : Regular S X B),
    Commute Ω (gen F i₀ P h hn hb)

theorem Intertwines.maps (ho : Intertwines F i₀ P h Ω)
    {Φ} (hs : Solution F i₀ P h Φ) : Solution F i₀ P h (Ω Φ) := by
  intro N B hn hb
  have he := LinearMap.congr_fun (ho hn hb).symm.eq Φ
  rw [Module.End.mul_apply,Module.End.mul_apply,hs hn hb,map_zero] at he
  exact he

theorem Intertwines.rigid [DecidableEq ι] (ho : Intertwines F i₀ P h Ω)
    (hh : h ≠ 0) (hp : ∀ i j, P i * P j = if i = j then P i else 0) (ht : ∑ i, P i = 1)
    (hb : ByValue (chart F i₀) S A Ω) (hl : Initial (chart F i₀) S A Ω L)
    (hr : Connected (chart F i₀) S A R) (Φ : ↥(domain (chart F i₀) S E)) :
    (Ω Φ).val R = L (Φ.val R) := by
  let Ψ : ↥(domain (chart F i₀) S E) := ⟨fun _ => Φ.val R,Test.const _ _ _⟩
  have hs : Solution F i₀ P h (Ω Ψ) := ho.maps (Solution.constant _ _ _ _ _ _)
  exact (hb R hr Φ Ψ rfl).trans ((hs.connected hh hp ht hr).symm.trans (hl (Φ.val R)))
#print axioms Intertwines.maps
#print axioms Intertwines.rigid

end Multi

end ADM.Slice
