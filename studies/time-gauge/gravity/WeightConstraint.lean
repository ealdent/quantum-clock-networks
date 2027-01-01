import WeightAnnihilation

/-! # Complex constraint maps, their common domain and dual solutions -/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 190000

variable {G : L → Prop} {r : L → ℝ}

def Silent (h : Consistent G r) (p : Wave) := ∃ hp : p ∈ domain G, evalAt h ⟨p,hp⟩ = 0

namespace Silent
variable {h : Consistent G r} {p q : Wave}

theorem mem (e : Silent h p) : p ∈ domain G := e.choose

theorem value (e : Silent h p) (hp : p ∈ domain G) : evalAt h ⟨p,hp⟩ = 0 := e.choose_spec

theorem add (e : Silent h p) (f : Silent h q) : Silent h (p+q) := by
  refine ⟨(domain G).add_mem e.mem f.mem,?_⟩
  change evalAt h (⟨p,e.mem⟩ + ⟨q,f.mem⟩) = 0
  rw [map_add,e.value,f.value,add_zero]

theorem smul (e : Silent h p) (c : ℂ) : Silent h (c • p) := by
  refine ⟨(domain G).smul_mem c e.mem,?_⟩
  change evalAt h (c • (⟨p,e.mem⟩ : domain G)) = 0
  rw [map_smul,e.value,smul_zero]

theorem of_wave (h : Consistent G r) {a b : Poly L}
    (ha : Vanish G r a) (hb : Vanish G r b) :
    Silent h (Domain.wave region.calculus.value a b) := by
  refine ⟨wave_mem ha.1 hb.1,?_⟩
  rw [evalAt_wave h ha.1 hb.1,ha.2,hb.2]
  simp

theorem of_mult (h : Consistent G r) {a : L} (ha : Killed G r a) (hp : p ∈ domain G) :
    Silent h (mult a p) := by
  refine ⟨mult_mem ha.1 hp,?_⟩
  rw [evalAt_mult h ha.1 hp,ha.2,Complex.ofReal_zero,zero_mul]

end Silent

namespace Stable
variable (h : Stable G r) {p : Wave}

theorem spatial (s : region.calculus.Shift) (hs : ∀ a, G a → Killed G r (s.S a))
    (hp : p ∈ domain G) : Silent h.consistent (Calculus.D s p) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := mem_domain.mp hp
  rw [Calculus.D_wave]
  exact (Silent.of_wave h.consistent (vanish_delta hs ha) (vanish_delta hs hb)).smul _

theorem tangent_silent (X : Vec R) (hp : p ∈ domain G) : Silent h.consistent (D X p) :=
  h.spatial _ (h.shift X) hp

theorem deform_silent (N M : R) (hp : p ∈ domain G) : Silent h.consistent (S N M p) :=
  h.spatial _ (h.metricShift N M) hp

theorem kinetic (N : R) (hp : p ∈ domain G) : Silent h.consistent (gravK N p) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := mem_domain.mp hp
  rw [gravK,Calculus.H_wave]
  exact Silent.of_wave h.consistent (h.vanish_free N ha) (h.vanish_free N hb)

theorem normal_silent (u : Interaction) (Λ : ℝ) (N : R) (hp : p ∈ domain G) :
    Silent h.consistent (H u Λ N p) := by
  obtain ⟨a,b,ha,hb,e⟩ := h.potential u Λ N
  rw [H_base,e,mult_add,LinearMap.add_apply,LinearMap.add_apply]
  exact (h.kinetic N hp).add ((Silent.of_mult h.consistent ha hp).add
    (Silent.of_mult h.consistent hb hp))

#print axioms spatial
#print axioms tangent_silent
#print axioms deform_silent
#print axioms kinetic
#print axioms normal_silent
end Stable
end ADM.Quantum.Weight
