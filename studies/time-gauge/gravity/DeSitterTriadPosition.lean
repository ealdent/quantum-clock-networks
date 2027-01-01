import DeSitterTriadDerivative

/-! # Cosine and sine positions as operators with a strong Weyl derivative domain -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Triad
variable (e : Catalog) (c t : ℝ) (i : ℕ) (b : Side)

/-- The Weyl modulation for the raw position in this oscillator. -/
def modulationAt (h : ℝ) : Op :=
  Physical.Local i (b.pick 0 (h * modulation c (k e i) t 1 0))

theorem modulation_zero (x : Space) : modulationAt e c t i b 0 x = x := by
  have he : Weyl.W₂ (b.pick 0 0) = LinearIsometryEquiv.refl ℂ Weyl.H₂ := by
    apply LinearIsometryEquiv.ext
    intro y
    refine Weyl.ket₂_induction y
      (P := fun y => Weyl.W₂ (b.pick 0 0) y = LinearIsometryEquiv.refl ℂ Weyl.H₂ y)
      (isClosed_eq (Weyl.W₂ _).continuous (LinearIsometryEquiv.refl ℂ Weyl.H₂).continuous)
      ?_ (by simp) ?_ ?_
    · intro u v
      cases b <;> simp [Side.pick,Weyl.W₂,Weyl.pair_ket₂,Weyl.W_zero]
    · intro u v hu hv
      rw [map_add,map_add,hu,hv]
    · intro a u hu
      rw [map_smul,map_smul,hu]
  rw [modulationAt,zero_mul,Physical.Local,he,Product.site_refl]

def graph : Submodule ℂ (Space × Space) where
  carrier := {z | HasDerivAt (fun h => modulationAt e c t i b h z.1) (Complex.I • z.2) 0}
  zero_mem' := by
    simp only [Set.mem_setOf_eq,Prod.fst_zero,Prod.snd_zero,map_zero,smul_zero]
    exact hasDerivAt_const _ _
  add_mem' {x y} hx hy := by
    simp only [Set.mem_setOf_eq,Prod.fst_add,Prod.snd_add,map_add,smul_add] at hx hy ⊢
    exact hx.add hy
  smul_mem' a x hx := by
    simp only [Set.mem_setOf_eq,Prod.smul_fst,Prod.smul_snd,map_smul] at hx ⊢
    rw [smul_comm Complex.I a]
    exact hx.const_smul a

theorem graph_zero (y : Space) (h : (0,y) ∈ graph e c t i b) : y = 0 := by
  change HasDerivAt (fun h => modulationAt e c t i b h 0) (Complex.I • y) 0 at h
  simp only [map_zero] at h
  exact (smul_eq_zero.mp (h.unique (hasDerivAt_const _ _))).resolve_left Complex.I_ne_zero

def position := (graph e c t i b).toLinearPMap

theorem position_graph : (position e c t i b).graph = graph e c t i b :=
  (graph e c t i b).toLinearPMap_graph_eq (by
    rintro ⟨x,y⟩ h rfl
    exact graph_zero e c t i b y h)

theorem position_iff (x y : Space) :
    (x,y) ∈ (position e c t i b).graph ↔
      HasDerivAt (fun h => modulationAt e c t i b h x) (Complex.I • y) 0 := by
  rw [position_graph]
  rfl

theorem position_symmetric {x y x' y' : Space} (hx : (x,x') ∈ (position e c t i b).graph)
    (hy : (y,y') ∈ (position e c t i b).graph) : ⟪x',y⟫_ℂ = ⟪x,y'⟫_ℂ := by
  rw [position_iff] at hx hy
  have hd := hx.inner ℂ hy
  simp only [LinearIsometryEquiv.inner_map_map,modulation_zero] at hd
  have he := hd.unique (hasDerivAt_const _ _)
  rw [inner_smul_right,inner_smul_left,Complex.conj_I] at he
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination -he

#print axioms modulation_zero
#print axioms position_graph
#print axioms position_iff
#print axioms position_symmetric
end Triad

end ADM.Quantum.HJ.Flow.DeSitter.Torus
