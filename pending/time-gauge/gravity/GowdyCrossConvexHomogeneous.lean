import GowdyCrossConvexZero
import GowdyCrossGlobal

/-! # An interval of homogeneous slices forces global homogeneity

An open strip with no spatial gradients gives initial data invariant
under translation, including both velocities. Uniqueness of the
characteristic system propagates this symmetry in both time directions.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Convex
open Real Set Filter
open scoped Topology
set_option maxHeartbeats 1050000
set_option maxRecDepth 2500

def UniformAt (f : Field) (t : ℝ) : Prop := ∀ x, f (t,x) = f (t,0)
def Homogeneous (φ ψ : Field) : Prop :=
  ∀ t : ℝ, 0 < t → UniformAt φ t ∧ UniformAt ψ t

variable {φ ψ γ : Field} {s t : ℝ}

theorem uniform_iff (hφ : Regular φ) (ht : 0 < t) :
    UniformAt φ t ↔ ∀ x, dx φ (t,x) = 0 := by
  constructor
  · intro h x
    have he : (fun y => φ (t,y)) = fun _ => φ (t,0) := funext h
    rw [dx]
    change deriv (fun y => φ (t,y)) x = 0
    rw [he]
    exact (hasDerivAt_const x (φ (t,0))).deriv
  · intro h x
    exact is_const_of_deriv_eq_zero (f := fun y => φ (t,y))
      (fun y => (hφ.x (t,y) ht).differentiableAt) h x 0

theorem uniform_velocity (h : ∀ᶠ u in 𝓝 s, UniformAt φ u) : UniformAt (dt φ) s := by
  intro x
  have he : (fun u => φ (u,x)) =ᶠ[𝓝 s] fun u => φ (u,0) := h.mono fun _ hu => hu x
  exact he.deriv_eq

private def translate (u : Char.Bundle) (a : ℝ) : Char.Bundle :=
  fun i p => u i (p.1,p.2+a)

private theorem translate_solves {u : Char.Bundle} {l r : ℝ}
    (hu : Char.Solves u l r) (a : ℝ) : Char.Solves (translate u a) l r where
  cont i := (hu.cont i).comp
    (show ContinuousOn (fun p : ℝ × ℝ => (p.1,p.2+a)) (Icc l r ×ˢ univ) by fun_prop)
      fun _ hp => ⟨hp.1,mem_univ _⟩
  periodic i t ht x := by
    change u i (t,x+2*π+a) = u i (t,x+a)
    rw [add_right_comm]
    exact hu.periodic i t ht (x+a)
  advect i t x ht := by
    have h := hu.advect i t (x+a) ht
    simp only [translate,add_right_comm x _ a]
    exact h

private theorem characteristic_uniform {u : Char.Bundle} (hu : Char.Global u)
    (hs : 0 < s) (hi : ∀ i, UniformAt (u i) s) (ht : 0 < t) :
    ∀ i, UniformAt (u i) t := by
  intro i x
  have hl := lt_min hs ht
  have h := hu (min s t) (max s t) hl ((min_le_left s t).trans (le_max_left s t))
  have he := Char.unique (translate_solves h x) h hl (s := s)
    ⟨min_le_left _ _,le_max_left _ _⟩
    (fun j y => (hi j (y+x)).trans (hi j y).symm) i t 0
    ⟨min_le_right _ _,le_max_right _ _⟩
  simpa only [translate,zero_add] using he

private theorem exists_stationary (hφ : Regular φ) (hf : Periodic φ) (ht : 0 < t) :
    ∃ x, dx φ (t,x) = 0 := by
  have hc : Continuous (fun x => φ (t,x)) :=
    continuous_iff_continuousAt.mpr fun y => (hφ.x (t,y) ht).continuousAt
  have hp : φ (t,0) = φ (t,2*π) := by simpa only [zero_add] using (hf t ht 0).symm
  obtain ⟨x,_,he⟩ := exists_deriv_eq_zero (by positivity : 0 < 2*π) hc.continuousOn hp
  exact ⟨x,he⟩

private theorem uniform_of_characteristic (hφ : Regular φ) (hψ : Regular ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (ht : 0 < t)
    (hi : ∀ i, UniformAt (Char.fields φ ψ i) t) :
    UniformAt φ t ∧ UniformAt ψ t := by
  obtain ⟨a,ha⟩ := exists_stationary hφ hf ht
  obtain ⟨b,hb⟩ := exists_stationary hψ hh ht
  have hi' (i : Char.Face) (x y : ℝ) := (hi i x).trans (hi i y).symm
  rw [uniform_iff hφ ht,uniform_iff hψ ht]
  constructor
  · intro x
    have e := hi' (true,true) x a
    have g := hi' (false,true) x a
    simp [Char.fields,Char.speed,ha] at e g
    linarith
  · intro x
    have e := hi' (true,false) x b
    have g := hi' (false,false) x b
    simp [Char.fields,Char.speed,hb] at e g
    apply mul_left_cancel₀ (exp_pos (φ (t,x) - log t)).ne'
    linarith

theorem homogeneous_of_slice (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Canonical.Waves φ ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (hs : 0 < s)
    (hq : UniformAt φ s) (hr : UniformAt ψ s)
    (hp : UniformAt (dt φ) s) (hm : UniformAt (dt ψ) s) : Homogeneous φ ψ := by
  have hc : Char.Waves φ ψ :=
    ⟨hφ,hψ,hf,hh,fun p h => (hw p h).1,fun p h => (hw p h).2⟩
  have hx := (uniform_iff hφ.regular hs).mp hq
  have hy := (uniform_iff hψ.regular hs).mp hr
  have hi (i : Char.Face) : UniformAt (Char.fields φ ψ i) s := by
    intro x
    simp only [Char.fields,hx x,hx 0,hy x,hy 0,hp x,hm x,hq x]
  intro t ht
  exact uniform_of_characteristic hφ.regular hψ.regular hf hh ht
    (characteristic_uniform hc.solves hs hi ht)

theorem homogeneous_of_neighborhood (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    (hw : Canonical.Waves φ ψ) (hf : Periodic φ) (hh : Periodic ψ) (hs : 0 < s)
    (h : ∀ᶠ u in 𝓝 s, UniformAt φ u ∧ UniformAt ψ u) : Homogeneous φ ψ :=
  homogeneous_of_slice hφ hψ hw hf hh hs h.self_of_nhds.1 h.self_of_nhds.2
    (uniform_velocity (h.mono fun _ hu => hu.1))
    (uniform_velocity (h.mono fun _ hu => hu.2))

theorem Homogeneous.gamma (h : Homogeneous φ ψ) (hφ : Regular φ) (hψ : Regular ψ)
    (hγ : Regular γ) (he : Equations φ ψ γ) (ht : 0 < t) : UniformAt γ t := by
  refine (uniform_iff hγ ht).mpr fun x => ?_
  rw [(he (t,x) ht).2.2.2]
  simp only [current,flux,(uniform_iff hφ ht).mp (h t ht).1 x,
    (uniform_iff hψ ht).mp (h t ht).2 x,mul_zero,add_zero]

#print axioms UniformAt
#print axioms Homogeneous
#print axioms uniform_iff
#print axioms uniform_velocity
#print axioms homogeneous_of_slice
#print axioms homogeneous_of_neighborhood
#print axioms Homogeneous.gamma
end ADM.Gowdy.Cross.Convex
