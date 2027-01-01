import TorusQuantumOrbit

/-! # The exact momentum blocks of the enlarged symbol -/
noncomputable section
namespace ADM.Quantum.TorusQuantum
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 990000

variable {S T : Finset Site} {s t c r : ℝ} (b : ScaleTT.Frame) (ρ : Width)

def component (j : I) : Mode S → ℝ := Sum.elim (fun _ => 0) (ScaleTT.component j)

def momentum (μ : Occ S) : Vec ℝ := fun j => (μ.map (component j)).sum

@[simp] theorem momentum_zero : momentum (0 : Occ S) = 0 := rfl

@[simp] theorem momentum_cons (i : Mode S) (μ : Occ S) (j : I) :
    momentum (i ::ₘ μ) j = component j i + momentum μ j := by simp [momentum]

@[simp] theorem momentum_hom (i : Fin 5) (μ : Occ S) :
    momentum (Sum.inl i ::ₘ μ) = momentum μ := by
  funext j
  rw [momentum_cons,show component j (Sum.inl i : Mode S) = 0 from rfl,zero_add]

@[simp] theorem momentum_wave (μ : ScaleTT.Occ S) :
    momentum (S:=S) (μ.map Sum.inr) = ScaleTT.momentum μ := by
  funext j
  rw [momentum,Multiset.map_map]
  rfl

theorem labels_charge (j : I) (μ ν : Occ S) :
    charge (component j) (labels μ ν) = momentum ν j - momentum μ j := by
  have hp (m : Occ S) : (m.toList.map (component j)).sum = momentum m j := by
    rw [momentum,← Multiset.coe_toList m,Multiset.map_coe,Multiset.sum_coe,
      Multiset.coe_toList]
  have hn (w : List (Mode S)) :
      (w.map fun i => -component j i).sum = -(w.map (component j)).sum := by
    induction w with
    | nil => simp
    | cons i w ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  rw [labels,charge_append]
  simp only [charge,List.map_map,Function.comp_def,Bool.false_eq_true,if_true,if_false]
  change (μ.toList.map fun i => -component j i).sum + (ν.toList.map (component j)).sum = _
  rw [hn,hp,hp]
  ring

theorem wavePhase_twist (j : I) (τ : ℝ) (z : Phase (Mode S)) :
    wavePhase S (twist (phase (component j) τ) z) =
      twist (phase (ScaleTT.component j) τ) (wavePhase S z) := rfl

theorem decode_twist (j : I) (τ : ℝ) (z : Phase (Mode S)) :
    decode b ρ S (twist (phase (component j) τ) z) =
      action (τ • axis j) (decode b ρ S z) := by
  rw [decode_apply,decode_apply,wavePhase_twist,b.decode_twist]
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) <;>
    funext i <;> simp [shearQ,shearP,twist,phase,component,action,orbit]

theorem radial_twist (a : Mode S → ℂ) (ha : ∀ i, ‖a i‖ = 1) (z : Phase (Mode S)) :
    radial (twist a z) = radial z := by
  simp only [radial,twist,Complex.normSq_eq_norm_sq,norm_mul,ha,one_mul]

variable (u : TorusModuli.Chart S s c)

theorem kernel_twist (h : Inside s u.t ((r,0,0) : Input S)) (j : I) (τ : ℝ) :
    kernel b ρ u ∘ twist (phase (component j) τ) =ᶠ[𝓝 (origin r)] kernel b ρ u := by
  let a := phase (component (S := S) j) τ
  have he : ∀ᶠ z in 𝓝 (origin r), Inside s u.t (decode b ρ S z) :=
    (decode b ρ S).continuous.continuousAt.eventually (by rw [decode_origin]; exact h.nhds)
  have ht : Tendsto (twist a) (𝓝 (origin r)) (𝓝 (origin r)) := by
    simpa using (twist_cont a).tendsto (origin r)
  filter_upwards [he,ht.eventually he] with z hz hw
  unfold a at hw
  rw [decode_twist] at hw
  rw [Function.comp_apply,kernel,kernel,radial_twist _ (phase_norm _ _),
    decode_twist,invariant_on u _ hz hw]

theorem matrix_sector (h : Inside s u.t ((r,0,0) : Input S))
    {μ ν : Occ S} (hn : matrix b ρ u r μ ν ≠ 0) : momentum μ = momentum ν := by
  funext j
  by_contra he
  have hq : charge (component j) (labels μ ν) ≠ 0 := by
    rw [labels_charge]
    exact sub_ne_zero.mpr (Ne.symm he)
  exact hn (by rw [matrix,Bargmann.entry,charge_selection
    (kernel_origin_smooth b ρ u h) (kernel_twist b ρ u h j) hq,zero_div])

#print axioms momentum_wave
#print axioms momentum_hom
#print axioms kernel_twist
#print axioms matrix_sector

end ADM.Quantum.TorusQuantum
