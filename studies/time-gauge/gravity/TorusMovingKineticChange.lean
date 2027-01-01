import TorusMovingKineticFlux
import TorusMovingGaugeSecant

/-! # Uniform change of the weighted flux at fixed correcting potential -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball)
open TorusAtlas.Local (JointAt)
open TorusStaticKin (hess reduce)
open TorusLapse (Cap)
open LatticeLift (kin)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

variable {s c ε η δ C K : ℝ} {u : Atlas s c}

namespace Kinetic

variable {z z' : Q} {a a' : R}

structure Change (z z' : Q) (a a' : R) (n : ℝ) : Prop where
  q : ∀ x, Cap x ((g z').q - (g z).q) n
  b : ∀ x, Cap x ((g z').b - (g z).b) n
  db : ∀ x k, Cap x (dT chart k ((g z').b - (g z).b)) n
  weight : ∀ x, |eval x (a' - a)| ≤ n
  da : ∀ x k, |eval x (chart.d k (a' - a))| ≤ n

theorem Change.le (h : Change z z' a a' η) (hle : η ≤ ε) : Change z z' a a' ε :=
  ⟨fun x => (h.q x).le hle,fun x => (h.b x).le hle,fun x k => (h.db x k).le hle,
    fun x => (h.weight x).trans hle,fun x k => (h.da x k).trans hle⟩

theorem near_diff (b : Gauge u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (diagonal s),
      Change (u.core p.2) (u.core p.1) (coefficient b p.2) (coefficient b p.1)
        (C*‖p.1-p.2‖) := by
  obtain ⟨A,hA,ha⟩ := q_lip u
  obtain ⟨B,hB,hb⟩ := b_lip u
  obtain ⟨F,hF,hf⟩ := field_lip (joint_coefficient b)
  choose D hD hd using fun k => tensor_lip
    (A:=fun z => dT chart k (g (u.core z)).b) (fun i j => (joint_b u i j).d k)
  choose E hE he using fun k => field_lip ((joint_coefficient b).d k)
  let C := A+B+F+(∑ k, D k)+(∑ k, E k)
  have hd₀ : 0 ≤ ∑ k, D k := Finset.sum_nonneg fun k _ => (hD k).le
  have he₀ : 0 ≤ ∑ k, E k := Finset.sum_nonneg fun k _ => (hE k).le
  have hd₁ k : D k ≤ ∑ k, D k :=
    Finset.single_le_sum (f:=D) (fun i _ => (hD i).le) (Finset.mem_univ k)
  have he₁ k : E k ≤ ∑ k, E k :=
    Finset.single_le_sum (f:=E) (fun i _ => (hE i).le) (Finset.mem_univ k)
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [ha,hb,hf,eventually_all.mpr hd,eventually_all.mpr he] with p h₁ h₂ h₃ h₄ h₅
  have h (r : ℝ) (hr : r ≤ C) : r*‖p.1-p.2‖ ≤ C*‖p.1-p.2‖ :=
    mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  unfold C at h
  refine ⟨fun x => (h₁ x).le (h A ?_),fun x => (h₂ x).le (h B ?_),?_,
    fun x => (h₃ x).trans (h F ?_),?_⟩
  · linarith only [hB,hF,hd₀,he₀]
  · linarith only [hA,hF,hd₀,he₀]
  · intro x k i j
    change |eval x (chart.d k ((g (u.core p.1)).b i j - (g (u.core p.2)).b i j))| ≤ _
    rw [map_sub]
    exact (h₄ k x i j).trans (h (D k) (by linarith only [hd₁ k,hA,hB,hF,he₀]))
  · linarith only [hA,hB,hd₀,he₀]
  · intro x k
    rw [map_sub]
    exact (h₅ k x).trans (h (E k) (by linarith only [he₁ k,hA,hB,hF,hd₀]))

theorem Change.flux (h : Change z z' a a' η) (h' : Jets z' a' 2) (B B' : Tensor R) :
    W (fluxDiff a a' B B') ≤
      (2 * W (divT chart (B'-B)) + 9*2*M (B'-B)) +
      (η * W (divT chart B) + 9*η*M B) := by
  have hs : a' • B' - a • B = a' • (B'-B) + (a'-a) • B := by
    funext i j
    change a' * B' i j - a * B i j = a' * (B' i j - B i j) + (a'-a) * B i j
    ring
  have ht : divT chart (a' • B' - a • B) = fluxDiff a a' B B' := by
    funext i
    simp only [divT,fluxDiff,Pi.sub_apply,map_sub,Finset.sum_sub_distrib]
  rw [← ht,hs,LatticeLift.div_add]
  exact (W_add _ _).trans (add_le_add (div_cost h'.abs h'.da _) (div_cost h.weight h.da _))

theorem Change.corrector (h : Change z z' a a' η)
    (h₁ : Jets z a 2) (h₂ : Jets z' a' 2) (f : R) :
    W (fluxDiff a a' (gaugePart z f) (gaugePart z' f)) ≤ 4096*η*M (hess f) := by
  have hh := div_weight_D_diff h₁.inv h₂.inv h₁.db h₂.db h.b h.db
    h₂.abs h₂.da h.weight h.da f
  have ht : divT chart (a' • gaugePart z' f - a • gaugePart z f) =
      fluxDiff a a' (gaugePart z f) (gaugePart z' f) := by
    funext i
    simp only [divT,fluxDiff,Pi.sub_apply,map_sub,Finset.sum_sub_distrib]
  rwa [ht] at hh

#print axioms near_diff
#print axioms Change.flux
#print axioms Change.corrector
end Kinetic
end ADM.Quantum.Motion.Moving
