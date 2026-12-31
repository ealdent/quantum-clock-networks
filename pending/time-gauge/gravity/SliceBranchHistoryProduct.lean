import SliceBranchHistoryBase

/-! # Uniform propagation through a bounded number of probes -/

noncomputable section
namespace ADM.Slice.Branch.History
open Filter Set
open scoped Topology InnerProductSpace
open Quantum Quantum.Motion
open Quantum.AntiWick.Infinite (neutral)
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (Detector UniformZero packetState clockU atPlanck)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1450000

variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ D : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  {q₁ : Launch u a j p₁ T₁ ε₁ γ₁} {q₂ : Launch u a j p₂ T₂ ε₂ γ₂}

variable {S : Set Detector} {C δ : ℝ}

private theorem multiply {A B : AntiWick.Infinite.End} {x : ↥neutral} {r l d M : ℝ}
    (hc : 0 ≤ C) (hδ : 0 ≤ δ) (hA : ∀ v, ‖A v‖ ≤ C * ‖v‖) (hl : |l| ≤ M)
    (ha : ‖A x - (r:ℂ) • x‖ ≤ δ) (hb : ‖B x - (l:ℂ) • x‖ ≤ d) :
    ‖(A*B) x - ((r*l:ℝ):ℂ) • x‖ ≤ C*d + M*δ := by
  have h : (A*B) x - ((r*l:ℝ):ℂ) • x =
      A (B x - (l:ℂ) • x) + (l:ℂ) • (A x - (r:ℂ) • x) := by
    rw [ContinuousLinearMap.mul_apply,map_sub,map_smul,smul_sub,smul_smul,
      Complex.ofReal_mul,mul_comm (l:ℂ)]
    abel
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add
    ((hA _).trans (mul_le_mul_of_nonneg_left hb hc)) ?_)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hl hδ)

/-- Arbitrary order, with at most the stated exponential loss in word length.
The residual hypothesis concerns one detector at a time on the original state. -/
theorem product_bound (w : Window u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (γ : ℝ → TorusAtlas.State) {h : ℝ} {x : ↥neutral}
    (hc : 1 ≤ C) (hC : ∀ B ∈ S, B.cap ≤ C) (hδ : 0 ≤ δ)
    (hA : ∀ B ∈ S, ∀ t, |t| ≤ D →
      ‖query β ρ w h (B,t) x - (value β ρ γ (B,t):ℂ) • x‖ ≤ δ)
    {N : ℕ} {L : List Query} (hn : L.length ≤ N) (ha : Admissible S D L) :
    ‖word β ρ w h L x - (classical β ρ γ L:ℂ) • x‖ ≤ (C+1)^N * δ := by
  have hc' : 0 ≤ C := zero_le_one.trans hc
  induction N generalizing L with
  | zero =>
    have hl : L = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    simpa [hl,word,classical] using hδ
  | succ N ih =>
    cases L with
    | nil =>
      have hm : 0 ≤ (C+1)^(N+1)*δ := by positivity
      simpa [word,classical] using hm
    | cons q L =>
      have hq := ha q (by simp)
      have hn' : L.length ≤ N := by simpa using hn
      have ha' : Admissible S D L := fun r hr => ha r (List.mem_cons_of_mem _ hr)
      rw [word_cons,classical_cons]
      refine (multiply (A:=query β ρ w h q) (B:=word β ρ w h L)
        hc' hδ (fun v => (query_bound β ρ w h q v).trans
          (mul_le_mul_of_nonneg_right (hC _ hq.1) (norm_nonneg _)))
        (classical_bound β ρ hc hC γ hn' ha') (hA _ hq.1 _ hq.2) (ih hn' ha')).trans ?_
      have he : C^N * δ ≤ (C+1)^N * δ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc' (by linarith) _) hδ
      rw [pow_succ' (C+1)]
      linarith only [he]

theorem one_arm {T ε : ℝ} {γ : ℝ → TorusAtlas.State} (q : Segment u a T ε γ)
    (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    {ψ : ℝ → ↥neutral} (hψ : Localized (label β ρ γ 0) ψ) (hm : D ≤ T)
    (hS : S.Finite) (hc : ∀ B ∈ S, Continuous B.value) (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ B ∈ S, ∀ t, |t| ≤ D →
      ‖query β ρ w h (B,t) (ψ h) - (value β ρ γ (B,t):ℂ) • ψ h‖ ≤ δ := by
  obtain ⟨_,_,g⟩ := q.propagation w hb β ρ
  refine (eventually_all_finite hS).mpr fun B hB => ?_
  filter_upwards [(g ψ hψ).2.2.2.1 B (hc B hB) δ hδ] with h hh t ht
  rw [query_error]
  exact (le_abs_self _).trans (hh t (ht.trans hm)).le

#print axioms product_bound
#print axioms one_arm
end ADM.Slice.Branch.History
