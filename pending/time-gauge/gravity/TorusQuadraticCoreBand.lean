import TorusQuadraticCoreLadder

/-! Exact total-number bandwidth and translation neutrality. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

open AntiWick (basis basis_left basis_right)
open AntiWick.Infinite (AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass raised raised_sq raised_analyze_ae)
open ContinuousLinearMap (adjoint)
variable {x y : Space} {n N d : ℕ} {i j : AllMode} {μ : AllOcc}

open AntiWick.Infinite (momentum)
variable {i₀ : Site}

theorem creation_cap (i : AllMode) (N d : ℕ) (hx : ParticleCap x n) :
    ParticleCap (creation i N d x) (n+1) := by
  intro μ hμ
  by_cases hi : i ∈ μ
  · obtain ⟨ν,rfl⟩ := Multiset.exists_cons_of_mem hi
    rw [Multiset.card_cons]
    refine Nat.succ_le_succ (hx ν fun h => hμ ?_)
    simp [creation_cons,raised,h]
  exact (hμ (creation_absent i N d x hi)).elim

theorem link_ae (i : Site) (hx : ParticleCap x n) (hn : n+2 ≤ N) :
    ∀ᵐ z ∂law AllMode, analyze AllMode (link i N x) z =
      conj (z (Pair.left i) * z (Pair.right i)) * analyze AllMode x z := by
  have hr := creation_ae (Pair.right i) hx hn
  have hl := creation_ae (Pair.left i) (creation_cap (Pair.right i) N 2 hx)
    (show n+1+0 ≤ N by omega)
  filter_upwards [hl,hr] with z hz hz'
  rw [link,ContinuousLinearMap.mul_apply,hz,hz',map_mul,mul_assoc]

theorem link_cases (i : Site) (μ : AllOcc) :
    (∀ (N : ℕ) (x : Space), link i N x μ = 0) ∨
    ∃ ν, μ = Pair.left i ::ₘ Pair.right i ::ₘ ν := by
  by_cases hl : Pair.left i ∈ μ
  · obtain ⟨ν,rfl⟩ := Multiset.exists_cons_of_mem hl
    by_cases hr : Pair.right i ∈ ν
    · obtain ⟨μ',rfl⟩ := Multiset.exists_cons_of_mem hr
      exact .inr ⟨μ',rfl⟩
    left
    intro N x
    rw [link,ContinuousLinearMap.mul_apply,creation_cons]
    simp [raised,creation_absent (Pair.right i) N 2 x hr]
  left
  intro N x
  rw [link,ContinuousLinearMap.mul_apply,creation_absent _ _ _ _ hl]

theorem block_coeff (s c : ℝ) (i : Site) (N : ℕ) (t : ℝ) (x : Space) (μ : AllOcc) :
    block s c i N t x μ =
      (Pair.A (Pair.gain s c i) t : ℂ) *
        (countPlus (Pair.left i) N x μ + countPlus (Pair.right i) N x μ) +
      (Pair.B (Pair.gain s c i) t : ℂ) * (link i N x μ + (link i N).adjoint x μ) := by
  rfl

theorem core_coeff (s c : ℝ) (A : Finset Site) (N : ℕ) (t : ℝ) (x : Space) (μ : AllOcc) :
    core s c A N t x μ = ∑ i ∈ A, block s c i N t x μ := by
  rw [← basis_left, core,ContinuousLinearMap.sum_apply,inner_sum]
  simp only [basis_left]

theorem core_cap (s c : ℝ) (A : Finset Site) (N : ℕ) (t : ℝ) (x : Space) :
    ParticleCap (core s c A N t x) N := by
  intro μ hμ
  by_contra! h
  apply hμ
  rw [core_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  have he : link i N x μ = 0 := by
    rcases link_cases i μ with hh | ⟨ν,rfl⟩
    · exact hh N x
    simp only [Multiset.card_cons] at h
    rw [link_cons,if_neg (by omega)]
  rw [block_coeff,countPlus_apply,countPlus_apply,link_adjoint,he,
    if_neg (by omega : ¬ μ.card + 2 ≤ N),if_neg h.not_ge,if_neg h.not_ge]
  ring

theorem core_stable (s c : ℝ) (A : Finset Site) (t : ℝ) (hx : ParticleCap x n)
    (hn : n+2 ≤ N) : core s c A N t x = core s c A (n+2) t x := by
  apply lp.ext
  funext μ
  rw [core_coeff,core_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 (j : AllMode) : countPlus j N x μ = countPlus j (n+2) x μ := by
    by_cases h : x μ = 0
    · simp [countPlus_apply,h]
    have hm := hx μ h
    rw [countPlus_apply,countPlus_apply,if_pos (by omega),if_pos (by omega)]
  have h1 : link i N x μ = link i (n+2) x μ := by
    rcases link_cases i μ with hh | ⟨ν,rfl⟩
    · rw [hh,hh]
    by_cases h : x ν = 0
    · simp [link_cons,h]
    have he := hx ν h
    rw [link_cons,link_cons,if_pos (by omega),if_pos (by omega)]
  have h2 : (link i N).adjoint x μ = (link i (n+2)).adjoint x μ := by
    by_cases h : x (Pair.left i ::ₘ Pair.right i ::ₘ μ) = 0
    · simp [link_adjoint,h]
    have he := hx _ h
    simp only [Multiset.card_cons] at he
    rw [link_adjoint,link_adjoint,if_pos (by omega),if_pos (by omega)]
  rw [block_coeff,block_coeff,h0,h0,h1,h2]

theorem pair_charge (i : Site) (μ : AllOcc) :
    momentum (Pair.left i ::ₘ Pair.right i ::ₘ μ) = momentum μ := by
  funext j
  simp [momentum,Pair.left,Pair.right,AntiWick.Infinite.component]

theorem core_neutral (s c : ℝ) (A : Finset Site) (N : ℕ) (t : ℝ)
    (hx : x ∈ neutral) : core s c A N t x ∈ neutral := by
  intro μ hm
  rw [core_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  have he : link i N x μ = 0 := by
    rcases link_cases i μ with hh | ⟨ν,rfl⟩
    · exact hh N x
    rw [pair_charge] at hm
    simp [link_cons,hx ν hm]
  have hv := hx (Pair.left i ::ₘ Pair.right i ::ₘ μ) (by rw [pair_charge]; exact hm)
  simp [block_coeff,countPlus_apply,he,link_adjoint,hv,hx μ hm]

#print axioms core_cap
#print axioms core_stable
#print axioms core_neutral
#print axioms link_ae
end ADM.Quantum.Osgood.Quadratic
