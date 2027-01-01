import TorusConeField
import EinsteinConeGrid

/-! # A six-dimensional angular neighborhood with large matched affine response -/
noncomputable section
namespace ADM.Quantum.TorusCone
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open LatticeTT (freq TT tensor pol projectTT)
open TensorForm (Ray Forward forward_ne)
open ScaleTT (waveTrace waveMomentum)
open LatticeReduced (kineticCubic curvatureCubic dual stiffness)
open EinsteinVertex (vertex angular k₁ k₂ k₃ A₁ A₂ A₃ tt₁ tt₂ tt₃)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000

open HJ.TensorCubic.Shell (Direction angular_limit)
open EinsteinVertex (triangle ne₁ ne₂ ne₃ freq₁ freq₂ freq₃ angular_triangle)
abbrev Wave := LatticeTT.Lattice

def projVertex (p q : Wave) : ℝ :=
  vertexMatched p q (-(p+q)) (projectTT p A₁) (projectTT q A₂) (projectTT (-(p+q)) A₃)

@[local simp] private theorem entry_last {α : Type} (a : α) (b : Fin 2 → α) :
    Matrix.vecCons a b (2:I) = b 1 := rfl

theorem center : vertexMatched (k₁ 1) (k₂ 1) (k₃ 1) A₁ A₂ A₃ = -1103/100 := by
  have h : pair A₁ (act A₂ A₃) = -1 := by norm_num [pair,act,Fin.sum_univ_three,A₁,A₂,A₃]
  rw [vertexMatched,angular_triangle,h,freq₁,freq₂,freq₃]
  norm_num

private theorem triple_limit {α : Type} {l : Filter α} {f g h : α → Tensor ℝ}
    {A B C : Tensor ℝ} (hf : Tendsto f l (𝓝 A)) (hg : Tendsto g l (𝓝 B))
    (hh : Tendsto h l (𝓝 C)) :
    Tendsto (fun a => pair (f a) (act (g a) (h a))) l (𝓝 (pair A (act B C))) := by
  have hv {f : α → Tensor ℝ} {T : Tensor ℝ} (hf : Tendsto f l (𝓝 T)) (i j : I) :
      Tendsto (fun a => f a i j) l (𝓝 (T i j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf i) j
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
    (hv hf i j).mul (tendsto_finset_sum _ fun k _ => (hv hg i k).mul (hv hh k j))

theorem proj_limit {α : Type} {l : Filter α} {s : α → ℝ} {p q : α → Wave}
    (hs : ∀ a, 0 < s a) (hp : Direction l s p (k₁ 1)) (hq : Direction l s q (k₂ 1)) :
    Tendsto (fun a => s a^2 * projVertex (p a) (q a)) l (𝓝 (-1103/100)) := by
  have hk := hp.neg_add hq (triangle 1)
  have hA := hp.projected_limit hs (ne₁ one_pos) (tt₁ 1)
  have hB := hq.projected_limit hs (ne₂ one_pos) (tt₂ 1)
  have hC := hk.projected_limit hs (ne₃ one_pos) (tt₃ 1)
  have ha := angular_limit hp hq hk hA hB hC
  have ht := triple_limit hA hB hC
  have hw := ((hp.frequency hs).add (hq.frequency hs)).add (hk.frequency hs)
  rw [← center,vertexMatched]
  refine (((ha.div_const 4).neg).add (((hw.pow 2).div_const 8).mul ht)).congr ?_
  intro a
  rw [projVertex,vertexMatched]
  ring

structure Near (s : ℝ) (p q : Wave) : Prop where
  left : s * freq p ∈ Set.Ioo (5/2) (7/2)
  right : s * freq q ∈ Set.Ioo (7/2) (9/2)
  total : s * freq (p+q) ∈ Set.Ioo (9/2) (11/2)
  large : s^2 * projVertex p q < -8

private theorem near_limit {α : Type} {l : Filter α} {s : α → ℝ} {p q : α → Wave}
    (hs : ∀ a, 0 < s a) (hp : Direction l s p (k₁ 1)) (hq : Direction l s q (k₂ 1)) :
    ∀ᶠ a in l, Near (s a) (p a) (q a) := by
  have ha := proj_limit hs hp hq
  have hx := hp.frequency hs
  have hy := hq.frequency hs
  have hz := (hp.neg_add hq (triangle 1)).frequency hs
  rw [freq₁,Nat.cast_one,mul_one] at hx
  rw [freq₂,Nat.cast_one,mul_one] at hy
  simp only [freq₃,Nat.cast_one,mul_one,LatticeTT.frequency_neg] at hz
  filter_upwards [hx (Ioo_mem_nhds (by norm_num : (5/2:ℝ) < 3) (by norm_num : (3:ℝ) < 7/2)),
    hy (Ioo_mem_nhds (by norm_num : (7/2:ℝ) < 4) (by norm_num : (4:ℝ) < 9/2)),
    hz (Ioo_mem_nhds (by norm_num : (9/2:ℝ) < 5) (by norm_num : (5:ℝ) < 11/2)),
    ha.eventually (gt_mem_nhds (by norm_num : (-1103/100:ℝ) < -8))] with a h₁ h₂ h₃ hb
  exact ⟨h₁,h₂,h₃,hb⟩

/-- A uniform cone for the *full* affine coefficient after matching. -/
def Cone (ε : ℝ) : Prop :=
  ∀ (s : ℝ) (p q : Wave), 0 < s →
    (∀ i, |s * (p i : ℝ) - (k₁ 1 i : ℝ)| < ε) →
    (∀ i, |s * (q i : ℝ) - (k₂ 1 i : ℝ)| < ε) → Near s p q

theorem cone_exists : ∃ ε : ℝ, 0 < ε ∧ Cone ε := by
  let D := {s : ℝ // 0 < s} × Wave × Wave
  let scale : D → ℝ := fun a => a.1.val
  let left : D → Wave := fun a => a.2.1
  let right : D → Wave := fun a => a.2.2
  let value : D → Vec ℝ × Vec ℝ := fun a =>
    (fun i => scale a * (left a i : ℝ), fun i => scale a * (right a i : ℝ))
  let base : Vec ℝ × Vec ℝ := (fun i => (k₁ 1 i : ℝ),fun i => (k₂ 1 i : ℝ))
  let l := comap value (𝓝 base)
  have h : Tendsto value l (𝓝 base) := tendsto_comap
  have hp : Direction l scale left (k₁ 1) := tendsto_pi_nhds.mp h.fst_nhds
  have hq : Direction l scale right (k₂ 1) := tendsto_pi_nhds.mp h.snd_nhds
  have hh := near_limit (fun a => a.1.property) hp hq
  obtain ⟨ε,he,hball⟩ := Metric.eventually_nhds_iff.mp (eventually_comap.mp hh)
  refine ⟨ε,he,fun s p q hs ha hb => ?_⟩
  let a : D := (⟨s,hs⟩,p,q)
  have hd : dist (value a) base < ε := by
    rw [Prod.dist_eq,max_lt_iff,dist_pi_lt_iff he,dist_pi_lt_iff he]
    simp only [Real.dist_eq]
    exact ⟨ha,hb⟩
  exact hball hd a rfl

#print axioms center
#print axioms proj_limit
#print axioms cone_exists

end ADM.Quantum.TorusCone
