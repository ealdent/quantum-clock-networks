import GowdySingleCount
import GowdySingleComplete

/-! # Confidence for any closed set of distinguishable errors -/
noncomputable section
namespace ADM.Gowdy.Single
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 1600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
attribute [local instance] InnerProductSpace.complexToReal
variable {A J : Type} [Fintype A] [Fintype J]

open Set
open Endpoints.Tomography (logs logs_continuous)
open scoped Classical

/-- No identically observed pair is an error of this kind. -/
structure Forbidden (K : Set Point) (D : Set (Point × Point)) : Prop where
  closed : IsClosed D
  avoids : ∀ z ∈ K, ∀ w ∈ K, Blind z w → (z,w) ∉ D

structure Code (A : Type) [Fintype A] (K : Set Point) where
  pred : Point → Model A
  cont : ∀ i, Continuous (fun z => (pred z).chance i)
  sep : ∀ z ∈ K, ∀ w ∈ K, (∀ i, (pred z).chance i = (pred w).chance i) → Blind z w

namespace Code
variable {K : Set Point} (p : Code A K)

def fit (v : A → ℝ) (z : Point) := discrepancy v (p.pred z).chance

theorem fit_cont (v : A → ℝ) : Continuous (p.fit v) :=
  continuous_finset_sum _ fun i _ => (continuous_const.sub (p.cont i)).pow _

theorem margin (hK : IsCompact K) {D : Set (Point × Point)} (hd : Forbidden K D) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ K, ∀ w ∈ K,
      (z,w) ∈ D → m ≤ discrepancy (p.pred z).chance (p.pred w).chance := by
  let F := (K ×ˢ K) ∩ D
  let g := fun u : Point × Point => discrepancy (p.pred u.1).chance (p.pred u.2).chance
  have hc : IsCompact F := (hK.prod hK).inter_right
    hd.closed
  have hg : Continuous g := continuous_finset_sum _ fun i _ =>
    (((p.cont i).comp continuous_fst).sub ((p.cont i).comp continuous_snd)).pow _
  by_cases h : F.Nonempty
  · obtain ⟨⟨z,w⟩,⟨⟨hz,hw⟩,ht⟩,he⟩ := hc.exists_isMinOn h hg.continuousOn
    refine ⟨g (z,w),?_,?_⟩
    swap
    · intro x hx y hy hxy
      have hh : (x,y) ∈ F := ⟨⟨hx,hy⟩,hxy⟩
      have hxy' := he hh
      exact hxy'
    apply lt_of_le_of_ne (discrepancy_nonneg (p.pred z).chance (p.pred w).chance)
    intro hz'
    have ee := p.sep z hz w hw (congrFun (discrepancy_eq hz'.symm))
    exact hd.avoids z hz w hw ee ht
  exact ⟨1,zero_lt_one,fun x hx y hy hxy => (h ⟨(x,y),⟨hx,hy⟩,hxy⟩).elim⟩

/-- A nearest-prediction table, chosen before the unknown interval is
observed. The fallback can occur only on an empty parameter set. -/
def decode (hK : IsCompact K) (n : ℕ) (t : Tape A n) : Point :=
  if h : K.Nonempty then
    (hK.exists_isMinOn h (p.fit_cont (empirical n t)).continuousOn).choose
  else (Fock.origin,Fock.origin)

theorem decode_fit (hK : IsCompact K) {z : Point} (hz : z ∈ K) (n : ℕ) (t : Tape A n) :
    p.decode hK n t ∈ K ∧
    discrepancy (p.pred z).chance (p.pred (p.decode hK n t)).chance ≤
      4 * p.fit (empirical n t) z := by
  have hn : K.Nonempty := ⟨z,hz⟩
  unfold decode
  rw [dif_pos hn]
  let h := hK.exists_isMinOn hn (p.fit_cont (empirical n t)).continuousOn
  refine ⟨h.choose_spec.1,(discrepancy_triangle (empirical n t) _ _).trans ?_⟩
  have he : p.fit (empirical n t) h.choose ≤ p.fit (empirical n t) z :=
    h.choose_spec.2 hz
  unfold fit at *
  linarith only [he]

def bad (hK : IsCompact K) (z : Point) (D : Set (Point × Point)) (n : ℕ) : Finset (Tape A n) :=
  Finset.univ.filter (fun t => (z,p.decode hK n t) ∈ D)

theorem ideal_bound (hK : IsCompact K) {D : Set (Point × Point)} (hd : Forbidden K D) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ n : ℕ, 0 < n →
      (∑ t ∈ p.bad hK z D n, (iid (p.pred z) n).chance t) ≤ C / n := by
  obtain ⟨m,hm,hsep⟩ := p.margin hK hd
  refine ⟨4/m,by positivity,?_⟩
  intro z hz n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let F := p.bad hK z D n
  let w := iid (p.pred z) n
  have he : (∑ t ∈ F, w.chance t) * m ≤
      4 * ∑ t, w.chance t * p.fit (empirical n t) z := by
    rw [Finset.sum_mul,Finset.mul_sum]
    apply le_trans (b := ∑ t ∈ F, 4 * (w.chance t * p.fit (empirical n t) z))
    · refine Finset.sum_le_sum (fun t ht => ?_)
      obtain ⟨he,h⟩ := p.decode_fit hK hz n t
      have hh := (hsep z hz _ he (Finset.mem_filter.mp ht).2).trans h
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => mul_nonneg (by norm_num)
        (mul_nonneg (sq_nonneg _) (discrepancy_nonneg _ _)))
  have h := he.trans (mul_le_mul_of_nonneg_left (ideal_risk (p.pred z) hn) (by norm_num))
  refine (le_div_iff₀ hp).mpr ((le_div_iff₀ hm).mpr ?_)
  rw [mul_right_comm]
  exact (le_div_iff₀ hp).mp (h.trans (le_of_eq (by ring)))

end Code

#print axioms Code.margin
#print axioms Code.ideal_bound

end ADM.Gowdy.Single
