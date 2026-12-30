import ModularTime.FreeLevel

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Ambient
variable {p B s : ℝ} {x q u d : I → ℝ}

def minimumCost (p : ℝ) := π + p*π/(2*(1-p))

theorem margin (l : 0 < p) (v : p < 1) (h : minimumCost p < B) :
    π < B ∧ p*B*(1/2/B+1/2/(B-π)) < 1 := by
  have e := sub_pos.mpr v
  have j := pi_pos
  unfold minimumCost at h
  have r : π < B := lt_trans (lt_add_of_pos_right _ (by positivity)) h
  have y := sub_pos.mpr r
  have t := pi_pos.trans r
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)] at h
  refine ⟨r,?_⟩
  field_simp
  linarith

theorem spent (B s : ℝ) :
    capital (energy gaps s) (pops root) B = 1/2/(B-s)+1/2/(B-(s+π)) := by
  rw [capital,Fin.sum_univ_three]
  simp [energy,gaps,pops,root,div_pow]
  norm_num

theorem fund {b : ℝ} (l : 0 < p) (v : p < 1) (h : minimumCost p < B) (z : b^2 < 1/2) :
    ∃ s, 0 < s ∧ price b s < 1 ∧ (∀ i, energy gaps s i < B) ∧ cap (energy gaps s) root p B := by
  obtain ⟨k,g⟩ := margin l v h
  have j := pi_pos.trans k
  have r : Continuous (price b) := by unfold price;fun_prop
  have u : price b 0 < 1 := by simp [price];linarith
  have e : ∀ᶠ x in 𝓝 0, price b x < 1 := r.continuousAt.eventually (gt_mem_nhds u)
  let f (x : ℝ) := p*B*(1/2/(B-x)+1/2/(B-(x+π)))
  have d : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := linarith)
  have o : f 0 < 1 := by simpa [f] using g
  have t : ∀ᶠ x in 𝓝 0, f x < 1 := d.eventually (gt_mem_nhds o)
  obtain ⟨s,q,a,y,m⟩ := (e.and (t.and (gt_mem_nhds (sub_pos.mpr k)))).exists_gt
  have w : ∀ i, energy gaps s i < B := by
    have v : s < B-π := m
    intro i
    fin_cases i <;> simp [energy,gaps] <;> linarith [pi_pos]
  refine ⟨s,q,a,w,enough w l.le j.le ?_⟩
  rw [spent]
  exact y.le

end Ambient

end Bandwidth

end ModularTime.Krylov
end
