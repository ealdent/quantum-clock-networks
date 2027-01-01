import TorusDefectLimit

/-! # Uniqueness of the escaped momentum and the iterated-limit convention -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Defect
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open AntiWick (turn character Invariant)
open AntiWick.Infinite (AllMode AllOcc neutral component physical)
open AntiWick.Infinite.Packet (Localized drift)
open AntiWick.Infinite.Packet.Charge (occupationLaw omitted outside)
open TorusUnitary (Path)
variable {s c a : ℝ} {u : Atlas s c} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open AntiWick.Infinite.Occupation (fock_mass)
variable {ι : Type*} {l : Filter ι} {h : ι → ℝ} {S : ι → Finset Site}
    {ψ : ι → ↥neutral} {j : I} {q v : ℝ}

theorem Tail.unique [NeBot l] (hu : ∀ᶠ n in l, ‖ψ n‖ = 1)
    (hx : Tail l S h ψ j q) (hy : Tail l S h ψ j v) : q = v := by
  classical
  by_contra he
  let δ := |q-v|/2
  have hd : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr he))
  obtain ⟨n,hn,h1,h2⟩ := (hu.and ((hx δ hd (1/4) (by norm_num)).and
    (hy δ hd (1/4) (by norm_num)))).exists
  have hb : ‖(ψ n).val‖^2 ≤ 1/4 + 1/4 := by
    refine le_of_tendsto' (fock_mass (ψ n).val) fun E => ?_
    let P (μ : AllOcc) := δ ≤ |outside (S n) j (h n,μ) - q|
    rw [← Finset.sum_filter_add_sum_filter_not E P]
    refine add_le_add (h1 _ (fun μ hm => (Finset.mem_filter.mp hm).2)) (h2 _ ?_)
    intro μ hm
    have ha := lt_of_not_ge (show ¬ P μ from (Finset.mem_filter.mp hm).2)
    have ht := abs_sub_le q (outside (S n) j (h n,μ)) v
    rw [abs_sub_comm q (outside (S n) j (h n,μ))] at ht
    unfold δ at *
    linarith only [ha,ht]
  rw [Submodule.norm_coe,hn,one_pow] at hb
  norm_num at hb

abbrev limitFilter : Filter (Finset Site × ℝ) := atTop.curry (𝓝[>] 0)

theorem large_sections : Tendsto Prod.fst limitFilter atTop := by
  exact tendsto_fst.mono_left curry_le_prod

theorem small_h : Tendsto Prod.snd limitFilter (𝓝[>] (0:ℝ)) :=
  tendsto_snd.mono_left curry_le_prod

def Escaped (ψ : ℝ → ↥neutral) (j : I) (q : ℝ) : Prop :=
  Tail limitFilter Prod.fst Prod.snd (ψ ∘ Prod.snd) j q

#print axioms Tail.unique
#print axioms small_h
#print axioms large_sections

end ADM.Quantum.TorusAtlas.Clip.Defect
