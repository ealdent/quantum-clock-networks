import TorusPacketSubgrid

/-! # Sub-intensities of arbitrarily small total loss

An exactly neutral sub-intensity is enough for a pointwise lower comparison
of Poisson weights, with no entropy expansion or moment assumption on charge.
-/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


def power (α : Labels) : ℝ := ∑' i, ‖α i‖^2

def SquareSummable (α : Labels) : Prop := Summable (fun i => ‖α i‖^2)

namespace Active

theorem clear_nat {ι : Type} [Fintype ι] (t : ι → ℚ) (ht : ∀ i, 0 ≤ (t i : ℝ)) :
    ∃ q : ℕ, 0 < q ∧ ∃ v : ι → ℕ, ∀ i, (t i : ℝ) = (v i : ℝ)/q := by
  let q := ∏ i, (t i).den
  have hq : 0 < q := Finset.prod_pos fun _ _ => Rat.den_pos _
  have he (i : ι) : ∃ m : ℕ, (t i : ℝ) = (m : ℝ)/q := by
    obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun i => (t i).den) (Finset.mem_univ i)
    change q = _ at hk
    have hd : 0 < (t i).den := Rat.den_pos _
    have hp : 0 < k := Nat.pos_of_ne_zero fun h => hq.ne' (by simp [hk,h])
    refine ⟨(t i).num.natAbs * k,?_⟩
    rw [hk,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (by positivity : (k:ℝ) ≠ 0),
      ← abs_of_nonneg (ht i),Rat.cast_def,abs_div,abs_of_nonneg (Nat.cast_nonneg (t i).den : (0:ℝ) ≤ ↑(t i).den),
      Int.cast_natAbs,Int.cast_abs]
  choose v hv using he
  exact ⟨q,hq,v,hv⟩

theorem as_occupation (t : AllMode → ℚ) (ht : ∀ i, 0 ≤ (t i : ℝ))
    (he : ∑ i ∈ modes S, t i • weight i = 0) :
    ∃ q : ℕ, 0 < q ∧ ∃ μ : Occ S, TorusQuantum.momentum μ = 0 ∧
      ∀ i, (t (embed S i) : ℝ) = (μ.count i : ℝ)/q := by
  obtain ⟨q,hq,v,hv⟩ := clear_nat (fun i => t (embed S i)) fun i => ht _
  let μ : Occ S := ∑ i, v i • ({i} : Occ S)
  have hc (i : Mode S) : μ.count i = v i := by
    dsimp only [μ]
    rw [count_additive,Finset.sum_eq_single i]
    · simp [Multiset.count_nsmul]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  refine ⟨q,hq,μ,?_,fun i => by rw [hc,hv]⟩
  funext j
  have hp : (↑((∑ i ∈ modes S, t i • weight i) j) : ℝ) = 0 := by rw [he]; simp
  simp only [modes,Finset.sum_map,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Rat.cast_sum,
    Rat.cast_mul,weight_cast,component_embed,hv] at hp
  simp_rw [div_mul_eq_mul_div] at hp
  rw [← Finset.sum_div,div_eq_zero_iff] at hp
  rw [← charge_cast]
  simp only [μ,map_sum,map_nsmul,nsmul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    charge_cast,TorusQuantum.momentum,Multiset.map_singleton,Multiset.sum_singleton]
  exact hp.resolve_right (by positivity)

theorem rational_below {α : Labels} (ha : Balanced α) (hα : SquareSummable α) {T : ℝ}
    (hT : T < power α) :
    ∃ (S : Finset Site) (t : AllMode → ℚ),
      (∀ i, 0 ≤ (t i : ℝ) ∧ (t i : ℝ) ≤ ‖α i‖^2) ∧
      (∑ i ∈ modes S, t i • weight i = 0) ∧ T < ∑ i ∈ modes S, (t i : ℝ) := by
  obtain ⟨L⟩ := lift_exists α
  have hnear : Tendsto (fun b : ℝ => b * power α) (𝓝[<] 1) (𝓝 (power α)) := by
    have hi : Tendsto (fun b : ℝ => b) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa only [one_mul] using hi.mul_const (power α)
  have he : ∀ᶠ b : ℝ in 𝓝[<] 1, b ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨b,⟨hb,hle⟩,hbT⟩ := (he.and (hnear.eventually (lt_mem_nhds hT))).exists
  have hs : HasSum (fun i => b * ‖α i‖^2) (b * power α) := hα.hasSum.mul_left b
  obtain ⟨A,hA⟩ := (hs.eventually (lt_mem_nhds hbT)).exists
  have ht : Tendsto (fun n => ∑ i ∈ A, (L.subgrid b n i : ℝ)) refineGrid
      (𝓝 (∑ i ∈ A, b * ‖α i‖^2)) :=
    tendsto_finset_sum _ fun i _ => L.subgrid_limit ha hb i
  have h := (in_sections (covers A)).and ((in_sections (covers L.slots)).and
    ((L.subgrid_bounds ha hb hle).and (ht.eventually (lt_mem_nhds hA))))
  obtain ⟨S,hS⟩ := (eventually_curry_iff.mp h).exists
  obtain ⟨q,ha',hl,hy,hg⟩ := hS.exists
  exact ⟨S,L.subgrid b (S,q),hy,L.subgrid_zero b _ hl,
    hg.trans_le (Finset.sum_le_sum_of_subset_of_nonneg ha' fun i _ _ => (hy i).1)⟩

end Active

/-- Finite zero-charge rational intensities, dominated by the original profile
on every mode, with total intensity arbitrarily near the original. -/
theorem Balanced.dominated {α : Labels} (ha : Balanced α) (hα : SquareSummable α) {T : ℝ}
    (hT : T < power α) :
    ∃ (S : Finset Site) (z : Mode S → ℂ), Admissible z ∧
      (∀ i, ‖z i‖^2 ≤ ‖α (embed S i)‖^2) ∧ T < ∑ i, ‖z i‖^2 := by
  obtain ⟨S,t,ht,he,hm⟩ := Active.rational_below ha hα hT
  obtain ⟨q,hq,μ,hμ,hv⟩ := Active.as_occupation t (fun i => (ht i).1) he
  let z : Mode S → ℂ := fun i => Real.sqrt (t (embed S i) : ℝ)
  have hz (i : Mode S) : ‖z i‖^2 = (t (embed S i) : ℝ) := by
    rw [show z i = (↑(Real.sqrt (t (embed S i) : ℝ)) : ℂ) from rfl,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (ht _).1]
  refine ⟨S,z,⟨q,hq,μ,hμ,fun i => (hz i).trans (hv i)⟩,
    fun i => (hz i).trans_le (ht _).2,?_⟩
  rw [Active.modes,Finset.sum_map] at hm
  simpa only [hz] using hm

#print axioms Active.as_occupation
#print axioms Active.rational_below
#print axioms Balanced.dominated

end ADM.Quantum.AntiWick.Infinite.Packet
