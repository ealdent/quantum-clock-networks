import TorusCanonicalBankSchedule

/-! # One apparatus schedule for all contractions on moving radiative carriers -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1400000
variable {E : Fock.Lift.Scheme} {a s c ε : ℝ} {u : Atlas s c}
  {A : Finset Site} {K : Set ↥neutral}
variable (ρ : TorusQuantum.Width) (w : Window u a)

variable (J : Reserve E) (L : ℕ → Finset (Multiset WaveMode)) (A : ℕ → Finset Site)
  (hs : ∀ k, carrierSites J k (L k) ⊆ A k) (cost : ℕ → ℕ → ℕ → ℝ)

private def budget (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)

private def testBank (v : ℕ → Fock.Space) (k n m : ℕ) (h : ℝ) : Prop :=
  |h * cost k n m| < budget k ∧ ∀ β : ScaleTT.Frame, Pair.Matched s β →
    ∀ j ∈ Finset.range k, ∀ t : Reading a, ∀ B : Fock.Space →L[ℂ] Fock.Space, ‖B‖ ≤ 1 →
    bankGap ρ w J k (L k) (A k) β h n m (v j) t B < budget k

include hs in
private theorem apparatus (v : ℕ → Fock.Space) (k : ℕ) :
    ∃ n m : ℕ, k ≤ n ∧ k ≤ m ∧ Disjoint (A k) (Pair.band m) ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), testBank ρ w J L A cost v k n m h := by
  have he : 0 < budget k := by unfold budget; positivity
  have hK := ((Finset.range k).finite_toSet.image (fun j => J.physical k (v j))).isCompact
  have h1 := bank_one ρ w J k (L k) (hs k) hK he
  obtain ⟨n,hn,hh⟩ := ((eventually_ge_atTop k).and h1).exists
  obtain ⟨m,hm,hdis,hm'⟩ := ((eventually_ge_atTop k).and hh).exists
  refine ⟨n,m,hn,hm,hdis,?_⟩
  have ht : Tendsto (fun h => |h * cost k n m|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hn' : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [zero_mul,abs_zero] using (hn'.mul_const (cost k n m)).abs
  filter_upwards [ht.eventually (gt_mem_nhds he),hm'] with h hc hh'
  refine ⟨hc,fun β hβ j hj => ?_⟩
  exact hh' β hβ _ ⟨j,hj,rfl⟩

include hs in
/-- The design functions depend only on the reserve, level-dependent
finite label and site sets, and a prescribed finite cost of all three indices. At a given
Planck parameter they work for the whole radiative unit ball. -/
theorem bank_expenses :
    ∃ N n m : ℝ → ℕ, BankSchedule ρ w J L A N n m ∧
      Tendsto (fun h => h * cost (N h) (n h) (m h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  letI := radiative_second_countable J
  obtain ⟨v,hv⟩ := TopologicalSpace.exists_dense_seq Fock.Space
  choose n m hn hm hdis happ using apparatus ρ w J L A hs cost v
  obtain ⟨N,hN,hclose⟩ := Pair.Sequence.diagonal
    (fun h k => testBank ρ w J L A cost v k (n k) (m k) h) happ
  have hb : Tendsto (fun h => budget (N h)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hN
  have hg (v : ℕ → ℕ) (hv : ∀ k, k ≤ v k) :
      Tendsto (v ∘ N) (𝓝[>] (0:ℝ)) atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hN.eventually (eventually_ge_atTop k)] with h hk
    exact hk.trans (hv _)
  refine ⟨N,n ∘ N,m ∘ N,⟨hN,hg n hn,hg m hm,fun h => hdis (N h),?_⟩,?_⟩
  · intro K hK ε he
    let err := fun h β => bankGap ρ w J (N h) (L (N h)) (A (N h)) β h (n (N h)) (m (N h))
    have hpoint : ∀ x, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ β : ScaleTT.Frame, Pair.Matched s β →
        ∀ t : Reading a, ∀ B : Fock.Space →L[ℂ] Fock.Space, ‖B‖ ≤ 1 →
        err h β x t B < ε/2 := by
      intro x
      obtain ⟨j,hj⟩ := hv.exists_dist_lt x (show 0 < ε/8 by positivity)
      filter_upwards [hb.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)),
        hclose,hN.eventually (eventually_gt_atTop j)] with h hb' hh hj' β hβ t B hB
      refine (bankGap_lip ρ w J (N h) (L (N h)) (n:=n (N h))
        (hs _) (hdis _) β h x (v j) t B hB).trans_lt ?_
      have hval := hh.2 β hβ j (Finset.mem_range.mpr hj') t B hB
      linarith only [hj,hb',hval]
    obtain ⟨S,_,hS,hcov⟩ := hK.finite_cover_balls (show 0 < ε/4 by positivity)
    filter_upwards [(eventually_all_finite hS).mpr fun x _ => hpoint x]
      with h hh β hβ x hx t B hB
    obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hcov hx)
    refine (bankGap_lip ρ w J (N h) (L (N h)) (n:=n (N h))
      (hs _) (hdis _) β h x y t B hB).trans_lt ?_
    exact (add_lt_add (hh y hy β hβ t B hB)
      (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hd) (by norm_num : (0:ℝ)<2))).trans_eq
        (by ring)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hclose,hb.eventually (gt_mem_nhds he)] with h hh hb'
  rw [Real.dist_eq,sub_zero]
  exact hh.1.trans hb'

include hs in
theorem bank_exists (cost : ℕ → ℝ) :
    ∃ N n m : ℝ → ℕ, BankSchedule ρ w J L A N n m ∧
      Tendsto (fun h => h * cost (N h)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  bank_expenses ρ w J L A hs (fun i _ _ => cost i)

theorem carrierOp_smul (J : Reserve E) (R : ℕ) (L : Finset (Multiset WaveMode))
    (z : ℂ) (B : Fock.Space →L[ℂ] Fock.Space) :
    carrierOp J R L (z • B) = z • carrierOp J R L B := by
  rw [carrierOp_letters,carrierOp_letters]
  simp only [ContinuousLinearMap.smul_apply,inner_smul_right,Finset.smul_sum,smul_smul]

theorem bankGap_smul (J : Reserve E) (R : ℕ) (L : Finset (Multiset WaveMode)) (A : Finset Site)
    (β : ScaleTT.Frame) (h : ℝ) (n m : ℕ) (x : Fock.Space) (t : Reading a)
    (z : ℂ) (B : Fock.Space →L[ℂ] Fock.Space) :
    bankGap ρ w J R L A β h n m x t (z • B) = ‖z‖ * bankGap ρ w J R L A β h n m x t B := by
  let F := bankError ρ w A β h n m (J.physical R x) t
  change ‖F (carrierOp J R L (z • B))‖ = ‖z‖ * ‖F (carrierOp J R L B)‖
  rw [carrierOp_smul,map_smul,norm_smul]

variable {ρ w J L A}

/-- The schedule chosen on the unit ball works for every fixed finite bound. -/
theorem BankSchedule.close_bound {N n m : ℝ → ℕ} (g : BankSchedule ρ w J L A N n m)
    (K : Set Fock.Space) (hK : IsCompact K) (C ε : ℝ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ∀ t : Reading a, ∀ B : Fock.Space →L[ℂ] Fock.Space, ‖B‖ ≤ C →
        bankGap ρ w J (N h) (L (N h)) (A (N h)) β h (n h) (m h) x t B < ε := by
  let M := |C| + 1
  have hm : 0 < M := by unfold M; positivity
  have hz : ‖(M:ℂ)⁻¹‖ = M⁻¹ := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm]
  filter_upwards [g.close K hK (ε/M) (div_pos he hm)] with h hh β hβ x hx t B hb
  have hsmall : ‖(M:ℂ)⁻¹ • B‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [ContinuousLinearMap.smul_apply,norm_smul,hz,inv_mul_le_iff₀ hm,one_mul]
    exact B.le_of_opNorm_le (hb.trans ((le_abs_self C).trans
      (le_add_of_nonneg_right zero_le_one))) y
  have ht := hh β hβ x hx t _ hsmall
  rw [bankGap_smul,hz,inv_mul_eq_div] at ht
  exact (div_lt_div_iff_of_pos_right hm).mp ht

#print axioms BankSchedule.close_bound
#print axioms bank_expenses
#print axioms bank_exists

end ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
