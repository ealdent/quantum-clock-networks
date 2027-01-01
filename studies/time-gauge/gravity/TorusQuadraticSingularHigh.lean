import TorusQuadraticSingularBase

/-! Escaping finite windows of sites and their exact Fock-sector limit. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Singular
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc End neutral vacuum Space)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Pair (left right restricted restricted_apply E_coord seated seated_cover down down_norm
  unitEntry state unit gain v Matched)
open Pair.Escape (project project_apply project_inner project_idem project_le project_distance
  mass_sum high high_injective high_bound floor_pos wave_floor approximate)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000

variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {μ : AllOcc}
  {s c a h t δ ε b : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S A : Finset Site}


def band (n : ℕ) : Finset Site := (Finset.range n).image fun j => high (n+j)

theorem band_card (n : ℕ) : (band n).card = n := by
  have hi : Function.Injective (fun j => high (n+j)) :=
    fun _ _ he => Nat.add_left_cancel (high_injective he)
  rw [band,Finset.card_image_of_injective _ hi,Finset.card_range]

theorem band_freq (h : i ∈ band n) : (n:ℝ) ≤ siteFreq i := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  exact (show (n:ℝ) ≤ ((n+j:ℕ):ℝ) by exact_mod_cast Nat.le_add_right n j).trans (high_bound _)

def Vacates (S : ℕ → Finset Site) := ∀ i, ∀ᶠ n in atTop, i ∉ S n

theorem high_vacates : Vacates fun n => {high n} := by
  intro i
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (siteFreq i))]
    with n hn h
  rw [Finset.mem_singleton] at h
  subst i
  exact (high_bound n).not_gt hn

theorem band_vacates : Vacates band := by
  intro i
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (siteFreq i))]
    with n hn h using (band_freq h).not_gt hn

variable {B : ℕ → Finset Site} {p : AllOcc → ℝ} {M₀ : ℝ}

theorem Vacates.avoids (h : Vacates B) (S : Finset Site) :
    ∀ᶠ n in atTop, Disjoint S (B n) := by
  filter_upwards [(eventually_all_finset S).mpr fun i _ => h i] with n hn
  exact Finset.disjoint_left.mpr hn

theorem Vacates.quiet (h : Vacates B) (μ : AllOcc) :
    ∀ᶠ n in atTop, μ ∈ Singular.quiet (B n) := by
  have hh : ∀ r : AllMode, ∀ᶠ n in atTop, ¬ chosenSlot (B n) r := by
    rintro (j|⟨i,b⟩)
    · exact Eventually.of_forall fun _ ⟨_,_,_,he⟩ => Sum.inl_ne_inr he
    filter_upwards [h i] with n hn
    rintro ⟨j,hj,b',he⟩
    have hi : i = j := congrArg Prod.fst (Sum.inr.inj he)
    exact hn (hi.symm ▸ hj)
  filter_upwards [(eventually_all_finset μ.toFinset).mpr fun j _ => hh j] with n hn
  exact fun i hi b hb => hn _ (Multiset.mem_toFinset.mpr hb) ⟨i,hi,b,rfl⟩

def vacancy (S : Finset Site) (p : AllOcc → ℝ) : ℝ :=
  ∑' μ, if μ ∈ quiet S then p μ else 0

theorem vector_vacancy (S : Finset Site) (x : ↥neutral) :
    vacancy S (fun μ => ‖x.val μ‖^2) = ‖clear S x‖^2 := by
  refine Eq.trans (tsum_congr ?_) (Pair.Escape.mass_sum (clear S x)).tsum_eq
  intro μ
  rw [clear,project_apply]
  split <;> simp

theorem Vacates.vacancy_limit (h : Vacates B) (hn : ∀ μ, 0 ≤ p μ) (hp : HasSum p M₀) :
    Tendsto (fun n => vacancy (B n) p) atTop (𝓝 M₀) := by
  have hd (n : ℕ) (μ : AllOcc) : (if μ ∈ Singular.quiet (B n) then p μ else 0) ≤ p μ := by
    split
    · exact le_rfl
    · exact hn _
  have hu (n : ℕ) : Summable fun μ => if μ ∈ Singular.quiet (B n) then p μ else 0 :=
    Summable.of_nonneg_of_le (fun μ => by split;exact hn _;exact le_rfl) (hd n) hp.summable
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨F,hF⟩ := (hp.eventually (lt_mem_nhds ha)).exists
    filter_upwards [(eventually_all_finset F).mpr fun μ _ => h.quiet μ] with n h0
    refine hF.trans_le (le_trans (le_of_eq (Finset.sum_congr (s₁:=F) (s₂:=F) rfl ?_))
      ((hu n).sum_le_tsum F (fun μ _ => by split;exact hn _;exact le_rfl)))
    exact fun μ hμ => (if_pos (h0 μ hμ)).symm
  intro a ha
  exact Eventually.of_forall fun n => (hasSum_le (hd n) (hu n).hasSum hp).trans_lt ha

theorem Vacates.strong (h : Vacates B) (x : ↥neutral) :
    Tendsto (fun n => clear (B n) x) atTop (𝓝 x) := by
  have h₀ := h.vacancy_limit (fun μ => sq_nonneg _) (Pair.Escape.mass_sum x)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h₀.eventually (lt_mem_nhds (sub_lt_self _ (sq_pos_of_pos hε)))] with n hn
  rw [vector_vacancy] at hn
  rw [dist_eq_norm,norm_sub_rev]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [clear,project_distance]
  exact sub_lt_comm.mp hn

theorem empty_strong (x : ↥neutral) : Tendsto (fun n => empty (high n) x) atTop (𝓝 x) := by
  simpa only [clear_singleton] using high_vacates.strong x

theorem band_strong (x : ↥neutral) : Tendsto (fun n => clear (band n) x) atTop (𝓝 x) :=
  band_vacates.strong x

#print axioms Vacates.vacancy_limit
#print axioms empty_strong
#print axioms band_strong
end ADM.Quantum.Osgood.Quadratic.Singular
