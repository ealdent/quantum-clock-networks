import Formal.RingHaar

/-!
Each cosine term pairs sectors differing by one forward flip. Write the
common charge twice, once as the upper sector (all ones) and once as the
lower sector (all zeros). This prevents double-counting either endpoint.
-/
noncomputable section
namespace RingFourier
open RingHaar RingForest RingRows MeasureTheory
open scoped ComplexConjugate

variable {E : Type*} [Fintype E] [DecidableEq E]

def bit (s : Finset E) (i : E) : ℤ := if i ∈ s then 1 else 0

def delta (i : E) (s t : Finset E) (j : E) := bit s j - bit t j - bit {i} j

omit [Fintype E] in
/-- A constant difference after removing the scored bit is the only
Fourier ambiguity. Canonical representatives force it to vanish. -/
theorem zero_delta {s t : Finset E} {i : E} (hit : i ∈ s) (eq : t = s.erase i)
    (j : E) : delta i s t j = 0 := by
  subst t
  by_cases h : j = i
  · simp [delta,bit,h,hit]
  · simp [delta,bit,h]

theorem matched {s t : Finset E} {i : E} (top : s ≠ ∅) (bottom : t ≠ Finset.univ)
    (h : ∀ j k, delta i s t j = delta i s t k) : i ∈ s ∧ t = s.erase i := by
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr top
  have miss : ∃ b, b ∉ t := by
    by_contra! all
    exact bottom (Finset.eq_univ_of_forall all)
  obtain ⟨b,hb⟩ := miss
  have di : delta i s t i = 0 := by
    have low := h i a
    have high := h i b
    by_cases ai : a = i
    · subst a
      by_cases bi : b = i
      · subst b; simp [delta,bit,ha,hb]
      · simp only [delta,bit,Finset.mem_singleton,ha,hb,bi,if_true,if_false] at high ⊢
        split_ifs at high ⊢ <;> omega
    · simp only [delta,bit,Finset.mem_singleton,ha,ai,if_true,if_false] at low ⊢
      split_ifs at low ⊢ <;> omega
  have both : i ∈ s ∧ i ∉ t := by
    simp only [delta,bit,Finset.mem_singleton,if_true] at di
    split_ifs at di <;> first | omega | exact ⟨by assumption,by assumption⟩
  refine ⟨both.1,?_⟩
  ext j
  by_cases ji : j = i
  · simp [ji,both.2]
  · have eq := (h j i).trans di
    simp only [delta,bit,Finset.mem_singleton,ji,if_false] at eq
    rw [Finset.mem_erase, and_iff_right ji]
    by_cases a : j ∈ s <;> by_cases b : j ∈ t <;> simp_all only [if_true,if_false] <;> omega

variable (R : RingHaar.Ring E)

def carrier (s : Finset E) (z : E → Circle) := ∏ i ∈ s, edge R z i

theorem character (s : Finset E) (z : E → Circle) : harmonic R (bit s) z = carrier R s z := by
  have eq : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
  unfold harmonic carrier bit
  conv_rhs => rw [← eq,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp

theorem character_delta (s t : Finset E) (i : E) (z : E → Circle) :
    harmonic R (delta i s t) z = carrier R s z / carrier R t z / edge R z i := by
  have d (f g : E → ℤ) :
      harmonic R (fun j => f j - g j) z = harmonic R f z / harmonic R g z := by
    simp only [harmonic,zpow_sub,div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  unfold delta
  rw [d,d,character,character,character]
  simp [carrier]

def upper (E : Type*) [Fintype E] [DecidableEq E] := Finset.univ.erase (∅ : Finset E)
def lower (E : Type*) [Fintype E] [DecidableEq E] := Finset.univ.erase (Finset.univ : Finset E)

theorem transition (i : E) {s t : Finset E} (hs : s ∈ upper E) (ht : t ∈ lower E) :
    (∫ z, (harmonic R (delta i s t) z : ℂ) ∂prior E) =
    if i ∈ s ∧ t = s.erase i then 1 else 0 := by
  split
  next hit =>
    have one (z) : harmonic R (delta i s t) z = 1 :=
      Finset.prod_eq_one fun j _ => by rw [zero_delta hit.1 hit.2,zpow_zero]
    simp [one]
  next miss =>
    exact vanishing R _ (fun h => miss (matched (Finset.mem_erase.mp hs).1
      (Finset.mem_erase.mp ht).1 h))

def term (b : Finset E → ℂ) (s : Finset E) := ↑(RingForest.factor s) * response b s

theorem common_term (b : Finset E → ℂ) (s : Finset E)
    (h : s = ∅ ∨ s = Finset.univ) : term b s = b ∅ + b Finset.univ := by
  simp only [term,response,RingForest.factor,if_pos h,central]
  exact mul_div_cancel₀ _ rootTwo_ne

theorem other_term (b : Finset E → ℂ) (s : Finset E)
    (h : ¬(s = ∅ ∨ s = Finset.univ)) : term b s = b s := by
  simp [term,response,RingForest.factor,h]

/-- The per-outcome numerator before the 2^(-N/2) input normalization.
Coordinates zᵢ equal exp(−iαᵢ). The constant common phase is suppressed. -/
def wave (b : Finset E → ℂ) (z : E → Circle) :=
  ∑ s, b s * (carrier R s z : ℂ)

omit [Fintype E] [DecidableEq E] in
theorem carrier_zero (z : E → Circle) : carrier R ∅ z = 1 := Finset.prod_empty
omit [DecidableEq E] in
theorem carrier_full (z : E → Circle) : carrier R Finset.univ z = 1 := RingHaar.closure R z

theorem merge [Nonempty E] (b : Finset E → ℂ) (z : E → Circle)
    (a : Finset E) (corner : a = ∅ ∨ a = Finset.univ) :
    wave R b z = ∑ s ∈ Finset.univ.erase a, term b s * (carrier R s z : ℂ) := by
  let t := (Finset.univ : Finset (Finset E)).erase a
  let d : Finset E := if a = ∅ then Finset.univ else ∅
  have ne : (Finset.univ : Finset E) ≠ ∅ := Finset.univ_nonempty.ne_empty
  have mem : d ∈ t := by
    rcases corner with e|e <;> simp [d,t,e,ne,Ne.symm ne]
  have endpoints : (a = ∅ ∧ d = Finset.univ) ∨ (a = Finset.univ ∧ d = ∅) := by
    rcases corner with e|e <;> simp [d,e,ne]
  have other (s : Finset E) (h : s ∈ t.erase d) : term b s = b s := by
    apply other_term
    obtain ⟨u,v⟩ := Finset.mem_erase.mp h
    have w := (Finset.mem_erase.mp v).1
    rcases endpoints with ⟨rfl,eq⟩ | ⟨rfl,eq⟩ <;> rw [eq] at u <;> tauto
  unfold wave
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  change (∑ s ∈ t, b s * (carrier R s z : ℂ)) + _ = ∑ s ∈ t, term b s * (carrier R s z : ℂ)
  rw [← Finset.sum_erase_add _ _ mem,← Finset.sum_erase_add t (fun s =>
    term b s * (carrier R s z : ℂ)) mem]
  have same : ∑ s ∈ t.erase d, term b s * (carrier R s z : ℂ) =
      ∑ s ∈ t.erase d, b s * (carrier R s z : ℂ) :=
    Finset.sum_congr rfl fun s h => by rw [other s h]
  rw [same]
  have carrier_eq_one_of_eq {s : Finset E} (e : s = ∅) : carrier R s z = 1 :=
    e.symm ▸ carrier_zero R z
  have carrier_eq_one_of_eq_full {s : Finset E} (e : s = Finset.univ) : carrier R s z = 1 :=
    e.symm ▸ carrier_full R z
  rcases endpoints with ⟨a₀,d₁⟩ | ⟨a₁,d₀⟩
  · rw [common_term b d (Or.inr d₁),carrier_eq_one_of_eq a₀,
      carrier_eq_one_of_eq_full d₁]
    simp only [Circle.coe_one,a₀,d₁]
    ring
  · rw [common_term b d (Or.inl d₀),carrier_eq_one_of_eq d₀,
      carrier_eq_one_of_eq_full a₁]
    simp only [Circle.coe_one,a₁,d₀]
    ring

end RingFourier
