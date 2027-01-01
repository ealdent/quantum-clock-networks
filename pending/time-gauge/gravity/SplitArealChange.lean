import SplitArealLength

/-! # A measurable change after accounting for arbitrary spatial relabeling -/
noncomputable section
namespace ADM.Split.Areal
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped ContDiff
open SplitADM Repeat
open AxialData (Longitudinal)
open Gowdy (Field)
variable {p t : ℝ} {a : R}

open Gowdy (halfPlane)
variable {φ γ ψ η : Field}

/-- Absence of homogeneity is independent of the labeling of the x circles. -/
def Varies (v : ℝ → ℝ) : Prop := ∃ x y, v x ≠ v y

theorem relabel (v b : ℝ → ℝ) (hb : Function.Surjective b) :
    Varies (v ∘ b) ↔ Varies v := by
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨b x,b y,h⟩
  rintro ⟨x,y,h⟩
  obtain ⟨x',rfl⟩ := hb x
  obtain ⟨y',rfl⟩ := hb y
  exact ⟨x',y',h⟩

theorem emerges (hp : p ≠ 0) (ht : t ≠ 0) (ha : Longitudinal a)
    (hv : ∃ x y, eval x a ≠ eval y a) (h : Evolved p t a φ γ) :
    (∀ x, lengthSq p t φ x 1 = 1) ∧
    (∀ᶠ r in 𝓝[≠] (1:ℝ), 0 < r ∧ ∀ b : ℝ → ℝ, Function.Surjective b →
      Varies (fun x => lengthSq p t φ (b x) r)) := by
  obtain ⟨x,y,hxy⟩ := profile_ne hp ha hv
  have hd := (length_rate hp ht h x).sub (length_rate hp ht h y)
  refine ⟨length_one hp ht h,?_⟩
  filter_upwards [hd.eventually_ne (c:=0) (sub_ne_zero.mpr hxy),
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
    with r hr hr'
  refine ⟨hr', fun b hb => (relabel (fun z => lengthSq p t φ z r) b hb).mpr ?_⟩
  exact ⟨x,y,sub_ne_zero.mp hr⟩

theorem compare_at_area (hp : p ≠ 0) (ht : t ≠ 0) (φ γ : Field)
    (r : ℝ) (hT : ℝ → ℝ) (b : ℝ → ℝ)
    (hpos : ∀ x, 0 < hT x) (harea : ∀ x, area p t φ γ (hT x,b x) = r) :
    (fun x => space p t φ γ 3 3 (hT x,b x)) = (fun x => lengthSq p t φ (b x) r) :=
  funext fun x => relational hp ht φ γ (hpos x) (b x) r (harea x)

#print axioms relabel
#print axioms emerges
#print axioms compare_at_area

end ADM.Split.Areal
