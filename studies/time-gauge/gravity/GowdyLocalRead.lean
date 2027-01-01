import GowdyLocalReadRisk
import GowdyLocalSite

/-! # A single occupied harmonic reads its unknown radius and a nearby area -/
noncomputable section
namespace ADM.Gowdy.LocalRead
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Physical Weyl Set
open OrbitMeter (radius)
open OrbitPack (budget)
open OrbitClock (out)
open LocalCode (Design Setting Letter Separates rectangle)
open Single (Instrument trial dial trial_err mix mix_sq Tape shots shots_bound trial_symm err)
open Single.Design (lengthFor length_bounds)
open scoped InnerProductSpace
variable {K : Set Single.Point} {X Y : ℕ → ℝ} {r B C δ : ℝ}
variable {i : ℕ} {s : Time}

theorem window (i : ℕ) (s T : Time) :
    ∃ a b : Time, a < T ∧ T < b ∧ ∀ m M : ℝ,
      Separates i s (rectangle m M a.val b.val) := by
  obtain ⟨a,b,ha,hb,h⟩ := LocalSite.interval i s T
  refine ⟨a,b,ha,hb,?_⟩
  intro m M z hz w hw he
  obtain ⟨hρ,hT⟩ := h z.2 hz.2 w.2 hw.2 z.1.val w.1.val z.1.property w.1.property he
  exact Prod.ext (Subtype.ext hρ) hT

def report (s : Time) (z : Single.Point) : ℝ × ℝ := (z.1.val, z.2.val/s.val)

theorem report_cont (s : Time) : Continuous (report s) :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_subtype_val.comp continuous_snd).div_const _)

/-- A single design works for every label sequence within any finite weighted budget.
It uses the choice of harmonic and a compact window only. -/
theorem clock (i : ℕ) (s T : Time) :
    ∃ a b : Time, a < T ∧ T < b ∧ ∀ {m M : ℝ}, 0 < m →
      ∃ (hK : IsCompact (rectangle m M a.val b.val))
        (d : Design i s (rectangle m M a.val b.val)),
        ∀ B δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ {X Y : ℕ → ℝ} {r : ℝ},
          1 ≤ r → (∀ S, budget S X Y ≤ B) → ∀ z ∈ rectangle m M a.val b.val,
          radius X Y i = z.1.val →
          fault d hK (report s) δ X Y r (lengthFor r) z ≤ C / Real.sqrt r := by
  obtain ⟨a,b,ha,hb,h⟩ := window i s T
  refine ⟨a,b,ha,hb,?_⟩
  intro m M hm
  have hK := LocalCode.rectangle_compact (M:=M) (b:=b.val) hm a.property
  obtain ⟨d⟩ := LocalCode.design hK (h m M)
  exact ⟨hK,d,fun B _ hδ => rate d hK B (report_cont _) hδ⟩

#print axioms window
#print axioms report_cont
#print axioms clock

end ADM.Gowdy.LocalRead
