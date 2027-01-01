import TorusGravitonEdgeGlobal
import TorusGravitonEdgeDevice
import TorusGravitonDecode

/-! # Compact calibration of the 24 edge channels
The same rule is used for every report, true parameter and accuracy. -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge
open Filter Set
open scoped Classical Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {K L : Set Parameters} {p q : Parameters} {F : Parameters → ℝ} {ε : ℝ}

theorem signature_iff (hp : p.1 ≠ 0) (hq : q.1 ≠ 0) :
    signature p = signature q ↔ p = q ∨ p.2.1 = p.2.2 ∧ q.2.1 = q.2.2 := by
  rw [signature_eq_iff,global_identify hp hq]
  simp only [Prod.ext_iff]

private theorem dist_channels {A : Type} [TopologicalSpace A] {S : Set A}
    {f g : A → Channel → ℝ} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun x => dist (f x) (g x)) S :=
  (continuous_fst.dist continuous_snd).comp_continuousOn (hf.prodMk hg)

/-- Fix one nearest point in signature space. The fallback concerns only
invalid calibration sets. No measurability of a global selector is presumed. -/
def read (K : Set Parameters) (r : Channel → ℝ) : Parameters :=
  if h : IsCompact K ∧ (∀ p ∈ K, p.1 ≠ 0) ∧ K.Nonempty then
    (h.1.exists_isMinOn h.2.2 (dist_channels (signature_cont.mono (fun p hp => h.2.1 p hp))
      (continuous_const (y := r)).continuousOn)).choose
  else (0,0,0)

theorem read_spec (hK : IsCompact K) (hn : ∀ p ∈ K, p.1 ≠ 0) (hne : K.Nonempty)
    (r : Channel → ℝ) :
    read K r ∈ K ∧ ∀ p ∈ K, dist (signature (read K r)) r ≤ dist (signature p) r := by
  rw [read,dif_pos (And.intro hK (And.intro hn hne))]
  have h := (hK.exists_isMinOn hne (dist_channels (signature_cont.mono (fun p hp => hn p hp))
    (continuous_const (y := r)).continuousOn)).choose_spec
  exact ⟨h.1,fun _ hp => h.2 hp⟩

theorem read_mem (hK : IsCompact K) (hn : ∀ p ∈ K, p.1 ≠ 0) (hne : K.Nonempty)
    (r : Channel → ℝ) : read K r ∈ K := (read_spec hK hn hne r).1

theorem read_bound (hK : IsCompact K) (hn : ∀ p ∈ K, p.1 ≠ 0) (hp : p ∈ K)
    (r : Channel → ℝ) :
    dist (signature (read K r)) (signature p) ≤ 2 * dist r (signature p) := by
  have h := (read_spec hK hn ⟨p,hp⟩ r).2 p hp
  rw [dist_comm (signature p)] at h
  rw [two_mul]
  exact (dist_triangle _ r _).trans (add_le_add_right h _)

theorem read_exact (hK : IsCompact K) (hn : ∀ p ∈ K, p.1 ≠ 0) (hp : p ∈ K) :
    read K (signature p) = p ∨
      (read K (signature p)).2.1 = (read K (signature p)).2.2 ∧ p.2.1 = p.2.2 := by
  have hb := read_bound hK hn hp (signature p)
  rw [dist_self,mul_zero] at hb
  exact (signature_iff (hn _ (read_mem hK hn ⟨p,hp⟩ _)) (hn p hp)).mp
    (dist_eq_zero.mp (le_antisymm hb dist_nonneg))

private theorem loss_bound {D : Parameters × Parameters → ℝ} (hK : IsCompact K)
    (hn : ∀ p ∈ K, p.1 ≠ 0) (hL : IsCompact L) (hsub : L ⊆ K)
    (hD : ContinuousOn D (K ×ˢ L))
    (hz : ∀ p ∈ K, ∀ q ∈ L, signature p = signature q → D (p,q) = 0)
    (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ L, ∀ r : Channel → ℝ, (∀ j, |r j - signature p j| < η) →
      |D (read K r,p)| < ε := by
  have hs : ContinuousOn signature K := signature_cont.mono fun p hp => hn p hp
  have hc : ContinuousOn (fun z => dist (signature z.1) (signature z.2)) (K ×ˢ L) :=
    dist_channels (hs.comp continuous_fst.continuousOn (fun _ h => h.1))
      (hs.comp continuous_snd.continuousOn (fun _ h => hsub h.2))
  obtain ⟨δ,hδ,hm⟩ := compact_modulus (hK.prod hL) hc hD (fun _ _ => dist_nonneg)
    (fun z h he => hz z.1 h.1 z.2 h.2 (dist_eq_zero.mp he)) (ε/2) (half_pos hε)
  refine ⟨δ/2,half_pos hδ,fun p hp r hr => ?_⟩
  have hd : dist r (signature p) < δ/2 :=
    (dist_pi_lt_iff (half_pos hδ)).mpr (fun j => (Real.dist_eq _ _).trans_lt (hr j))
  have hb := (read_bound hK hn (hsub hp) r).trans_lt ((lt_div_iff₀' two_pos).mp hd)
  exact (hm (read K r,p) ⟨read_mem hK hn ⟨p,hsub hp⟩ r,hp⟩ hb).trans_lt (half_lt_self hε)

theorem calibrate_on (hK : IsCompact K) (hn : ∀ p ∈ K, p.1 ≠ 0)
    (hL : IsCompact L) (hsub : L ⊆ K) (hF : ContinuousOn F K)
    (hz : ∀ p ∈ K, ∀ q ∈ L, p.2.1 = p.2.2 → q.2.1 = q.2.2 → F p = F q)
    (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ L, ∀ r : Channel → ℝ, (∀ j, |r j - signature p j| < η) →
      |F (read K r) - F p| < ε := by
  have hc : ContinuousOn (fun z => F z.1 - F z.2) (K ×ˢ L) :=
    (hF.comp continuous_fst.continuousOn (fun _ h => h.1)).sub
      (hF.comp continuous_snd.continuousOn (fun _ h => hsub h.2))
  apply loss_bound hK hn hL hsub hc _ hε
  intro p hp q hq he
  apply sub_eq_zero.mpr
  rcases (signature_iff (hn _ hp) (hn _ (hsub hq))).mp he with h | ⟨h,h'⟩
  · exact congrArg F h
  · exact hz p hp q hq h h'

/-- Joint recovery in the product maximum metric. Only the true set
must avoid launch, even when the decoder searches a larger set. -/
theorem triple_on (hK : IsCompact K) (hn : ∀ p ∈ K, p.1 ≠ 0)
    (hL : IsCompact L) (hsub : L ⊆ K) (ha : ∀ p ∈ L, p.2.1 ≠ p.2.2) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ L, ∀ r : Channel → ℝ, (∀ j, |r j - signature p j| < η) →
      dist (read K r) p < ε := by
  have hc : ContinuousOn (fun z => dist z.1 z.2) (K ×ˢ L) :=
    (continuous_fst.dist continuous_snd).continuousOn
  have hz (p) (hp : p ∈ K) (q) (hq : q ∈ L) (he : signature p = signature q) :
      dist p q = 0 := dist_eq_zero.mpr
    (((signature_iff (hn _ hp) (hn _ (hsub hq))).mp he).resolve_right (fun h => ha _ hq h.2))
  simpa only [abs_of_nonneg dist_nonneg] using loss_bound hK hn hL hsub hc hz hε

#print axioms signature_iff
#print axioms read_spec
#print axioms read_exact
#print axioms calibrate_on
#print axioms triple_on

/-- A report that achieves failure strictly below half at every
accuracy on a common finite law must be constant on the launch fibre.
The experiment and alphabet may change with the accuracy. -/
theorem launch_constant {A : Type*} {ι : A → Type*} [∀ a, Fintype (ι a)]
    (μ D : ∀ a, ι a → ℝ) (hn : ∀ a i, 0 ≤ μ a i) (h1 : ∀ a, ∑ i, μ a i = 1)
    (hgood : ∀ ε : ℝ, 0 < ε → ∃ a, ∀ p ∈ K, p.2.1 = p.2.2 →
      (∑ i ∈ Finset.univ.filter (fun i => ε ≤ |D a i - F p|), μ a i) < 1 / 2) :
    ∀ p ∈ K, ∀ q ∈ K, p.2.1 = p.2.2 → q.2.1 = q.2.2 → F p = F q := by
  intro p hp q hq h h'
  by_contra hne
  obtain ⟨a,ha⟩ := hgood (|F p - F q| / 2) (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne)))
  have he := Decode.same_law_bound (hn a) (h1 a) (D a)
    (show 2 * (|F p - F q| / 2) ≤ |F p - F q| by rw [two_mul,add_halves])
  exact he.not_gt ((add_lt_add (ha p hp h) (ha q hq h')).trans_eq (add_halves _))

#print axioms launch_constant

end ADM.Quantum.Osgood.Pair.Edge
