module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiAux

open Set Filter Topology MeasureTheory

/-- Interior of the moving integration segments, with parameter p. This is the
incidence domain of L-DOM in RII-MAIN-GAPS §5.1, lines 178–180. Endpoints are
discarded only for Lebesgue integration and are not regularity assumptions. -/
def intervalIncidence (S : Set (ℝ × ℝ)) (lo hi : ℝ × ℝ → ℝ) :
    Set (ℝ × (ℝ × ℝ)) := {q | q.2 ∈ S ∧ q.1 ∈ Ioo (lo q.2) (hi q.2)}

/-- The full integrand is zero outside its moving interval, as required by the
review of L-DOM (line 96). -/
noncomputable def movingIntegrand (lo hi : ℝ × ℝ → ℝ)
    (g : ℝ × (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  (Ioo (lo p) (hi p)).indicator (fun t => g (t, p)) t

/-- Graph node RII-LDOM (§5.1): the zero-extended moving integrand is measurable. -/
theorem movingIntegrand_measurable {S : Set (ℝ × ℝ)} {lo hi : ℝ × ℝ → ℝ}
    {g : ℝ × (ℝ × ℝ) → ℝ} (hg : ContinuousOn g (intervalIncidence S lo hi))
    {p : ℝ × ℝ} (hp : p ∈ S) : AEStronglyMeasurable (movingIntegrand lo hi g p) volume := by
  apply (aestronglyMeasurable_indicator_iff measurableSet_Ioo).2
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
  apply hg.comp (continuous_id.prodMk continuous_const).continuousOn
  intro t ht
  exact ⟨hp, ht⟩

/-- Graph node RII-LDOM (§5.1): away from the two limiting endpoints the full
integrand is continuous within the parameter domain. -/
theorem movingIntegrand_continuousWithinAt {S : Set (ℝ × ℝ)} {lo hi : ℝ × ℝ → ℝ}
    {g : ℝ × (ℝ × ℝ) → ℝ} (hl : ContinuousOn lo S) (hh : ContinuousOn hi S)
    (hg : ContinuousOn g (intervalIncidence S lo hi))
    {p : ℝ × ℝ} (hp : p ∈ S) {t : ℝ} (htl : t ≠ lo p) (hth : t ≠ hi p) :
    ContinuousWithinAt (fun p => movingIntegrand lo hi g p t) S p := by
  by_cases ht : t ∈ Ioo (lo p) (hi p)
  · have he : ∀ᶠ q in 𝓝[S] p, t ∈ Ioo (lo q) (hi q) :=
      ((hl p hp).eventually (gt_mem_nhds ht.1)).and
        ((hh p hp).eventually (lt_mem_nhds ht.2))
    have hc : ContinuousWithinAt (fun q => g (t, q)) S p := by
      apply (hg (t, p) ⟨hp, ht⟩).comp_of_preimage_mem_nhdsWithin
        (continuous_const.prodMk continuous_id).continuousWithinAt
      filter_upwards [self_mem_nhdsWithin, he] with q hq hqt using ⟨hq, hqt⟩
    apply hc.congr_of_eventuallyEq
    · filter_upwards [he] with q hq
      simp [movingIntegrand, hq]
    · simp [movingIntegrand, ht]
  · have hout : t < lo p ∨ hi p < t := by
      simp only [mem_Ioo, not_and_or, not_lt] at ht
      rcases ht with ht | ht
      · exact Or.inl (lt_of_le_of_ne ht htl)
      · exact Or.inr (lt_of_le_of_ne ht hth.symm)
    have he : ∀ᶠ q in 𝓝[S] p, t ∉ Ioo (lo q) (hi q) := by
      rcases hout with hout | hout
      · filter_upwards [(hl p hp).eventually (lt_mem_nhds hout)] with q hq
        exact fun h => (not_lt_of_ge hq.le) h.1
      · filter_upwards [(hh p hp).eventually (gt_mem_nhds hout)] with q hq
        exact fun h => (not_lt_of_ge hq.le) h.2
    apply (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
    · filter_upwards [he] with q hq
      simp [movingIntegrand, hq]
    · simp [movingIntegrand, ht]

/-- Graph node RII-LDOM (RII-MAIN-GAPS §5.1, lines 178–180): integrals on
continuous moving intervals are jointly continuous, including boundary parameters,
under a fixed locally integrable majorant. In the source lo(u,V)=u and hi(u,V)=u_C(V).
Only continuity on the actual incidence domain is needed. -/
theorem riiLdom_movingIntervals {S : Set (ℝ × ℝ)} {lo hi : ℝ × ℝ → ℝ} {L R : ℝ}
    {g : ℝ × (ℝ × ℝ) → ℝ} {bound : ℝ → ℝ}
    (hl : ContinuousOn lo S) (hh : ContinuousOn hi S)
    (hg : ContinuousOn g (intervalIncidence S lo hi))
    (hsegments : ∀ p ∈ S, L ≤ lo p ∧ lo p ≤ hi p ∧ hi p ≤ R)
    (hbound : ∀ p ∈ S, ∀ t ∈ Ioo (lo p) (hi p), ‖g (t, p)‖ ≤ bound t)
    (hbi : IntegrableOn bound (Ioo L R)) :
    ContinuousOn (fun p => ∫ t in lo p..hi p, g (t, p)) S := by
  have hcont : ContinuousOn (fun p => ∫ t in Ioo L R, movingIntegrand lo hi g p t) S := by
    intro p hp
    apply continuousWithinAt_of_dominated
      (bound := fun t => ‖bound t‖)
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact (movingIntegrand_measurable hg hq).restrict
    · filter_upwards [self_mem_nhdsWithin] with q hq
      apply Filter.Eventually.of_forall
      intro t
      by_cases ht : t ∈ Ioo (lo q) (hi q)
      · simpa only [movingIntegrand, indicator_of_mem ht, Real.norm_eq_abs] using
          (hbound q hq t ht).trans (le_abs_self (bound t))
      · simp [movingIntegrand, ht]
    · exact hbi.norm
    · filter_upwards [ae_restrict_of_ae (volume.ae_ne (lo p)),
        ae_restrict_of_ae (volume.ae_ne (hi p))] with t htl hth
      exact movingIntegrand_continuousWithinAt hl hh hg hp htl hth
  apply hcont.congr
  intro p hp
  symm
  change (∫ t in Ioo L R, (Ioo (lo p) (hi p)).indicator (fun t => g (t, p)) t) =
    ∫ t in lo p..hi p, g (t, p)
  rw [setIntegral_indicator measurableSet_Ioo]
  have hsub : Ioo (lo p) (hi p) ⊆ Ioo L R := by
    intro t ht
    exact ⟨(hsegments p hp).1.trans_lt ht.1,
      ht.2.trans_le (hsegments p hp).2.2⟩
  rw [inter_eq_right.mpr hsub,
    intervalIntegral.integral_of_le (hsegments p hp).2.1,
    integral_Ioc_eq_integral_Ioo]

/-- Region II together with C₀⁻, excluding the vertex (0,0), in the (u,V)
chart of RII-MAIN-GAPS conventions (line 17) and §5.1 (lines 178–180).
The curve is given by u=c(V); its endpoint is c(0)=0. -/
def regionIIClosure (u_in V₁ : ℝ) (c : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Icc V₁ 0 ∧ u_in ≤ p.1 ∧ p.1 < 0 ∧ p.1 ≤ c p.2}

/-- Graph node RII-LDOM (RII-MAIN-GAPS §5.1, lines 178–180): the Region II
parameterized integral is continuous up to C₀⁻. The majorant is integrable on the
fixed u interval; no continuity at the excluded vertex is assumed. -/
theorem riiLdom {u_in V₁ : ℝ} {c : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {bound : ℝ → ℝ}
    (hc : ContinuousOn c (Icc V₁ 0)) (hc_nonpos : ∀ V ∈ Icc V₁ 0, c V ≤ 0)
    (hc₀ : c 0 = 0)
    (hg : ContinuousOn g (regionIIClosure u_in V₁ c))
    (hbound : ∀ p ∈ regionIIClosure u_in V₁ c, ‖g p‖ ≤ bound p.1)
    (hbi : IntegrableOn bound (Ioo u_in 0)) :
    ContinuousOn (fun p => ∫ t in p.1..c p.2, g (t, p.2)) (regionIIClosure u_in V₁ c) ∧
      ∀ u, (u, 0) ∈ regionIIClosure u_in V₁ c →
        (∫ t in u..c 0, g (t, 0)) = ∫ t in u..0, g (t, 0) := by
  let S := regionIIClosure u_in V₁ c
  have hhi : ContinuousOn (fun p : ℝ × ℝ => c p.2) S :=
    hc.comp continuous_snd.continuousOn (fun p hp => hp.1)
  have hmap : ∀ q ∈ intervalIncidence S Prod.fst (fun p => c p.2),
      (q.1, q.2.2) ∈ regionIIClosure u_in V₁ c := by
    intro q hq
    exact ⟨hq.1.1, hq.1.2.1.trans hq.2.1.le,
      hq.2.2.trans_le (hc_nonpos _ hq.1.1), hq.2.2.le⟩
  have hg' : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => g (q.1, q.2.2))
      (intervalIncidence S Prod.fst (fun p => c p.2)) :=
    hg.comp (continuous_fst.prodMk (continuous_snd.snd)).continuousOn hmap
  refine ⟨riiLdom_movingIntervals continuous_fst.continuousOn hhi hg' ?_ ?_ hbi, ?_⟩
  · intro p hp
    exact ⟨hp.2.1, hp.2.2.2, hc_nonpos _ hp.1⟩
  · intro p hp t ht
    exact hbound (t, p.2) (hmap (t, p) ⟨hp, ht⟩)
  · intro u _
    rw [hc₀]

end CriticalCollapse.RiiAux
