module

public import CriticalCollapse.Proofs.RiiOwnerB.VanishingTrace
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section

namespace CriticalCollapse.Prio1

open Set MeasureTheory RiiOwnerB

/-- Graph node RII-C0X (RII-MAIN-GAPS §5.5): a vanishing matching trace and a jointly
continuous, integrably dominated horizontal source give a joint extension
through C0-minus. This is an analytic transport lemma on the source domain. -/
theorem horizontalSource_extension {n : ℕ} (hn : 4 ≤ n) {c Λ uIn B β : ℝ}
    (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0) (hβ : 0 < β)
    {F G : ℝ × ℝ → ℝ} {bound : ℝ → ℝ}
    (hF : ContinuousOn F (regionIIV n c Λ uIn))
    (hG : ContinuousOn G (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hbound : ∀ p ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn, ‖G p‖ ≤ bound p.1)
    (hbi : IntegrableOn bound (Ioo uIn 0))
    (htrace : ∀ p ∈ regionIIV n c Λ uIn,
      |F (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤ B*|uCurve c Λ (-|p.2|^(2*n))|^β)
    (htransport : ∀ p ∈ regionIIV n c Λ uIn,
      F p = F (uCurve c Λ (-|p.2|^(2*n)),p.2) -
        ∫ t in p.1..uCurve c Λ (-|p.2|^(2*n)), G (t,p.2)) :
    ∃ F₀ : ℝ × ℝ → ℝ, ContinuousOn F₀ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn F₀ F (regionIIV n c Λ uIn) := by
  let P := regionIIV n c Λ uIn
  let Q := P ∪ coneC0Minus uIn
  let a : ℝ → ℝ := fun V => uCurve c Λ (-|V|^(2*n))
  have ha := matching_endpoint_continuous hn hc hΛ
  have hPV : Q ∩ {p : ℝ × ℝ | p.2 < 0} = P := by
    ext p
    constructor
    · rintro ⟨hp,hV⟩
      rcases hp with hp | hp
      · exact hp
      · change p.2 < 0 at hV
        exact False.elim (by simpa only [hp.2.2,lt_self_iff_false] using hV)
    · intro hp
      exact ⟨Or.inl hp,((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).2.2.2⟩
  have hmap : MapsTo (fun p : ℝ × ℝ => (a p.2,p.2)) P P := by
    intro p hp
    have H := regionIIV_horizontal hn hc hΛ hp
    exact H.2 (a p.2) ⟨H.1,le_rfl⟩
  have ht : ContinuousOn (fun p : ℝ × ℝ => F (a p.2,p.2)) P :=
    hF.comp (((ha.1.comp continuous_snd).prodMk continuous_snd).continuousOn) hmap
  have hH : Continuous (fun p : ℝ × ℝ => B*|a p.2|^β) :=
    (((Real.continuous_rpow_const hβ.le).comp (ha.1.comp continuous_snd).abs).const_mul B)
  obtain ⟨T,hT,eT,_⟩ := vanishing_trace_extension_of_majorant
    (Q := Q) (f := fun p => F (a p.2,p.2))
    (H := fun p => B*|a p.2|^β) (by
      intro p hp
      rcases hp with hp | hp
      · exact (((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).2.2.2).le
      · exact hp.2.2.le) (by rwa [hPV]) hH.continuousOn (by
      intro p hp hz
      change B*|a p.2|^β = 0
      have ha0 : a 0 = 0 := ha.2.1
      rw [hz,ha0,abs_zero,Real.zero_rpow hβ.ne',mul_zero]) (by
      intro p hp hV
      have hpP : p ∈ P := by rw [← hPV]; exact ⟨hp,hV⟩
      exact htrace p hpP)
  have hI := regionII_moving_integral_continuous hn hc hΛ hG hbound hbi
  refine ⟨fun p => T p-∫ t in p.1..a p.2, G (t,p.2),hT.sub hI,?_⟩
  intro p hp
  change T p-(∫ t in p.1..a p.2, G (t,p.2)) = F p
  rw [eT (by rw [hPV]; exact hp)]
  exact (htransport p hp).symm

end CriticalCollapse.Prio1
