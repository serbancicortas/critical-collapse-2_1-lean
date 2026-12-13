module

public import CriticalCollapse.Proofs.Riabc272.SourceFunctionals

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set MeasureTheory CentreExt DoubleNull GarfExact Ri211

/-- Graph node RIA-BC, derivative compatibility:
agreeing classical fields have identical first jets on a common closed
unique-differentiation piece, despite their different ambient domains. -/
theorem riaBc_firstDerivatives_agree {D E S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hS : UniqueDiffOn ℝ S) (hSD : S ⊆ D) (hSE : S ⊆ E)
    (hf : ContDiffOn ℝ 1 f D) (hg : ContDiffOn ℝ 1 g E) (he : EqOn f g S) :
    EqOn (partialU D f) (partialU E g) S ∧ EqOn (partialV D f) (partialV E g) S := by
  refine ⟨?_,?_⟩
  · intro p hp
    exact (Model2.partialU_subset hSD hS hp (hf.differentiableOn (by norm_num) _ (hSD hp))).symm.trans
      ((partialU_congr he hp).trans (Model2.partialU_subset hSE hS hp
        (hg.differentiableOn (by norm_num) _ (hSE hp))))
  · intro p hp
    exact (Model2.partialV_subset hSD hS hp (hf.differentiableOn (by norm_num) _ (hSD hp))).symm.trans
      ((partialV_congr he hp).trans (Model2.partialV_subset hSE hS hp
        (hg.differentiableOn (by norm_num) _ (hSE hp))))

/-- Graph node RIA-BC, affine-average compatibility: agreement on a point's centre triangle preserves both
source affine averages. -/
theorem riaBc_averages_congr {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p.1 ≤ p.2) (he : EqOn f g (centreTriangle p.1 p.2)) :
    averageV f p = averageV g p ∧ averageU f p = averageU g p := by
  constructor
  · apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := by simpa using ht
    apply he
    exact ⟨le_rfl,by nlinarith [mul_nonneg ht'.1 (sub_nonneg.mpr hp)],
      by nlinarith [mul_nonneg (by linarith only [ht'.2] : 0 ≤ 1-t) (sub_nonneg.mpr hp)]⟩
  · apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := by simpa using ht
    apply he
    exact ⟨by nlinarith [mul_nonneg (by linarith only [ht'.2] : 0 ≤ 1-t) (sub_nonneg.mpr hp)],
      by nlinarith [mul_nonneg ht'.1 (sub_nonneg.mpr hp)],le_rfl⟩

/-- Graph node RIA-BC, estimate transport:
the three bootstrap functionals and scalar energy agree for two classical
solutions agreeing on a common centre triangle. This transports all cutoff
bounds to the assembled solution with the frozen derivative convention. -/
theorem riaBc_functionals_agree {D E : Set (ℝ × ℝ)} {Λ c a b : ℝ}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ} (hab : a < b)
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ) (ht : IsDoubleNullSolution 2 Λ E Ω' r' φ')
    (hD0 : D ⊆ D0) (hE0 : E ⊆ D0)
    (hTD : centreTriangle a b ⊆ D) (hTE : centreTriangle a b ⊆ E)
    (hΩ : EqOn Ω Ω' (centreTriangle a b)) (hr : EqOn r r' (centreTriangle a b))
    (hφ : EqOn φ φ' (centreTriangle a b)) :
    ∀ p ∈ centreTriangle a b,
      (∀ i, bootstrapQ c D Ω r φ i p = bootstrapQ c E Ω' r' φ' i p) ∧
      energy D (fun q => φ q-phi c q) p = energy E (fun q => φ' q-phi c q) p := by
  have hT := uniqueDiffOn_centreTriangle hab
  have hrv := (riaBc_firstDerivatives_agree hT hTD hTE
    (hs.2.2.2.1.of_le (by norm_num)) (ht.2.2.2.1.of_le (by norm_num)) hr).2
  have hfD : ContDiffOn ℝ 1 (fun q => φ q-phi c q) D :=
    (hs.2.2.2.2.1.of_le (by norm_num)).sub (((garfExact_smooth c).2.of_le (by norm_num)).mono hD0)
  have hfE : ContDiffOn ℝ 1 (fun q => φ' q-phi c q) E :=
    (ht.2.2.2.2.1.of_le (by norm_num)).sub (((garfExact_smooth c).2.of_le (by norm_num)).mono hE0)
  have hf := riaBc_firstDerivatives_agree hT hTD hTE hfD hfE
    (fun p hp => by rw [hφ hp])
  intro p hp
  have htri : centreTriangle p.1 p.2 ⊆ centreTriangle a b := fun q hq =>
    ⟨hp.1.trans hq.1,hq.2.1,hq.2.2.trans hp.2.2⟩
  have hev := (riaBc_averages_congr hp.2.1
    (fun q hq => congrArg (fun x : ℝ => x^2) (hf.2 (htri hq)))).1
  have heu := (riaBc_averages_congr hp.2.1
    (fun q hq => congrArg (fun x : ℝ => x^2) (hf.1 (htri hq)))).2
  have herho := (riaBc_averages_congr hp.2.1 (hrv.mono htri)).1
  have he : energyAverage D (fun q => φ q-phi c q) p =
      energyAverage E (fun q => φ' q-phi c q) p := by
    exact congrArg₂ (·+·) hev heu
  refine ⟨?_,?_⟩
  · intro i
    fin_cases i
    · change energyAverage D (fun q => φ q-phi c q) p/(max (radiusAverage D r p) (1/8)*_) = _
      rw [he]
      change _/(max (averageV (partialV D r) p) (1/8)*_) = _
      rw [herho]
      rfl
    · change |Real.log (Ω p/max (partialV D r p) (1/8))-Real.log (gamma c p)|/_ = _
      rw [hΩ hp,hrv hp]
      rfl
    · change |partialV D r p-1/2|/_ = _
      rw [hrv hp]
      rfl
  · unfold energy
    congr 1
    · apply intervalIntegral.integral_congr
      intro t ht'
      have htI : t ∈ Icc p.1 p.2 := by simpa only [uIcc_of_le hp.2.1] using ht'
      dsimp only
      rw [hf.2 (htri (show (p.1,t) ∈ centreTriangle p.1 p.2 from ⟨le_rfl,htI.1,htI.2⟩))]
    · apply intervalIntegral.integral_congr
      intro t ht'
      have htI : t ∈ Icc p.1 p.2 := by simpa only [uIcc_of_le hp.2.1] using ht'
      dsimp only
      rw [hf.1 (htri (show (t,p.2) ∈ centreTriangle p.1 p.2 from ⟨htI.1,htI.2,le_rfl⟩))]

end CriticalCollapse.Riabc272
