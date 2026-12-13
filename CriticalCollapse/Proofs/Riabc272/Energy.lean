module

public import CriticalCollapse.Proofs.Riabc272.Constants
public import CriticalCollapse.Proofs.Ri211.EnergyRoot
public import CriticalCollapse.Proofs.LocRi191.RegionPast

@[expose] public section
namespace CriticalCollapse.Riabc272
open Set MeasureTheory CentreExt DoubleNull GarfExact LocRi191 Ri211

/-- Graph node RIA-BC, energy restriction:
restriction to a nondegenerate centre triangle preserves both null fluxes,
with the original within-domain derivatives. -/
theorem riaBc_energy_restrict {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f D) {p : ℝ × ℝ} (hp : p.1 < p.2)
    (htri : centreTriangle p.1 p.2 ⊆ D) :
    energy (centreTriangle p.1 p.2) f p = energy D f p := by
  have hT := uniqueDiffOn_centreTriangle hp
  unfold energy
  congr 1
  · apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc p.1 p.2 := by simpa only [uIcc_of_le hp.le] using ht
    dsimp only
    rw [Model2.partialV_subset (p := (p.1,t)) htri hT ⟨le_rfl,ht'.1,ht'.2⟩
      (hf.differentiableOn (by norm_num) _ (htri (show (p.1,t) ∈ centreTriangle p.1 p.2 from ⟨le_rfl,ht'.1,ht'.2⟩)))]
  · apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc p.1 p.2 := by simpa only [uIcc_of_le hp.le] using ht
    dsimp only
    rw [Model2.partialU_subset (p := (t,p.2)) htri hT ⟨ht'.1,ht'.2,le_rfl⟩
      (hf.differentiableOn (by norm_num) _ (htri (show (t,p.2) ∈ centreTriangle p.1 p.2 from ⟨ht'.1,ht'.2,le_rfl⟩)))]

/-- Graph node RIA-BC, RIA-ES application:
the exact source C_E bound holds on any triangle-closed bootstrap set once
its H-r estimates are known. Degenerate test sets cause no extra premise:
RIA-ES is applied on each point's nondegenerate centre triangle. -/
theorem riaBc_energy_of_radius {D G : Set (ℝ × ℝ)} {Λ c K uIn : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1)
    (hK : 0 < K) (huIn : uIn < 0) (huIn1 : |uIn| ≤ 1)
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ) (hD0 : D ⊆ D0)
    (hGD : G ⊆ D) (hG : G ⊆ regionK (c^2) K uIn)
    (hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G)
    (hsmall : radiusConstant Λ (c^2)*epsilonK (c^2) K uIn ≤ 1/64)
    (hp : ∀ p ∈ G, |partialV D r p-1/2| ≤
      radiusConstant Λ (c^2)*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ G, |partialU D r p+1/2| ≤ radiusConstant Λ (c^2)*
      min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ G, |r p-radius p| ≤ radiusConstant Λ (c^2)*
      min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|)) :
    ∀ p ∈ G, energy D (fun q => φ q-phi c q) p ≤
      energyConstant Λ (c^2) K*(r p*|p.1|^(2*((1-c^2)*(3+2*c^2)/2))) := by
  intro p hpG
  have hpR := hG hpG
  by_cases he : p.1 = p.2
  · have hr0 : r p = 0 := (hdata.1 p (hGD hpG)).2.mpr he
    simp [energy,he,hr0]
  · have hlt : p.1 < p.2 := lt_of_le_of_ne hpR.2.2.1 he
    let T := centreTriangle p.1 p.2
    have hT : UniqueDiffOn ℝ T := uniqueDiffOn_centreTriangle hlt
    have hTG : T ⊆ G := hpast p hpG
    have hTD : T ⊆ D := hTG.trans hGD
    have hsT := Model2.isDoubleNullSolution_mono hs hTD hT
    have hdataT := hasCenterData_restrict hs hdata hTD hT
    have eV (q : ℝ × ℝ) (hqT : q ∈ T) : partialV T r q = partialV D r q :=
      Model2.partialV_subset hTD hT hqT (hs.2.2.2.1.differentiableOn (by norm_num) q (hTD hqT))
    have eU (q : ℝ × ℝ) (hqT : q ∈ T) : partialU T r q = partialU D r q :=
      Model2.partialU_subset hTD hT hqT (hs.2.2.2.1.differentiableOn (by norm_num) q (hTD hqT))
    have hTp : ∀ q ∈ T, centreTriangle q.1 q.2 ⊆ T := by
      intro q hq x hx
      exact ⟨hq.1.trans hx.1,hx.2.1,hx.2.2.trans hq.2.2⟩
    have hh := riaEs (radiusConstant Λ (c^2)) hΛ hc hc1 hK huIn huIn1
      (le_max_left _ _) hsT hdataT (hTG.trans hG) hTp hsmall
      (fun q hqT => by rw [eV q hqT]; exact hp q (hTG hqT))
      (fun q hqT => by rw [eU q hqT]; exact hq q (hTG hqT))
      (fun q hqT => hrr q (hTG hqT)) p ⟨le_rfl,hlt.le,le_rfl⟩
    have hf : ContDiffOn ℝ 1 (fun q => φ q-phi c q) D :=
      (hs.2.2.2.2.1.of_le (by norm_num)).sub (((garfExact_smooth c).2.of_le (by norm_num)).mono hD0)
    rw [riaBc_energy_restrict hf hlt hTD] at hh
    exact hh

end CriticalCollapse.Riabc272
