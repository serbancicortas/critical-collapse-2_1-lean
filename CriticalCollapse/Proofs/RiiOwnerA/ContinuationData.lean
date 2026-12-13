module

public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationExtension
public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapInitialFunctionals

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull Riabc272 CentreExt

/-- Graph node RII-BC (RII-MAIN-GAPS §6.1): equality with the known
solution throughout RI transports all eight source curve-data clauses,
including their within-domain derivatives. -/
theorem riiBc_curveData_congr {c Λ uIn A : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ ΩI rI φI : ℝ × ℝ → ℝ}
    (hC : curveC c Λ uIn ⊆ D) (heΩ : EqOn Ω ΩI D)
    (her : EqOn r rI D) (heφ : EqOn φ φI D)
    (hData : HasCurveCData c Λ uIn D A ΩI rI φI) :
    HasCurveCData c Λ uIn D A Ω r φ := by
  intro p hp
  have hpD := hC hp
  simpa only [heΩ hpD,her hpD,heφ hpD,partialU_congr her hpD,
    partialV_congr her hpD,partialU_congr heφ hpD,partialV_congr heφ hpD] using hData p hp

/-- Graph node RII-BC (RII-MAIN-GAPS §6.3 BS0): the landed Region I
solution supplies the quarter-radius lower bound and a finite lapse upper
bound on every compact known part. The latter is obtained by compactness
and has no role in the quantitative threshold. -/
theorem riiBc_known_radius_lapse {c Λ uIn : ℝ} (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (huIn : uIn < 0)
    (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) (Riid288.curveK c Λ))
    {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω r φ)
    (hData : HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ) :
    (∀ p ∈ regionI c Λ uIn, (p.2-p.1)/4 ≤ r p) ∧
      ∀ s : ℝ, s < 0 → ∃ M : ℝ,
        ∀ p ∈ regionI c Λ uIn, p.2 ≤ s → Ω p ≤ M := by
  have hc0 : 0 < c^2 := by linarith
  have hK := Riid288.curveK_pos c hΛ
  have heR : regionI c Λ uIn = Ri211.regionK (c^2) (Riid288.curveK c Λ) uIn :=
    Ria279.regionI_eq_regionK hc0
  have hpos : ∀ p ∈ regionI c Λ uIn, p.1 < p.2 → 0 < r p := by
    intro p hp hlt
    have H := hData.1 p hp
    exact lt_of_le_of_ne H.1 (fun hz => hlt.ne (H.2.mp hz.symm))
  have hcentre : ∀ t, (t,t) ∈ regionI c Λ uIn → r (t,t) = 0 ∧
      partialV (regionI c Λ uIn) r (t,t) = 1/2 ∧ Ω (t,t) = 1 ∧
      φ (t,t) = phiCenterLog c t := by
    intro t ht
    have H := hData.2 (t,t) ht rfl
    exact ⟨(hData.1 (t,t) ht).2.mpr rfl,H.1,H.2.2.2.2.1,H.2.1⟩
  have hSolK : IsDoubleNullSolution 2 Λ (Ri211.regionK (c^2) (Riid288.curveK c Λ) uIn) Ω r φ := by
    rwa [← heR]
  have hrad := riaBc_global_radius_errors hΛ hc hc1 hK huIn hcut hSolK
    (by rwa [← heR]) (by simpa only [← heR] using hcentre)
  refine ⟨fun p hp => (hrad p (heR ▸ hp)).2.2.2.2.1,?_⟩
  intro s hs
  let P₀ := regionI c Λ uIn ∩ {p : ℝ × ℝ | p.2 ≤ s}
  have hP₀ : IsCompact P₀ := by
    have H := riaBc_cut_compact (K := Riid288.curveK c Λ) (uIn := uIn) (sq_nonneg c) hs
    simpa only [regionCut,← heR] using H
  have hcont : ContinuousOn Ω P₀ := hSol.2.2.1.continuousOn.mono inter_subset_left
  obtain ⟨M,hM⟩ := (hP₀.image_of_continuousOn hcont).bddAbove
  exact ⟨M,fun p hp hps => hM ⟨p,⟨hp,hps⟩,rfl⟩⟩

end CriticalCollapse.RiiOwnerA
