module

public import CriticalCollapse.Proofs.Ria279.ClippedConstantsEight
public import CriticalCollapse.Proofs.Ria279.ClippedParametersEight
public import CriticalCollapse.Proofs.Ria279.ClippedGammaSourceEight
public import CriticalCollapse.Proofs.Ria279.ClippedEnergyEight
public import CriticalCollapse.Proofs.Ria279.ClippedMajorantEight

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 NCData

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L150,L157–158):
one uniform coefficient and cutoff give both literal clipped source bounds
on the actual epsilon region, including centre and seam endpoints. The
pointwise source coefficient includes the largest Table T2 conversion.
The seam is arbitrary and negative, hence includes u_epsilon=-2^(-1/eps).
All derivatives are within the original epsilon domain. -/
theorem r63b3srcClipped {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C ≥ 3, ∃ Q > 0, ∃ U > 0, U ≤ 1 ∧
    (∀ p ∈ campaignParameters n Λ,
      2^60*radiusConstant Λ p.1 ≤ C ∧
      2^60*energyConstant Λ p.1 p.2 ≤ C ∧ 2^60*gammaConstant Λ p.1 p.2 ≤ C) ∧
    ∀ c uIn eps seam : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    uIn < 0 → |uIn| ≤ U → 0 < eps → eps ≤ 1/16 → seam < 0 →
    let G := regionIEps uIn seam c Λ eps
    let ce := cEps c eps
    let δ := 1+alphaC ce/(2*ce^2)-alphaC ce
    ∀ (Ω r φ : ℝ × ℝ → ℝ) (_hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (_hdata : HasCenterData G (phiCenterLog ce) Ω r φ)
    (_hp : ∀ p ∈ G, |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(ce^2))
    (_hq : ∀ p ∈ G, |partialU G r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(ce^2)) (r p*|p.1|))
    (_hrr : ∀ p ∈ G, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(ce^2)) ((r p)^2*|p.1|))
    (_hA1 : ∀ p ∈ G, clippedEnergy7 G (fun q => φ q-phi ce q) p.1 p.2 seam ≤ r p*|p.1|^δ),
    ∀ p ∈ G,
      ((∫ t in p.1..p.2, |partialV G (fun q => Real.log (Model2.renormLapse G Ω r q)-Real.log (gamma ce q)) (p.1,t)|) ≤
        Q*|p.1|^(2-alphaC ce) ∧
       (∫ t in p.1..p.2, |partialV G (fun q => Real.log (Model2.renormLapse G Ω r q)-Real.log (gamma ce q)) (p.1,t)|) ≤
        (1/2)*|p.1|^((2-alphaC ce)/2)) ∧
      ((∫ s in p.1..min p.2 seam, ∫ t in s..p.2,
        (|riaErrorI G r (fun q => φ q-phi ce q) (s,t)|+
         |riaErrorII G r (fun q => φ q-phi ce q) ce (s,t)|)) ≤
        Q*(r p*|p.1|^(δ+2-alphaC ce)+(r p)^2*|p.1|^(δ/2)*(|p.1|/|p.2|)^(ce^2-1/2)+
          r p*|p.1|^(1+δ/2)*Real.sqrt (Real.log (|p.1|/|p.2|)))) ∧
      (∀ s ∈ Icc p.1 (min p.2 seam), ∀ t ∈ Icc s p.2,
        (s,t) ∈ clippedDelta7 p.1 p.2 seam) ∧
      (∀ t ∈ Icc p.1 p.2, ∀ s ∈ Icc p.1 (min t seam),
        (s,t) ∈ clippedDelta7 p.1 p.2 seam) ∧
      (∀ t ∈ Icc p.1 p.2, ∀ w : ℝ → ℝ,
        IntervalIntegrable w volume p.1 t → (∀ x ∈ Icc p.1 t, 0 ≤ w x) →
        (∫ s in p.1..min t seam, w s) ≤ ∫ s in p.1..t, w s) ∧
      (∀ w : ℝ × ℝ → ℝ, ContinuousOn w (centreTriangle p.1 p.2) →
        (∀ q ∈ centreTriangle p.1 p.2, 0 ≤ w q) →
        (∫ s in p.1..min p.2 seam, ∫ t in s..p.2, w (s,t)) ≤
          ∫ s in p.1..p.2, ∫ t in s..p.2, w (s,t)) := by
  obtain ⟨C0,hC03,Q,hQ,U,hU,hU1,H⟩ := r63b3srcClipped_constants8 hn hΛ
  let C := 2^60*C0
  have hC : 1 ≤ C := by dsimp [C]; nlinarith only [hC03]
  have hC0 : 0 ≤ C := by linarith only [hC]
  refine ⟨C,by dsimp [C]; nlinarith only [hC03],Q,hQ,U,hU,hU1,?_,?_⟩
  · intro p hp
    obtain ⟨hR,hE,hG,_⟩ := H p hp
    exact ⟨mul_le_mul_of_nonneg_left hR (by norm_num),
      mul_le_mul_of_nonneg_left hE (by norm_num),mul_le_mul_of_nonneg_left hG (by norm_num)⟩
  intro c uIn eps seam hc huIn huCut heps heps1 hseam G ce δ Ω r φ hs hdata hp hq hrr hA1
  let K := curveCoeffEps c Λ eps
  have hparam : (ce^2,K) ∈ campaignParameters n Λ := r63b3srcClipped_epsParameters8 hn hΛ hc heps.le heps1
  have hpar := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam
  have hce : ce ≠ 0 := by intro he; simp only [he,zero_pow (by decide : 2 ≠ 0)] at hpar; linarith only [hpar.1]
  have hδ : 0 ≤ δ := (improveA1_exponent hpar.1 hpar.2.1).2.1.le
  have hD0 : G ⊆ D0 := r63b3srcClipped_epsD07 hΛ hseam
  have hregion : G ⊆ regionK (ce^2) K uIn := r63b3srcClipped_epsRegion8 hce hseam
  have habs (p : ℝ × ℝ) (hpG : p ∈ G) : |p.1| ≤ U := by
    have hp0 := (hregion hpG).2.1
    have hh : |p.1| ≤ |uIn| := by rw [abs_of_neg hp0,abs_of_neg huIn]; linarith only [hpG.1]
    exact hh.trans huCut
  have hT (p : ℝ × ℝ) (hpG : p ∈ G) : clippedDelta7 p.1 p.2 seam ⊆ G :=
    r63b3srcClipped_epsContainment7 hseam hpG
  have hboundary (p : ℝ × ℝ) (hpG : p ∈ G) : K*|p.1|^(ce^2+2) ≤ |p.2| := by
    have hh := (hregion hpG).2.2.2
    rw [abs_of_neg (hD0 hpG).2]
    linarith only [hh]
  have hsmall (p : ℝ × ℝ) (hpG : p ∈ G) : C*|p.1|^2*(|p.1|/|p.2|)^(ce^2) ≤ 1/64 := by
    have hw := riaEs_region_weight (sq_nonneg ce) hpar.2.2 (hregion hpG)
    have hm := mul_le_mul_of_nonneg_left hw hC0
    have hh := (H _ hparam).2.2.2.2.2.2.2 |p.1| (abs_nonneg _) (habs p hpG)
    dsimp only [epsilonK] at hm
    have hsml := hh.1
    change C*(K^(-(ce^2))*|p.1|^(2-ce^2*(ce^2+1))) ≤ 1/64 at hsml
    nlinarith only [hm,hsml]
  have hgeom (p : ℝ × ℝ) (hpG : p ∈ G) :=
    r63b3srcClipped_stepZero7 hpG.2.2.1 (hD0 hpG).2 hC0 (sq_nonneg ce) (hsmall p hpG) hs hdata
      (hT p hpG) (fun q hqT => hp q (hT p hpG hqT))
      (fun q hqT => hq q (hT p hpG hqT)) (fun q hqT => hrr q (hT p hpG hqT))
  have hpv (p : ℝ × ℝ) (hpG : p ∈ G) : 1/4 ≤ partialV G r p :=
    (hgeom p hpG p ⟨le_rfl,le_min hpG.2.2.1 hpG.2.1,le_rfl⟩).1
  intro p hpG
  have hcst := H _ hparam
  have hI := hcst.2.2.2.1
  have hII := hcst.2.2.2.2.1
  have hL := hcst.2.2.2.2.2.1
  have hGamma := hcst.2.2.2.2.2.2.1
  have hU := habs p hpG
  have hbulk := r63b3srcClipped_gammaSource8 hpG.2.2.1 (hD0 hpG).2 hpG.2.1
    hpar.1 hpar.2.1 hC0 hδ hpar.2.2 (hU.trans hU1) (hsmall p hpG) hs hdata hD0 (hT p hpG) hpv
    (fun q hqT => hp q (hT p hpG hqT)) (fun q hqT => hq q (hT p hpG hqT))
    (fun q hqT => hrr q (hT p hpG hqT)) (hA1 p hpG) (hboundary p hpG)
  have hGammaQ := hbulk.trans (mul_le_mul_of_nonneg_right hGamma (Real.rpow_nonneg (abs_nonneg _) _))
  have hhalf := (hcst.2.2.2.2.2.2.2 |p.1| (abs_nonneg _) hU).2
  have hpow : |p.1|^(2-alphaC ce) = |p.1|^((2-alphaC ce)/2)*|p.1|^((2-alphaC ce)/2) := by
    rw [← Real.rpow_add (abs_pos.mpr (hregion hpG).2.1.ne)]
    congr 1
    ring
  have hfinal : Q*|p.1|^(2-alphaC ce) ≤ (1/2)*|p.1|^((2-alphaC ce)/2) := by
    rw [hpow]
    have hh := mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg (abs_nonneg p.1) ((2-alphaC ce)/2))
    dsimp only [alphaC] at hh ⊢
    nlinarith only [hh]
  refine ⟨⟨hGammaQ,hGammaQ.trans hfinal⟩,?_,?_,?_,?_,?_⟩
  · exact r63b3srcClipped_energy8 hpG.2.2.1 (hD0 hpG).2 hpG.2.1 hpar.1 hpar.2.1 hC hQ.le hδ hpar.2.2
      (hsmall p hpG) hI hII hL hs hdata hD0 (hT p hpG)
      (fun q hqT => hp q (hT p hpG hqT)) (fun q hqT => hq q (hT p hpG hqT))
      (fun q hqT => hrr q (hT p hpG hqT)) (fun q hqT => hA1 q (hT p hpG hqT)) (hboundary p hpG)
  · intro s hs' t ht
    exact ⟨hs'.1,le_min ht.1 (hs'.2.trans (min_le_right _ _)),ht.2⟩
  · intro t ht s hs'
    exact r63b3srcClipped_incoming7 ht hs'
  · intro t ht w hw hw0
    exact r63b3srcClipped_majorant_extension7 ht.1 hpG.2.1 hw hw0
  · intro w hw hw0
    exact r63b3srcClipped_triangleExtension8 hpG.2.2.1 hpG.2.1 hw hw0

end CriticalCollapse.Ria279
