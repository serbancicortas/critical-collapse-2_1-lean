module

public import CriticalCollapse.Proofs.RiEps.BackgroundLapseSecondRegistered
public import CriticalCollapse.Proofs.RiEps.CentreThirdJets
public import CriticalCollapse.Proofs.RiEps.RadiusThirdUWeights

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull GarfExact Ri211 Riabc272 Rij276 CentreExt

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.6, U6): the third incoming
radius and its outgoing derivative on the background. -/
theorem background_radius_thirdU_registered {n : ℕ} {Lambda c K : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (hparam : (c^2,K) ∈ campaignParameters n Lambda) :
    ∃ U0 ∈ Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ uIn < (0 : ℝ), |uIn| ≤ U0 → ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda (regionK (c^2) K uIn) O r phi →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r phi →
      let D := regionK (c^2) K uIn
      ∀ p ∈ D,
      |partialU D (partialU D (partialU D r)) p| ≤ C*(1+Real.log |p.1/p.2|) ∧
      |partialU D (partialU D (partialU D (partialV D r))) p| ≤
        C*|p.1/p.2|^(c^2)/|p.1| *(1+Real.log |p.1/p.2|) := by
  obtain ⟨hc,hc1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hLambda).2 hparam
  obtain ⟨_,_,BB,hBB,UB,hUB,hUB1,HB⟩ := Ria279.rr63aU_estimates7 hn hLambda
  obtain ⟨UL,hUL,B2,hB2,HL⟩ := background_lapse_secondU_registered hn hLambda hparam
  let BT := bootstrapThreshold Lambda (c^2) K
  have hBT : 0 < BT := riaBc_threshold_positive hLambda hc hc1 hK
  let U0 := min UB (min UL BT)
  have hU01 : U0 ≤ 1 := (min_le_left _ _).trans hUB1
  let B := 1+BB+BB^2+B2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBBB : BB ≤ B := by dsimp [B]; linarith only [hB2,sq_nonneg BB]
  have hBB2 : BB^2 ≤ B := by dsimp [B]; linarith only [hBB,hB2]
  have hBBL : B2 ≤ B := by dsimp [B]; linarith only [hBB,sq_nonneg BB]
  obtain ⟨P,hP,HP⟩ := squaredLapse_pureU_weighted B hB
  let J := B+P+|Lambda/2|
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hJB : B ≤ J := by dsimp [J]; linarith only [hP,abs_nonneg (Lambda/2)]
  have hJP : P ≤ J := by dsimp [J]; linarith only [hB,abs_nonneg (Lambda/2)]
  have hJL : |Lambda/2| ≤ J := by dsimp [J]; linarith only [hB,hP]
  have hJ1 : 1 ≤ J := by dsimp [J,B]; linarith only [hBB,hB2,hP,sq_nonneg BB,abs_nonneg (Lambda/2)]
  obtain ⟨C,hC,H⟩ := radius_thirdU_weighted J (c^2) hJ hc1
  refine ⟨U0,⟨lt_min hUB (lt_min hUL.1 hBT),hU01⟩,C,hC,?_⟩
  intro uIn huIn hcut O r phi hs hd D p hp
  have hs2 : IsDoubleNullSolution 2 Lambda D O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have hcutB : |uIn| ≤ UB := hcut.trans (min_le_left _ _)
  have hcutT : |uIn| ≤ BT := hcut.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcutL : |uIn| ≤ UL := hcut.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hP1 := riaBc_threshold_p1 hLambda hc hc1 hK huIn hcutT
  have hclosure : D ⊆ closure (interior D) :=
    Riasm275.MetricBridge.region_subset_closure_interior (sq_nonneg c) hK huIn hP1
  obtain ⟨H0,H1,H2,_,_,_⟩ := HB c K uIn hparam huIn hcutB O r phi hs2 hd
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hv : p.2 < 0 := (hD0 hp).2
  have hu : p.1 < 0 := hp.2.1
  have hU : 0 < -p.1 := neg_pos.mpr hu
  have hU1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hu]
    have hh : -uIn ≤ 1 := by rw [← abs_of_neg huIn]; exact hcut.trans hU01
    linarith only [hp.1,hh]
  have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D :=
    ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have hpc : (p.1,p.1) ∈ D := hseg p.1 ⟨le_rfl,hp.2.2.1⟩
  have hcentre : |partialU D (partialU D (partialU D r)) (p.1,p.1)| ≤ J := by
    rw [radius_thirdU_centre hs hd (fun t ht => by
      obtain ⟨a,b,hab,htT,hTR⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 (t,t) ht
      apply (uniqueDiffOn_Icc hab t ⟨htT.1,htT.2.2⟩).mono
      intro s hsm
      exact hTR ⟨hsm.1,le_rfl,hsm.2⟩) hclosure hpc]
    calc
      _ ≤ |Lambda/2| := by
        simp only [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
          abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        linarith only [abs_nonneg Lambda]
      _ ≤ J := hJL
  have h := H hs hclosure hJL hp.2.2.1 hv (by simpa only [abs_of_neg hu] using hU1)
    hseg hcentre (by
    intro t ht
    let q := (p.1,t)
    have hq : q ∈ D := hseg t ht
    have ht0 := ht.2.trans_lt hv
    have htV := abs_pos.mpr ht0.ne
    let X := (-p.1)/(-t)
    have hX : 1 ≤ X := (one_le_div (neg_pos.mpr ht0)).2 (neg_le_neg ht.1)
    have hratio : |p.1/t| = X := by dsimp only [X]; rw [abs_div,abs_of_neg hu,abs_of_neg ht0]
    have hratio' : |p.1|/|t| = X := by rw [abs_of_neg hu,abs_of_neg ht0]
    have hGeom := (H2.1 q hq).1
    have hr0 := (hd.1 q hq).1
    have hrU : r q ≤ -p.1 := by
      have hh : r q ≤ 3*(t-p.1)/4 := hGeom.2.2.2.2.2.1
      linarith only [hh,hu,ht0]
    have hOpos := hs.2.2.2.2.2.1 q hq
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hOL,hOH,_,_⟩ := H0 q hq
    have hOu := (H1 q hq).2.2.2.2.2.2.2.2.2.2.1
    have hOv : |O q| ≤ BB*X^(c^2) := by
      rw [abs_of_pos hOpos,← hratio']
      exact hOH
    have hL1 : |partialU D (fun q => Real.log (O q)) q| ≤ B/(-p.1) := by
      rw [GT03.partialU_log (hs.2.1 q hq) (hs.2.2.1.differentiableOn (by norm_num) q hq)
        hOpos.ne',← div_eq_inv_mul,abs_div,abs_of_pos hOpos]
      have hlo : BB⁻¹*X^(c^2) ≤ O q := by rw [← hratio']; exact hOL
      have hhi : |partialU D O q| ≤ BB*X^(c^2)/(-p.1) := by
        change |partialU D O q| ≤ BB*(|p.1|/|t|)^(c^2)/|p.1| at hOu
        rwa [hratio',abs_of_neg hu] at hOu
      have hden : 0 < BB⁻¹*X^(c^2) :=
        mul_pos (inv_pos.mpr hBB) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hX) _)
      calc
        _ ≤ (BB*X^(c^2)/(-p.1))/O q := div_le_div_of_nonneg_right hhi hOpos.le
        _ ≤ (BB*X^(c^2)/(-p.1))/(BB⁻¹*X^(c^2)) := by gcongr
        _ = BB^2/(-p.1) := by
          field_simp [hBB.ne',hU.ne',(Real.rpow_pos_of_pos (zero_lt_one.trans_le hX) (c^2)).ne']
        _ ≤ _ := div_le_div_of_nonneg_right hBB2 hU.le
    have hL2 : |partialU D (partialU D (fun q => Real.log (O q))) q| ≤
        B/(-p.1)^2*(1+Real.log X) := by
      have hh := (HL uIn huIn hcutL O r phi hs hd q hq).1
      change _ ≤ B2/|p.1|^2*(1+Real.log |p.1/t|) at hh
      rw [hratio,abs_of_neg hu] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hBBL (by positivity))
        (by linarith only [Real.log_nonneg hX]))
    have hOO := HP hs.2.1 (hs.2.2.1.of_le (by norm_num)) hs.2.2.2.2.2.1 (p := q) hq hU hX
      (s := c^2) (hOv.trans (by gcongr)) hL1 hL2
    have hru : |partialU D r q| ≤ J := by
      rw [abs_of_nonpos (by linarith only [hGeom.2.2.1])]
      exact hGeom.2.2.2.1.trans ((by norm_num : (3:ℝ)/4 ≤ 1).trans hJ1)
    have hruu : |partialU D (partialU D r) q| ≤ J*(-p.1) := by
      have hh := (H1 q hq).2.2.2.2.2.2.2.2.2.2.2.2.1
      change _ ≤ BB*|p.1| at hh
      rw [abs_of_neg hu] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (hBBB.trans hJB) hU.le)
    exact ⟨hr0,hrU,hOv.trans (by gcongr; exact hBBB.trans hJB),
      hOO.1.trans (by gcongr),hOO.2.trans (by gcongr; linarith only [Real.log_nonneg hX]),hru,hruu⟩)
  have hXeq : |p.1/p.2| = (-p.1)/(-p.2) := by rw [abs_div,abs_of_neg hu,abs_of_neg hv]
  simpa only [Prod.eta,abs_of_neg hu,hXeq] using h

end CriticalCollapse.RiEps
