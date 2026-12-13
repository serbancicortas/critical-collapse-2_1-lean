module

public import CriticalCollapse.Proofs.MiscBGA.BackgroundSource
public import CriticalCollapse.Proofs.Rij276.ScalarFirst
public import CriticalCollapse.Proofs.Rij276.Constants
public import CriticalCollapse.Proofs.Ident.DvLogGamma
public import CriticalCollapse.Section2.HasCenterData

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set Model2 DoubleNull Ri211 Riabc272 Rij276 GarfExact

/-- Graph node BG-CEPS-B1P, for an actual
centre-normalized solution on the general K strip. Every absolute error
estimate is derived from landed Region I results. Both constants precede
the initial cone and all fields, and the identity includes the centre. -/
theorem bgCepsB1p_solution (c Λ K : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) :
    ∃ U > 0, ∃ M > 0, ∀ uIn ∈ Ico (-U) 0,
      let D := regionK (c^2) K uIn
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ D Ω r φ →
      HasCenterData D (phiCenterLog c) Ω r φ →
      ∀ p ∈ D, ∃ e : ℝ,
        partialV D (fun q => Real.log (renormLapse D Ω r q)) p =
          (c^2/|p.2|)*((1-Real.sqrt (|p.2|/|p.1|))/(1+Real.sqrt (|p.2|/|p.1|)))*(1+e) ∧
        |e| ≤ M*|p.1|^(2-c^2*(c^2+1)) := by
  let C0 := radiusConstant Λ (c^2)
  let Cv := scalarVConstant Λ (c^2) K
  let C := 2*C0+Cv+1
  have hC0 : 0 ≤ C0 := by dsimp [C0,radiusConstant]; positivity
  have hCv : 0 ≤ Cv := (rr63aC1_constants_nonneg hc hc1 hK).2.2.1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC0C : C0 ≤ C := by dsimp [C]; linarith
  have h2C0C : 2*C0 ≤ C := by dsimp [C]; linarith
  have hCvC : Cv ≤ C := by dsimp [C]; linarith
  have hc0 : c ≠ 0 := by intro h; rw [h] at hc; norm_num at hc
  obtain ⟨U0,hU0,hU01,M,hM,H⟩ :=
    bgCepsB1p_uniformSourceErrors hK (sq_nonneg c) hc1 hC hc0
  let U := min U0 (bootstrapThreshold Λ (c^2) K)
  have hU : 0 < U := lt_min hU0 (riaBc_threshold_positive hΛ hc hc1 hK)
  refine ⟨U,hU,M,hM,?_⟩
  intro uIn huIn D Ω r φ hs hdata p hp
  have hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K := by
    rw [abs_of_neg huIn.2]
    have := min_le_right U0 (bootstrapThreshold Λ (c^2) K)
    linarith only [huIn.1,this]
  have hpos : ∀ q ∈ D, q.1 < q.2 → 0 < r q := by
    intro q hq hlt
    exact lt_of_le_of_ne (hdata.1 q hq).1
      (fun he => hlt.ne ((hdata.1 q hq).2.mp he.symm))
  have hcentre : ∀ t, (t,t) ∈ D → r (t,t)=0 ∧ partialV D r (t,t)=1/2 ∧
      Ω (t,t)=1 ∧ φ (t,t)=phiCenterLog c t := by
    intro t ht
    have hh := hdata.2 (t,t) ht rfl
    exact ⟨(hdata.1 (t,t) ht).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩
  have hRad := riaBc_global_radius_errors hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre p hp
  have hPhi := (rr63aC1_scalarFirst hΛ hc hc1 hK huIn.2 hcut hs hpos hcentre p hp).2
  have hp0 : p ∈ D0 := regionK_subset_D0 hK hp
  have hu : p.1 < 0 := hp.2.1
  have hv : p.2 < 0 := hp0.2
  have hUabs : 0 < |p.1| := abs_pos.mpr hu.ne
  have hVabs : 0 < |p.2| := abs_pos.mpr hv.ne
  have hUU : |p.1| ≤ U0 := by
    rw [abs_of_neg hu]
    have := min_le_left U0 (bootstrapThreshold Λ (c^2) K)
    linarith only [hp.1,huIn.1,this]
  have hvu : |p.2| ≤ |p.1| := by
    rw [abs_of_neg hu,abs_of_neg hv]
    linarith only [hp0.1]
  have hstrip : K*|p.1|^(c^2+2) ≤ |p.2| := by
    rw [abs_of_neg hv]
    linarith only [hp.2.2.2]
  have hr0 : 0 ≤ r p := (hdata.1 p hp).1
  have hru : r p ≤ |p.1|-|p.2| := by
    rw [abs_of_neg hu,abs_of_neg hv]
    linarith only [hRad.2.2.2.2.2.1,hp0.1]
  have herr : |r p-(|p.1|-|p.2|)/2| ≤ C*(r p)^3*(|p.1|/|p.2|)^(c^2) := by
    have hh := hRad.2.2.2.2.2.2.2.2
    have hh' := hh.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC0)
    have hCC := mul_le_mul_of_nonneg_right hC0C
      (show 0 ≤ (r p)^3*(|p.1|/|p.2|)^(c^2) by positivity)
    have he : (|p.1|-|p.2|)/2 = radius p := by
      dsimp [radius]; rw [abs_of_neg hu,abs_of_neg hv]; ring
    rw [he]
    simpa only [mul_assoc] using hh'.trans hCC
  have hrV : |partialV D r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2) := by
    exact hRad.2.2.2.2.2.2.1 |>.trans (by gcongr)
  have hGdiff : DifferentiableWithinAt ℝ (phi c) D p :=
    (garfExact_phi_jet c hp0).differentiableAt.differentiableWithinAt
  have heV : partialV D (phi c) p = c/(Real.sqrt (|p.1| *|p.2|)+|p.2|) := by
    have he := Model2.partialV_subset (regionK_subset_D0 hK) hs.2.1 hp
      ((garfExact_phi_jet c hp0).differentiableAt.differentiableWithinAt)
    rw [he,(garfExact_first c hp0).2.2.2.1]
    dsimp only [phiV,a,b]
    rw [abs_of_neg hu,abs_of_neg hv,Real.sqrt_mul (by linarith : 0 ≤ -p.1)]
    congr 1
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ -p.2)]
  have hdiff := partialV_sub (hs.2.1 p hp)
    (hs.2.2.2.2.1.differentiableOn (by norm_num) p hp) hGdiff
  rw [hdiff,heV] at hPhi
  have hδ : (1-c^2)*(3+2*c^2)/2 = 1+(c^2+1)/2-c^2*(c^2+1) := by ring
  have hpw : |p.1| *(|p.1|/|p.2|)^(c^2) =
      |p.1|^(c^2+1)*|p.2|^(-(c^2)) := by
    rw [Real.div_rpow hUabs.le hVabs.le,Real.rpow_neg hVabs.le,
      Real.rpow_add hUabs,Real.rpow_one]
    ring
  have hphi : |partialV D φ p-c/(Real.sqrt (|p.1| *|p.2|)+|p.2|)| ≤
      C*(|p.1|^(c^2+1)*|p.2|^(-(c^2))+|p.1|^(1+(c^2+1)/2-c^2*(c^2+1))) := by
    change _ ≤ 2*C0*|p.1| *(|p.1|/|p.2|)^(c^2)+Cv*|p.1|^((1-c^2)*(3+2*c^2)/2) at hPhi
    rw [hδ,show 2*C0*|p.1| *(|p.1|/|p.2|)^(c^2)=
      (2*C0)*(|p.1| *(|p.1|/|p.2|)^(c^2)) by ring,hpw] at hPhi
    exact hPhi.trans (by nlinarith only [
      mul_le_mul_of_nonneg_right h2C0C (show 0 ≤ |p.1|^(c^2+1)*|p.2|^(-(c^2)) by positivity),
      mul_le_mul_of_nonneg_right hCvC (show 0 ≤ |p.1|^(1+(c^2+1)/2-c^2*(c^2+1)) by positivity)])
  exact H _ _ _ _ _ _ hUabs hUU hVabs hvu hstrip hr0 hru herr hrV hphi
    (Ident.pDvLogGamma_fst hs hp (by linarith only [hRad.1]))

end CriticalCollapse.MiscBGA
