module

public import CriticalCollapse.Proofs.RrChainB.FirstStripStandingIncoming
public import CriticalCollapse.Proofs.RrChainB.FirstStripMatchingJets
public import CriticalCollapse.Proofs.RrChainB.FirstStripCurveScalarWeight
public import CriticalCollapse.Proofs.RrChainC.FirstStripGarfMatchingTrace
public import CriticalCollapse.Proofs.Prio12.FirstStripCurveScalar
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource

@[expose] public section

namespace CriticalCollapse.RrChainB

open Set B0 B0x287 Elem NCData DoubleNull EpsChainB RrChainA Rrx294 Prio12 RrChainC

/-- RR-64-B1 (B1-φ, B1-Ωu and B1-uu), RR64B-CLOSE §§4.1–4.5.
All four matching values needed by the pointwise transport hold on the
closed power strip of the same prescribed ambient development. -/
theorem rr64B1_standingCurveJetsInPowerChart {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let t := uEps eps
      let c := b0c n
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := 1/(2*b)
      let I := regionIEps uIn t c Λ eps
      let S := firstStrip c Λ uIn eps
      let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
      let E := F '' S
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
        IsDoubleNullSolution 3 Λ D Ω r φ → UniqueDiffOn ℝ I → I ⊆ D →
        IsDoubleNullSolution 3 Λ S Ω r φ → S ⊆ D →
        HasCenterData I (phiCenterLog d) Ω r φ →
        (∀ v, (t,v) ∈ I →
          r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-eps)*φb (toUV n (t,v))) →
        let Ωp := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
        ∀ u ∈ Icc uIn t,
          let p := (u,vCurveEps c Λ eps u)
          let q := F p
          q ∈ E ∧
          abs (partialU E (φ ∘ w) q-d/|u|) ≤ C*|u|^(1-a*(a+1)) ∧
          |Real.sqrt ((r ∘ w) q)*partialV E (φ ∘ w) q| ≤ C*|q.2|^(m-1) ∧
          |partialU E (fun z => Real.log (Ωp z)) q| ≤ C*|u|^(-1:ℝ) ∧
          |partialU E (partialU E (r ∘ w)) q| ≤ C*|u| := by
  obtain ⟨UI,hUI,eI,heI,CI,hCI,HI⟩ := rr64B1_incomingCurveOfStandingBackground hn hΛ
  obtain ⟨UF,hUF,eF,heF,CF,hCF,HF⟩ := rr64A_curveScalarDerivativesOfStandingBackground hn hΛ
  obtain ⟨UR,hUR,eR,heR,CR,hCR,B,hB,HR⟩ := rr64A_curveRadiusGammaOfStandingBackground hn hΛ
  obtain ⟨G,hG,HG⟩ := rr64b1_garfMatchingIncoming hn hΛ
  let U := min 1 (min UI (min UF UR))
  let e := min (1/16:ℝ) (min eI (min eF eR))
  let C := max CI (max (CF+G) (2*(n:ℝ)*(1+CF)))
  refine ⟨U,lt_min zero_lt_one (lt_min hUI (lt_min hUF hUR)),
    e,lt_min (by norm_num) (lt_min heI (lt_min heF heR)),C,hCI.trans_le (le_max_left _ _),?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he t c d a b m I S F E w D Ω r φ hSol hIU hID hSolS hSD hCenter hData Ωp u hu' p q
  have hCut (L : ℝ) (hL : U ≤ L) : uIn ∈ Ico (-L) 0 :=
    ⟨(neg_le_neg hL).trans hu.1,hu.2⟩
  have hEps (L : ℝ) (hL : e ≤ L) : eps ∈ Ioo (0:ℝ) (min L (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min hL le_rfl)⟩
  have huOne := hCut 1 (min_le_left _ _)
  have he16 : eps ∈ Ioc (0:ℝ) (1/16) :=
    ⟨he.1,he.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hc := b0c_sq_eq n hn
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he16.1.le he16.2
  have ha₀ : 3/4 ≤ a := hShift.2.2.2.1.le
  have ha₁ : a < 1 := hShift.2.2.2.2.1.trans_lt hc₁
  have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hβ : 0 < 2-a*(a+1) := by
    have H := mul_pos (sub_pos.mpr ha₁) (show 0 < a+2 by linarith)
    nlinarith only [H]
  have ht : t < 0 := uEps_neg he.1
  have hu₀ : u < 0 := hu'.2.trans_lt ht
  have hu1 : |u| ≤ 1 := by rw [abs_of_neg hu₀]; linarith only [hu'.1,huOne.1]
  have hv : p.2 < 0 := vCurveEps_neg c Λ eps u hΛ hd hu₀
  obtain ⟨hK,_⟩ := firstStripPower_coefficient_uniform (c := c) (eps := eps) hΛ ha₀ ha₁
  have hPowerCurve (s : ℝ) : negativePowerChart b (vCurveEps c Λ eps s) =
      -((curveCoeffEps c Λ eps)^b*|s|^(2-a*(a+1))) :=
    firstStripPower_matchingCurve hΛ hd s
  have hpS : p ∈ S := by
    have hOrder : |t| ≤ |u| := by rw [abs_of_neg ht,abs_of_neg hu₀]; exact neg_le_neg hu'.2
    have hMonotone := (negativePowerChart_diffeomorphism (sub_pos.mpr ha₁) 1).strictMonoOn
    have hvT := vCurveEps_neg c Λ eps t hΛ hd ht
    refine ⟨⟨hu'.1,hu'.2,le_rfl,hv.le⟩,(hMonotone.le_iff_le hv hvT).mp ?_⟩
    rw [hPowerCurve u,hPowerCurve t]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hOrder hβ.le) hK.le)
  have hSolI := Model2.isDoubleNullSolution_mono hSol hID hIU
  have hUC : U ≤ UI := (min_le_right _ _).trans (min_le_left _ _)
  have hUF' : U ≤ UF := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUR' : U ≤ UR := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have heI' : e ≤ eI := (min_le_right _ _).trans (min_le_left _ _)
  have heF' : e ≤ eF := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heR' : e ≤ eR := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hpI,hL,hRuu⟩ := HI uIn (hCut UI hUC) V0 hV0 Ωb rb φb hSb hCb eps (hEps eI heI')
    Ω r φ hSolI hCenter hData u hu'
  obtain ⟨hUφ,hVφ⟩ := HF uIn (hCut UF hUF') V0 hV0 Ωb rb φb hSb hCb eps (hEps eF heF')
    Ω r φ hSolI hCenter hData u hu'
  have hRad := (HR uIn (hCut UR hUR') V0 hV0 Ωb rb φb hSb hCb eps (hEps eR heR')
    Ω r φ hSolI hCenter hData u hu').2.2.2.2.1
  have hGar := HG hc he16 (show u ∈ Ico (-1:ℝ) 0 from ⟨huOne.1.trans hu'.1,hu₀⟩)
  change abs (GarfExact.phiU d p-d/|u|) ≤ G*|u|^(1-a*(a+1)) at hGar
  have hUφ' : abs (partialU I φ p - d/|u|) ≤ (CF+G)*|u|^(1-a*(a+1)) := by
    change abs (partialU I φ p - d/|u|) ≤ _
    have hDiff := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu₀.ne) hu1
      (show 1-a*(a+1) ≤ 1-a*(a+1)+(a+1)/2 by linarith)
    exact (abs_sub_le _ _ _).trans ((add_le_add
      (hUφ.trans (mul_le_mul_of_nonneg_left hDiff hCF.le)) hGar).trans_eq (by ring))
  have hd1 : |d| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs,one_pow]
    exact ha₁.le
  have hb : 0 < b := sub_pos.mpr ha₁
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hIndex : 1-c^2 = (2*(n:ℝ))⁻¹ := by rw [hc]; field_simp; ring
  have hM : b⁻¹ ≤ 2*(n:ℝ) := by
    have hGap : (2*(n:ℝ))⁻¹ ≤ b := by dsimp only [b,a,d]; linarith only [hIndex,hShift.2.2.2.2.1]
    simpa only [inv_inv] using inv_anti₀ (by positivity : 0 < (2*(n:ℝ))⁻¹) hGap
  obtain ⟨hRp,hUp,hVp,hLp,hRup⟩ :=
    rr64B1_matchingJetsInPowerChart hΛ he.1 hd ha₁ hSol hIU hID hSolS.2.1 hSD p ⟨hpI,hpS⟩
  change partialU E (φ ∘ w) q = partialU I φ p at hUp
  change partialV E (φ ∘ w) q = (b⁻¹*|p.2|^a)*partialV I φ p at hVp
  change partialU E (fun z => Real.log (Ωp z)) q = partialU I (fun z => Real.log (Ω z)) p at hLp
  change partialU E (partialU E (r ∘ w)) q = partialU I (partialU I r) p at hRup
  have hPowerV := rr64B1_curveScalarPowerWeight (c := d) (f := partialV I φ p) hu₀ hv hpI.2.2.1 hu1
    hd1 ha₁ hCF.le (by positivity : 0 ≤ 2*(n:ℝ)) hM hRad hVφ
  have hC₁ : CI ≤ C := le_max_left _ _
  have hC₂ : CF+G ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃ : 2*(n:ℝ)*(1+CF) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨p,hpS,rfl⟩,?_,?_,?_,?_⟩
  · rw [hUp]
    exact hUφ'.trans (mul_le_mul_of_nonneg_right hC₂ (by positivity))
  · change |Real.sqrt (r (w q))*partialV E (φ ∘ w) q| ≤ _
    rw [hRp,hVp]
    exact hPowerV.trans (mul_le_mul_of_nonneg_right hC₃ (by positivity))
  · rw [hLp]
    exact hL.trans (mul_le_mul_of_nonneg_right hC₁ (by positivity))
  · rw [hRup]
    exact hRuu.trans (mul_le_mul_of_nonneg_right hC₁ (abs_nonneg _))

end CriticalCollapse.RrChainB
