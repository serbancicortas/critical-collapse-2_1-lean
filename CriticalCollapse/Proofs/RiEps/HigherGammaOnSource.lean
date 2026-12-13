module

public import CriticalCollapse.Proofs.RiEps.HigherThirdLapseOnSource
public import CriticalCollapse.Proofs.RiEps.GammaLogUWeights
public import CriticalCollapse.Proofs.RiEps.GammaPureUWeights
public import CriticalCollapse.Proofs.RiEps.GammaSecondUWeights
public import CriticalCollapse.Proofs.RiEps.GammaCoefficientFirstU

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData RrChainB Elem GammaCe Ri211

/-- RIEOPEN-CLOSE §3.9. A common coefficient for the incoming
gamma and lower source weights. -/
private theorem incomingGamma_majorant (F N R M W Z B T Q gap ell : ℝ)
    (hF : 0 < F) (hN : 0 < N) (hR : 0 < R) (hM : 0 < M)
    (hW : 0 < W) (hZ : 0 < Z) (hB : 0 < B) (hT : 0 < T)
    (hQ : 0 ≤ Q) (hgapInv : 0 ≤ gap) (hEll : 0 ≤ ell) :
    ∃ J, 0 ≤ J ∧ 1 ≤ J ∧ F ≤ J ∧ N ≤ J ∧ R ≤ J ∧ M ≤ J ∧ W ≤ J ∧
      Z ≤ J ∧ B ≤ J ∧ T ≤ J ∧ Q ≤ J ∧ gap ≤ J ∧ ell ≤ J := by
  let J := 1+F+N+R+M+W+Z+B+T+Q+gap+ell
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hJ1 : 1 ≤ J := by dsimp [J]; linarith only [hF,hN,hR,hM,hW,hZ,hB,hT,hQ,hgapInv,hEll]
  have hJF : F ≤ J := by dsimp [J]; linarith only [hN,hR,hM,hW,hZ,hB,hT,hQ,hgapInv,hEll]
  have hJN : N ≤ J := by dsimp [J]; linarith only [hF,hR,hM,hW,hZ,hB,hT,hQ,hgapInv,hEll]
  have hJR : R ≤ J := by dsimp [J]; linarith only [hF,hN,hM,hW,hZ,hB,hT,hQ,hgapInv,hEll]
  have hJM : M ≤ J := by dsimp [J]; linarith only [hF,hN,hR,hW,hZ,hB,hT,hQ,hgapInv,hEll]
  have hJW : W ≤ J := by dsimp [J]; linarith only [hF,hN,hR,hM,hZ,hB,hT,hQ,hgapInv,hEll]
  have hJZ : Z ≤ J := by dsimp [J]; linarith only [hF,hN,hR,hM,hW,hB,hT,hQ,hgapInv,hEll]
  have hJB : B ≤ J := by dsimp [J]; linarith only [hF,hN,hR,hM,hW,hZ,hT,hQ,hgapInv,hEll]
  have hJT : T ≤ J := by dsimp [J]; linarith only [hF,hN,hR,hM,hW,hZ,hB,hQ,hgapInv,hEll]
  have hJQ : Q ≤ J := by dsimp [J]; linarith only [hF,hN,hR,hM,hW,hZ,hB,hT,hgapInv,hEll]
  have hJGap : gap ≤ J := by dsimp [J]; linarith only [hF,hN,hR,hM,hW,hZ,hB,hT,hQ,hEll]
  have hJL : ell ≤ J := by dsimp [J]; linarith only [hF,hN,hR,hM,hW,hZ,hB,hT,hQ,hgapInv]
  exact ⟨J,hJ,hJ1,hJF,hJN,hJR,hJM,hJW,hJZ,hJB,hJT,hJQ,hJGap,hJL⟩

/-- RIEOPEN-CLOSE §3.9. The gamma weights follow from the lower
scalar, metric and lapse rows by the Raychaudhuri and wave equations. -/
private theorem incomingGamma_from_sourceRows (J W s : ℝ)
    (hJ : 0 ≤ J) (hJ1 : 1 ≤ J) (hW : 0 ≤ W) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hJGap : (1-s)⁻¹ ≤ J) (hJW : W ≤ J) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {O r f : ℝ × ℝ → ℝ} {L : ℝ},
      IsDoubleNullSolution 3 L D O r f → D ⊆ closure (interior D) →
      ∀ {p : ℝ × ℝ}, p ∈ D →
      ∀ {u v X : ℝ}, 0 < u → u ≤ 1 → 0 < v → v ≤ u → 1 ≤ X → X = u/v →
      (∀ q ∈ D, 1/4 ≤ partialV D r q) →
      0 ≤ r p → r p ≤ u → |partialU D r p| ≤ 1 → |partialV D r p| ≤ 1 →
      |partialU D (partialU D r) p| ≤ J*u →
      let A := X^s
      u^2*A ≤ W → r p*u*A ≤ J → r p^2*A ≤ W →
      |O p| ≤ J*A → |L/2| ≤ J →
      let logO := fun q => Real.log (O q)
      |partialU D logO p| ≤ J/u →
      |partialU D (partialU D logO) p| ≤ J/u^2*(1+Real.log X) →
      |partialU D (partialU D (partialU D logO)) p| ≤ J/u^3*X →
      |partialU D f p| ≤ J/u → |partialV D f p| ≤ J/u*X^(1/2:ℝ) →
      |partialU D (partialV D f) p| ≤ J/u^2*X^(1/2:ℝ) →
      |partialU D (partialU D (partialV D f)) p| ≤ J/u^3*X^(3/2:ℝ) →
      |partialU D (partialV D r) p| ≤ J*r p*A →
      |partialU D (partialU D (partialV D r)) p| ≤ J*A →
      let G := fun q => O q/partialV D r q
      let H := fun q => Real.log (G q)
      |partialU D H p| ≤ C/u ∧
      |partialU D (partialU D H) p| ≤ C/u^2*(1+Real.log X) ∧
      |partialU D (partialU D (partialU D H)) p| ≤ C/u^3*X ∧
      |partialU D (partialV D H) p| ≤ C/(u*v) ∧
      |partialU D G p| ≤ C*A/u ∧
      |partialU D (partialU D G) p| ≤ C*A/u^2*(1+Real.log X) ∧
      |partialU D (partialU D (partialU D G)) p| ≤ C*A/u^3*X ∧
      |partialU D (partialU D (partialV D G)) p| ≤ C*A/(u^2*v)*X := by
  let K := (J^2+J^2)+(4*J+16*J^3+J)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hJK : J ≤ K := by dsimp [K]; linarith only [show 0 ≤ J^2+J^2+4*J+16*J^3 by positivity]
  have hKg : 4*J ≤ K := by dsimp [K]; linarith only [show 0 ≤ J^2+J^2+16*J^3+J by positivity]
  have hKgv : 16*J^3 ≤ K := by dsimp [K]; linarith only [show 0 ≤ J^2+J^2+4*J+J by positivity]
  have hKLuv : J^2+J^2 ≤ K := le_add_of_nonneg_right (by positivity)
  obtain ⟨P,hP,HP⟩ := gamma_logU_weighted K hK
  obtain ⟨E,hE,HE⟩ := gammaCoefficient_secondU_bound J hJ
  let QG := K+P+4*J^2+(12*J^2+16*J^3*W)+E
  have hQ1 : 0 ≤ 4*J^2 := by positivity
  have hQ2 : 0 ≤ 12*J^2+16*J^3*W := by positivity
  have hQG : 0 ≤ QG := by dsimp [QG]; positivity
  obtain ⟨C,hC,HC⟩ := gamma_pureU_weighted QG hQG
  refine ⟨P+C,add_pos hP hC,?_⟩
  intro D O r f L hS hcl p hp u v X hu0 hu1 hv0 hvu hX hXeq hP4
    hr0 hrU hRu hRv hRuu A hGain hrGain hrGain2 hO hJL logO hLu hLuu hLuuu hfu hfv hfuv hfuuv
    hRuv hRuuV G H
  let Rv := partialV D r
  let coeff := fun q => r q*(partialV D f q)^2/Rv q
  have hRvPos (q : ℝ × ℝ) (hq : q ∈ D) : 0 < Rv q :=
    (by norm_num : (0:ℝ) < 1/4).trans_le (hP4 q hq)
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hLog : 0 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hX]
  have hGainJ : A*u^2 ≤ J := by rw [mul_comm]; exact hGain.trans hJW
  have hG : |G p| ≤ 4*J*A := by
    change |O p/Rv p| ≤ _
    rw [abs_div,abs_of_pos (hRvPos p hp)]
    calc
      _ ≤ (J*A)/Rv p := div_le_div_of_nonneg_right hO (hRvPos p hp).le
      _ ≤ J*A/(1/4) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (hP4 p hp)
      _ = _ := by ring
  have hHalfSquare : (X^(1/2:ℝ))^2 = X := by
    rw [← Real.rpow_mul_natCast hX0.le]
    norm_num
  have hCoeff : |coeff p| ≤ 4*J^2/v := by
    dsimp only [coeff]
    rw [abs_div,abs_mul,abs_of_nonneg hr0,abs_pow,abs_of_pos (hRvPos p hp)]
    calc
      _ ≤ u*(J/u*X^(1/2:ℝ))^2/(1/4) := by gcongr; exact hP4 p hp
      _ = _ := by rw [mul_pow,hHalfSquare,hXeq]; field_simp [hu0.ne',hv0.ne'] <;> ring
  have eqGamma : EqOn (partialV D G) (fun q => G q*coeff q) D :=
    fun q hq => gamma_partialV_of_solution (LocRi191.gtContU_solution_two hS) hq (hRvPos q hq)
  have hGv : |partialV D G p| ≤ K*A/v := by
    rw [eqGamma hp,abs_mul]
    calc
      _ ≤ (4*J*A)*(4*J^2/v) := by gcongr
      _ = (16*J^3)*A/v := by ring
      _ ≤ _ := by gcongr
  have hAbsorb : A*(1+Real.log X) ≤ K*X := by
    have hh := one_add_log_le_rpow hX (t := 1-s) (sub_pos.mpr hs1) (by linarith only [hs0])
    calc
      _ ≤ A*((1-s)⁻¹*X^(1-s)) := mul_le_mul_of_nonneg_left hh hA
      _ = (1-s)⁻¹*X := by
        change X^s*((1-s)⁻¹*X^(1-s)) = _
        rw [mul_left_comm,← Real.rpow_add hX0,show s+(1-s)=1 by ring,Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hJGap.trans hJK) hX0.le
  have hLuv : |partialU D (partialV D logO) p| ≤ K/(u*v) := by
    have eq : partialU D (partialV D logO) p = -partialU D f p*partialV D f p+(L/2)*O p := by
      linarith only [(hS.2.2.2.2.2.2 p hp).2.2.1]
    have hHalf : X^(1/2:ℝ) ≤ X := (Real.rpow_le_rpow_of_exponent_le hX (show (1/2:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one X)
    have hAX : A ≤ X := by
      calc
        A ≤ X^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hX hs1.le
        _ = X := Real.rpow_one X
    have hXX : X ≤ 1/(u*v) := (le_div_iff₀ (mul_pos hu0 hv0)).2 (by
      calc
        _ = u*u := by rw [hXeq]; field_simp
        _ ≤ 1*1 := mul_le_mul hu1 hu1 hu0.le (by norm_num)
        _ = _ := by norm_num)
    rw [eq]
    calc
      _ ≤ |partialU D f p| * |partialV D f p|+|L/2| * |O p| := by
        simpa only [abs_mul,abs_neg] using abs_add_le (-partialU D f p*partialV D f p) ((L/2)*O p)
      _ ≤ (J/u)*(J/u*X)+(J*(J*X)) := by
        gcongr
        · exact hfv.trans (mul_le_mul_of_nonneg_left hHalf (div_nonneg hJ hu0.le))
        · exact hO.trans (mul_le_mul_of_nonneg_left hAX hJ)
      _ = J^2/(u*v)+J^2*X := by rw [hXeq]; field_simp [hu0.ne',hv0.ne'] <;> ring
      _ ≤ J^2/(u*v)+J^2*(1/(u*v)) := by gcongr
      _ = (J^2+J^2)/(u*v) := by ring
      _ ≤ _ := by gcongr
  have logRows := HP hS hcl hRvPos (hJL.trans hJK) hp hu0 hu1 hv0 hvu hX hA hr0 hrU
    (hrGain.trans hJK) (hGainJ.trans hJK) hAbsorb (hG.trans (by gcongr)) hGv
    (hRu.trans (hJ1.trans hJK)) (hRv.trans (hJ1.trans hJK)) (hRuu.trans (by gcongr))
    (hLu.trans (by gcongr)) (hLuu.trans (by gcongr)) (hLuuu.trans (by gcongr)) hLuv
  have hsU' := gammaCoefficient_firstU_bound hS.2.1 (hS.2.2.2.1.of_le (by norm_num))
    (hS.2.2.2.2.1.of_le (by norm_num)) hp (B := J) hJ hu0 hv0 hA hr0 hrU hRu (hP4 p hp) hrGain2
  have hfScale : u^(-(1:ℝ)/2)*v^(-(1:ℝ)/2) = 1/u*X^(1/2:ℝ) := by
    have huPow : (u^(1/2:ℝ))^2 = u := by
      rw [← Real.rpow_mul_natCast hu0.le]
      norm_num
    rw [hXeq,Real.div_rpow hu0.le hv0.le,show -(1:ℝ)/2 = -(1/2) by ring,
      Real.rpow_neg hu0.le,Real.rpow_neg hv0.le]
    field_simp [hu0.ne',(Real.rpow_pos_of_pos hu0 (1/2:ℝ)).ne',
      (Real.rpow_pos_of_pos hv0 (1/2:ℝ)).ne']
    ring_nf
    rw [huPow]
  have hsU := hsU' (by rw [hfScale]; exact hfv.trans_eq (by ring))
    (by rw [hfScale]; exact hfuv.trans_eq (by ring)) hRuv
  have hsUU : |partialU D (partialU D coeff) p| ≤ E/(u^2*v)*X := by
    have hh := HE hS.2.1 (hS.2.2.2.1.of_le (by norm_num)) hS.2.2.2.2.1 hP4 hp
      hu0 hu1 hX hr0 hrU hrGain hGainJ (hRu.trans hJ1) hRuu hfv hfuv hfuuv hRuv hRuuV
    refine hh.trans_eq ?_
    rw [hXeq]
    field_simp [hu0.ne',hv0.ne'] <;> ring
  have hRc : ContDiffOn ℝ 3 Rv D := contDiffOn_partialV hS.2.2.2.1 hS.2.1
  have hGc : ContDiffOn ℝ 3 G D := hS.2.2.1.div hRc (fun q hq => (hRvPos q hq).ne')
  have hSc : ContDiffOn ℝ 2 coeff D :=
    ((hS.2.2.2.1.of_le (by norm_num)).mul ((contDiffOn_partialV (n := 2) hS.2.2.2.2.1 hS.2.1).pow 2)).div
      (hRc.of_le (by norm_num)) (fun q hq => (hRvPos q hq).ne')
  have hQGK : K ≤ QG := by dsimp [QG]; linarith only [hP,hQ1,hQ2,hE]
  have hQGP : P ≤ QG := by dsimp [QG]; linarith only [hK,hQ1,hQ2,hE]
  have gammaRows := HC hS.2.1 hGc hSc (fun q hq => div_pos (hS.2.2.2.2.2.1 q hq) (hRvPos q hq))
    eqGamma hp hu0 hv0 hX hA (hG.trans (by gcongr; exact hKg.trans hQGK))
    (logRows.1.trans (by gcongr)) (logRows.2.1.trans (by gcongr)) (logRows.2.2.1.trans (by gcongr))
    (hCoeff.trans (by gcongr; dsimp [QG]; linarith only [hK,hP,hQ2,hE]))
    (hsU.trans (by gcongr; dsimp [QG]; linarith only [hK,hP,hQ1,hE]))
    (hsUU.trans (by gcongr; dsimp [QG]; linarith only [hK,hP,hQ1,hQ2]))
  exact ⟨logRows.1.trans (by gcongr; linarith only [hC]),
    logRows.2.1.trans (by gcongr; linarith only [hC]),logRows.2.2.1.trans (by gcongr; linarith only [hC]),
    logRows.2.2.2.trans (by gcongr; linarith only [hC]),
    gammaRows.1.trans (by gcongr; linarith only [hP]),gammaRows.2.1.trans (by gcongr; linarith only [hP]),
    gammaRows.2.2.1.trans (by gcongr; linarith only [hP]),gammaRows.2.2.2.trans (by gcongr; linarith only [hP])⟩

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.9, U10–U11): incoming
gamma and log-gamma weights on the prescribed epsilon solution. -/
theorem rieHU_gammaIncoming_onSource {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∃ U > 0, ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let G := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
      let H := fun q => Real.log (G q)
      ∀ p ∈ D,
        let u := |p.1|
        let v := |p.2|
        let X := |p.1/p.2|
        let w := X^(c^2)
        |partialU D H p| ≤ C/u ∧
        |partialU D (partialU D H) p| ≤ C/u^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D H)) p| ≤ C/u^3*X ∧
        |partialU D (partialV D H) p| ≤ C/(u*v) ∧
        |partialU D G p| ≤ C*w/u ∧
        |partialU D (partialU D G) p| ≤ C*w/u^2*(1+Real.log X) ∧
        |partialU D (partialU D (partialU D G)) p| ≤ C*w/u^3*X ∧
        |partialU D (partialU D (partialV D G)) p| ≤ C*w/(u^2*v)*X := by
  let theta := eta/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rieBC3_firstRadialScalar_onSource hn hL ht
  obtain ⟨N,hN,UN,hUN,eN,heN,HN⟩ := rieBC3_oneNullScalar_onSource hn hL heta
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rieHU_lapseFirst_radiusSecond_onSource hn hL heta
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  obtain ⟨UJ,hUJ,HJ⟩ := rieBC3_exactConversions_onSource hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  obtain ⟨Z,hZ,UZ,hUZ,eZ,heZ,HZ⟩ := rieHU_mixedThirdScalar_onSource hn hL heta
  obtain ⟨B,hB,UB,hUB,eB,heB,HB⟩ := rieHU_secondLapse_onSource hn hL heta
  obtain ⟨T,hT,UT,hUT,eT,heT,HT⟩ := rieHU_thirdLapse_onSource hn hL heta
  let s := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 ≤ s := div_nonneg (by linarith only [hnR]) (by positivity)
  have hs1 : s < 1 := (div_lt_one (by positivity)).2 (by linarith)
  let Q := |L/2| *(M*R+M)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hgapInv : 0 ≤ (1-s)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hs1.le)
  obtain ⟨J,hJ,hJ1,hJF,hJN,hJR,hJM,hJW,hJZ,hJB,hJT,hJQ,hJGap,hJL⟩ :=
    incomingGamma_majorant F N R M W Z B T Q (1-s)⁻¹ |L/2| hF hN hR hM hW hZ hB hT hQ hgapInv (abs_nonneg _)
  obtain ⟨C,hC,HC⟩ := incomingGamma_from_sourceRows J W s hJ hJ1 hW.le hs0 hs1 hJGap hJW
  let U0 := min UF (min UN (min UR (min UM (min UJ (min UO (min UZ (min UB UT)))))))
  let e := min eF (min eN (min eR (min eM (min eZ (min eB eT)))))
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heF.2
  refine ⟨C,hC,U0,lt_min hUF (lt_min hUN (lt_min hUR (lt_min hUM
    (lt_min hUJ.1 (lt_min hUO.1 (lt_min hUZ (lt_min hUB hUT))))))),
    e,⟨lt_min heF.1 (lt_min heN.1 (lt_min heR.1 (lt_min heM
      (lt_min heZ.1 (lt_min heB.1 heT.1))))),he16'⟩,?_⟩
  intro c hc uIn hu eps he S hDB hDE hdB hdE D G H p hp u v X A
  have liftU {Z : ℝ} (h : U0 ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have he16 : eps ≤ 1/16 := (liftE he16').2.le.trans (min_le_left _ _)
  have huIn1 : -1 ≤ uIn := by
    have hcut := (show U0 ≤ UJ by simp [U0,min_le_iff]).trans hUJ.2
    linarith only [hu.1,hcut]
  have hcut : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [huIn1]
  have hc0 := (RrChainA.rrP_sourceParameterBounds hn hc).1
  have hc1 := (RrChainA.rrP_sourceParameterBounds hn hc).2
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hgap : 0 ≤ 2-c^2*(c^2+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ c^2+2 by positivity)]
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
  have hF' := HF c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _)) S hDB hDE hdB hdE
  have hN' := HN c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hR' := HR c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hM' := HM c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hChart := HJ c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16') S hDB hDE hdB hdE
  have hS := S.solutionEps
  have hZ' := HZ c hc uIn (liftU (by simp [U0,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hB' := HB c hc uIn (liftU (by simp [U0,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hT' := HT c hc uIn (liftU (by simp [U0,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hcl : D ⊆ closure (interior D) := by
    change S.domainEps ⊆ closure (interior S.domainEps)
    rw [hDE]
    exact (HO c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16')).2.2
  have huP := hpR.2.1.trans_lt (uEps_neg he.1)
  have hvP := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce huP)
  have hu0 : 0 < u := abs_pos.mpr huP.ne
  have hv0 : 0 < v := abs_pos.mpr hvP.ne
  have hu1 : u ≤ 1 := (show |p.1| ≤ |uIn| by
    rw [abs_of_neg huP,abs_of_neg hu.2]; exact neg_le_neg hpR.1).trans hcut
  have hvu : v ≤ u := by
    change |p.2| ≤ |p.1|
    rw [abs_of_neg huP,abs_of_neg hvP]
    exact neg_le_neg hpR.2.2.1
  have hXeq : X = u/v := abs_div _ _
  have hX : 1 ≤ X := by rw [hXeq,one_le_div hv0]; exact hvu
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
    change (p.1,t) ∈ S.domainEps
    rw [hDE]
    exact ⟨hpR.1,hpR.2.1,ht'.1,ht'.2.trans hpR.2.2.2⟩
  let r := S.radiusEps
  let f := S.phiEps
  let O := S.OmegaEpsSq
  let logO := fun q => Real.log (O q)
  let Rv := partialV D r
  let coeff := fun q => r q*(partialV D f q)^2/Rv q
  have hP4 (q : ℝ × ℝ) (hq : q ∈ D) : 1/4 ≤ Rv q := (hM' q hq).2.2.1.1
  have hRvPos (q : ℝ × ℝ) (hq : q ∈ D) : 0 < Rv q := (by norm_num : (0:ℝ)<1/4).trans_le (hP4 q hq)
  have hRv : |Rv p| ≤ 1 := by
    rw [abs_of_pos (hRvPos p hp)]
    exact (hM' p hp).2.2.1.2.trans (by norm_num)
  have hRu : |partialU D r p| ≤ 1 := by
    have hh := (hM' p hp).2.2.2.1
    rw [abs_of_nonpos (by linarith only [hh.1])]
    exact hh.2.trans (by norm_num)
  have hr0 := (hdE.1 p hp).1
  have hrU : r p ≤ u := by
    have hz := (hdE.1 _ (hseg p.1 ⟨le_rfl,hpR.2.2.1⟩)).2.mpr rfl
    have hh := (Prio7.r63b5_radiusFromOutgoing hS.2.1 (hS.2.2.2.1.of_le (by norm_num))
      hpR.2.2.1 hseg hz (fun t ht' => (hM' _ (hseg t ht')).2.2.1)).2
    change r p ≤ (3/4)*(p.2-p.1) at hh
    rw [show u = -p.1 from abs_of_neg huP]
    linarith only [hh,huP,hvP]
  have hGain : u^2*A ≤ W := by
    have hh := HW c eps uIn (c^2) hc le_rfl hc1.le he.1 he16 huIn1 p hpR u hu0.le le_rfl
    exact hh.trans (mul_le_of_le_one_right hW.le (Real.rpow_le_one (abs_nonneg _) hcut hgap))
  have hrGain : r p*u*A ≤ J := by
    calc
      _ ≤ u*u*A := by gcongr
      _ = u^2*A := by ring
      _ ≤ J := hGain.trans hJW
  have hrGain2 : r p^2*A ≤ W := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hrU 2) hA).trans hGain
  have hO : |O p| ≤ J*A := (hM' p hp).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hJM hA)
  have hLu : |partialU D logO p| ≤ J/u :=
    (hR' p hp).1.trans (div_le_div_of_nonneg_right hJR hu0.le)
  have hLuu : |partialU D (partialU D logO) p| ≤ J/u^2*(1+Real.log X) :=
    (hB' p hp).1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hJB (by positivity))
      (by linarith only [Real.log_nonneg hX]))
  have hLuuu : |partialU D (partialU D (partialU D logO)) p| ≤ J/u^3*X :=
    (hT' p hp).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hJT (by positivity)) hX0.le)
  have hRuu : |partialU D (partialU D r) p| ≤ J*u :=
    (hR' p hp).2.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le).trans
      (mul_le_mul_of_nonneg_right hJR hu0.le))
  have hRuv : |partialU D (partialV D r) p| ≤ J*r p*A := by
    have hh := (hS.2.2.2.2.2.2 p hp).2.1
    have eq : partialU D (partialV D r) p = (L/2)*O p*r p := by linarith only [hh]
    rw [eq,abs_mul,abs_mul,abs_of_nonneg hr0]
    calc
      _ ≤ |L/2| *(M*A)*r p := by gcongr; exact (hM' p hp).2.2.2.2.1
      _ = (|L/2| * M)*r p*A := by ring
      _ ≤ _ := by
        have hQ' : |L/2| *M ≤ Q := by
          dsimp only [Q]
          gcongr
          exact le_add_of_nonneg_left (mul_nonneg hM.le hR.le)
        gcongr
        exact hQ'.trans hJQ
  have hRuuV : |partialU D (partialU D (partialV D r)) p| ≤ J*A := by
    have hOu : |partialU D O p| ≤ M*R*A/u := by
      rw [(squaredLapse_pureU_jets hS.2.1 (hS.2.2.1.of_le (by norm_num))
        hS.2.2.2.2.2.1 hp).1,abs_mul]
      calc
        _ ≤ (M*A)*(R/u) := mul_le_mul (hM' p hp).2.2.2.2.1 (hR' p hp).1 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    rw [(radius_secondU_transport_equation hS hcl hp).1,abs_mul]
    calc
      _ ≤ |L/2| *(|partialU D O p| *r p+|O p| *|partialU D r p|) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hr0' : 0 ≤ r p := hr0
        simpa only [abs_mul,abs_of_nonneg hr0'] using abs_add_le (partialU D O p*r p) (O p*partialU D r p)
      _ ≤ |L/2| *((M*R*A/u)*u+(M*A)*1) := by
        gcongr
        exact (hM' p hp).2.2.2.2.1
      _ = Q*A := by rw [div_mul_cancel₀ _ hu0.ne']; dsimp only [Q]; ring
      _ ≤ _ := by gcongr
  have hfJ := (hChart.2.2.1 S.phiEps (by simp)).2 p hp
  have hnJ  := hChart.2.2.2 p hp
  have hP0 : 0 < partialV D S.radiusEps p := hRvPos p hp
  have hP1 : partialV D S.radiusEps p ≤ 1 := (hM' p hp).2.2.1.2.trans (by norm_num)
  obtain ⟨hNu,hNuv,_⟩ := hN' p hp
  rw [hnJ.1] at hNu
  have scalarWeight : |p.1*p.2|^(-1/2:ℝ) = 1/u*X^(1/2:ℝ) := by
    have huPow : (u^(1/2:ℝ))^2 = u := by
      rw [← Real.rpow_mul_natCast hu0.le]
      norm_num
    have habs : |p.1*p.2| = u*v := abs_mul _ _
    rw [habs,hXeq,Real.div_rpow hu0.le hv0.le,Real.mul_rpow hu0.le hv0.le,
      show (-1/2:ℝ) = -(1/2:ℝ) by ring,Real.rpow_neg hu0.le,Real.rpow_neg hv0.le]
    field_simp [hu0.ne',(Real.rpow_pos_of_pos hu0 (1/2:ℝ)).ne',
      (Real.rpow_pos_of_pos hv0 (1/2:ℝ)).ne']
    ring_nf
    rw [huPow]
  have hVb := (hF' p hp).trans_eq (show F*|p.1*p.2|^(-1/2:ℝ) =
    F/u *X^(1/2:ℝ) by rw [scalarWeight]; ring)
  have hVb' : |partialV D S.phiEps p| ≤ F/|p.1| *X^(1/2:ℝ) := by
    rw [hfJ.2.1,abs_div,abs_of_pos hP0] at hVb
    exact ((div_le_iff₀ hP0).mp hVb).trans (mul_le_of_le_one_right (by positivity) hP1)
  have hMixed : |partialU D (partialV D S.phiEps) p| ≤ N/|p.1|^2*X^(1/2:ℝ) := by
    rw [hnJ.2.1,abs_div,abs_of_pos hP0] at hNuv
    rw [partialU_partialV_comm (hS.2.2.2.2.1.of_le (by norm_num)) hS.2.1 hp (hcl hp)]
    exact ((div_le_iff₀ hP0).mp hNuv).trans (mul_le_of_le_one_right (by positivity) hP1)
  have hfu : |partialU D f p| ≤ J/u := hNu.trans (div_le_div_of_nonneg_right hJN hu0.le)
  have hfv : |partialV D f p| ≤ J/u*X^(1/2:ℝ) :=
    hVb'.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hJF hu0.le) (by positivity))
  have hfuv : |partialU D (partialV D f) p| ≤ J/u^2*X^(1/2:ℝ) :=
    hMixed.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hJN (by positivity)) (by positivity))
  have hfuuv : |partialU D (partialU D (partialV D f)) p| ≤ J/u^3*X^(3/2:ℝ) :=
    (hZ' p hp).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hJZ (by positivity)) (by positivity))
  have hAS : X^(s) = A := by change X^s = X^(c^2); rw [show c^2 = s from hc]
  have hGSource := HC hS hcl hp hu0 hu1 hv0 hvu hX hXeq hP4 hr0 hrU hRu hRv hRuu
    (by rw [hAS]; exact hGain) (by rw [hAS]; exact hrGain) (by rw [hAS]; exact hrGain2)
    (by rw [hAS]; exact hO) (hJL) hLu hLuu hLuuu hfu hfv hfuv hfuuv
    (by rw [hAS]; exact hRuv) (by rw [hAS]; exact hRuuV)
  simpa only [hAS] using hGSource

end CriticalCollapse.RiEps
