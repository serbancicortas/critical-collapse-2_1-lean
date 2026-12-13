module

public import CriticalCollapse.Proofs.RrChainB.CurveBasicData
public import CriticalCollapse.Proofs.RrChainB.CurveScalarClosedWeights
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem MiscBGB

/-- RR-64-A (B2) for the prescribed perturbed Region I development.
The source curve data determine the actual approximate profile and both
weighted discrepancies on the closed first strip. -/
theorem rr64A_sourceCurveScalarBounds {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
    let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps (Real.sqrt d) L 0)^(-4/7:ℝ)
    ∃ C > 0, ∃ U > 0, ∃ e > 0,
    ∀ c : ℝ, c^2 = d →
    ∀ uIn ∈ Ico (-(min U uA)) (0:ℝ),
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let G := regionIEps uIn a c L eps
      let ce := cEps c eps
      let S : Set (ℝ × ℝ) := {p | p.1 ∈ Icc uIn a ∧
        p.2 ∈ Icc (vCurve ce L p.1) (vCurve ce L a)}
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 L G Ω r φ ∧
        HasCenterData G (phiCenterLog ce) Ω r φ ∧
        (∀ v, (a,v) ∈ G →
          r (a,v) = bgSourceRadius hn hL uIn (a,v) ∧
          φ (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hL uIn (a,v))) ∧
        let θC := fun v => Real.sqrt (r (uCurve ce L v,v))*partialV G φ (uCurve ce L v,v) /
          partialV G r (uCurve ce L v,v)
        let F := phiA ce L θC (fun u => φ (u,vCurve ce L u))
        UniqueDiffOn ℝ S ∧ ContDiffOn ℝ 2 F S ∧
        ∀ u ∈ Icc uIn a,
          let p := (u,vCurveEps c L eps u)
          let X := |u|
          let Y := |p.2|
          let α := alphaEps c eps
          p ∈ G ∧ F p = φ p ∧
          |partialV G φ p-partialV S F p| ≤ C*X^(2-α)*|partialV G φ p| ∧
          |partialV G φ p-partialV S F p| ≤ C*X^(3/2-α)*Y^(-1/2:ℝ) ∧
          |partialU G φ p-partialU S F p| ≤ C*X^(1-α)*Real.sqrt (Y/X) ∧
          |partialU G φ p-partialU S F p| ≤ C*X^(1-α) := by
  intro d uA
  obtain ⟨A,hA,U₀,hU₀,e₀,he₀,H₀⟩ := rr64A_sourceCurveBasicData hn hL
  obtain ⟨_,_,K,hK,HK⟩ := Rrx294.rrP_uniformCurveCoefficient hn hL
  let B := 2*A+K
  let J := 4*(A+1)
  let C := 3*(B+J+B*J)*(1+A)
  let σ := (4*A+1)⁻¹
  let N := (2:ℝ)*n
  let U := min U₀ (min (1/2:ℝ) (σ^N))
  let eP := min (1/16:ℝ) (1/(16*(1+|Real.log |L|/Real.log 4|)))
  let e := min e₀ eP
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hN : 0 < N := mul_pos (by norm_num) (by exact_mod_cast (show 0 < n by omega))
  refine ⟨C,by dsimp [C,B,J]; positivity,U,
    lt_min hU₀ (lt_min (by norm_num) (Real.rpow_pos_of_pos hσ _)),e,
    lt_min he₀ (by dsimp [eP]; positivity),?_⟩
  intro c hc uIn hu eps he a G ce S
  have huU : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1,min_le_left U uA]
  have huCut (T : ℝ) (hUT : U ≤ T) : uIn ∈ Ico (-(min T uA)) (0:ℝ) :=
    ⟨(neg_le_neg (min_le_min_right _ hUT)).trans hu.1,hu.2⟩
  have hU1 : U ≤ 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans (by norm_num)
  have hu1 : -1 < uIn := by
    have h := huU.trans ((min_le_right U₀ _).trans (min_le_left (1/2:ℝ) (σ^N)))
    rw [abs_of_neg hu.2] at h
    linarith only [h]
  have ha := uEps_neg he.1
  have hua : uIn < a := ((bn01_between_iff hu.2 hu1 he.1).mpr
    (he.2.trans_le (min_le_right _ _))).1
  have heP : eps ∈ Ioc 0 eP := ⟨he.1,he.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have he16 : eps ≤ 1/16 := heP.2.trans (min_le_left _ _)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hPar := Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16
  have hxlo : 3/4 ≤ ce^2 := hPar.2.2.2.1.le
  have hxle : ce^2 ≤ c^2 := hPar.2.2.2.2.1
  have hxhi : ce^2 < 1 := hxle.trans_lt hc1
  have hβ : N⁻¹ ≤ 2-alphaC ce := by
    change N⁻¹ ≤ 2-ce^2*(ce^2+1)
    have hDiff : 1/N ≤ 1-ce^2 := by
      rw [one_div]
      have hRole : d = 1-N⁻¹ := by dsimp only [d,N]; field_simp [hN.ne']
      linarith only [hc,hRole,hxle]
    rw [one_div] at hDiff
    nlinarith only [hDiff,mul_nonneg (sub_nonneg.mpr hxhi.le) (show 0 ≤ ce^2+1 by positivity)]
  have hK' : Riid288.curveK ce L ≤ K := by
    simpa only [Riid288.curveK,curveCoeffEps,zEps,zC,Real.rpow_eq_pow,ce] using (HK c eps hc he.1.le he16).2
  obtain ⟨Ω,r,φ,hSol,hData,hTrace,H⟩ := H₀ c hc uIn (huCut U₀ (min_le_left _ _)) eps
    ⟨he.1,he.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  have hcv : vCurveEps c L eps = vCurve ce L := Eps290.vCurveEps_eq_vCurve c L eps
  have hα : alphaEps c eps = alphaC ce := rfl
  have hRows (u : ℝ) (hu' : u ∈ Icc uIn a) := H u hu'
  simp only [hcv] at hRows
  have hSolR : ContDiffOn ℝ 2 r G := hSol.2.2.2.1.of_le (by norm_num)
  have hSolF : ContDiffOn ℝ 2 φ G := hSol.2.2.2.2.1.of_le (by norm_num)
  obtain ⟨hS,hReg,HR⟩ := rr64A_closedCurveScalarBounds hxlo hxhi hL hua ha hA.le hK'
    hSol.2.1 hSolR hSolF (fun u hu' => by
      obtain ⟨hp,_,_,_,hf,_,hr,_,hv,hrlo,_,_,_,_⟩ := hRows u hu'
      have hu0 := hu'.2.trans_lt ha
      have hX : 0 < |u| := abs_pos.mpr hu0.ne
      have hXU : |u| ≤ U := (show |u| ≤ |uIn| by
        rw [abs_of_neg hu0,abs_of_neg hu.2]
        exact neg_le_neg hu'.1).trans huU
      have hX1 := hXU.trans hU1
      have hY := ((rr64A_sourceCurveCutoff hn hL).2 c hc uIn (huCut 1 hU1) eps heP u hu').2
      rw [hcv] at hY
      have hSmall : |u|^(2-alphaC ce) ≤ σ := by
        calc
          _ ≤ |u|^N⁻¹ := Real.rpow_le_rpow_of_exponent_ge hX hX1 hβ
          _ ≤ (σ^N)^N⁻¹ := Real.rpow_le_rpow hX.le
            (hXU.trans ((min_le_right _ _).trans (min_le_right _ _))) (inv_nonneg.mpr hN.le)
          _ = σ := by rw [← Real.rpow_mul hσ.le,mul_inv_cancel₀ hN.ne',Real.rpow_one]
      have hAs : A*σ ≤ 1/4 := by
        dsimp only [σ]
        rw [← div_eq_mul_inv]
        exact (div_le_iff₀ (by positivity)).2 (by linarith)
      have hν : 1/4 ≤ partialV G r (u,vCurve ce L u) := by
        have E := (abs_le.mp hv).1
        change -(A*|u|^(2-alphaC ce)) ≤ partialV G r (u,vCurve ce L u)-1/2 at E
        have M := mul_le_mul_of_nonneg_left hSmall hA.le
        linarith only [E,M,hAs]
      have hrpos : 0 < r (u,vCurve ce L u) := (div_pos hX hA).trans_le hrlo
      refine ⟨hp,hrpos,hX1,hY.trans (by linarith only [hX]),hν,hr,hv,hf⟩)
  refine ⟨Ω,r,φ,hSol,hData,hTrace,hS,hReg,?_⟩
  intro u hu' p X Y α
  obtain ⟨hp,_⟩ := hRows u hu'
  simpa only [p,X,Y,α,hcv,hα] using And.intro hp (HR u hu')

end CriticalCollapse.RrChainB
