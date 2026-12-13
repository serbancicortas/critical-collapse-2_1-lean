module

public import CriticalCollapse.Proofs.RrChainB.CurveSourceScalarBounds
public import CriticalCollapse.Proofs.RrChainB.CurveScalarChartFlux
public import CriticalCollapse.Proofs.Rrx294.ParameterIndex

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem MiscBGB DoubleNull EpsChainB

/-- RR-64-A (B3) for the prescribed Region I development. The inverse
curve parametrization and the actual power-chart Jacobian give the
pointwise and integrated outgoing residual with source-uniform constants. -/
theorem rr64A_sourceCurveScalarFlux {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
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
        let x := ce^2
        let m := 1/(2*(1-x))
        let eₘ := m*(4*m-1)/(6*m-1)
        let V := fun u => negativePowerChart (1-x) (vCurve ce L u)
        let out := fun z =>
          let v := negativePowerChart (1-x)⁻¹ z
          let p := (uCurve ce L v,v)
          (2*m*|z|^(2*m-1))*(partialV G φ p-partialV S F p)
        (∀ z ∈ Icc (V uIn) (V a), |out z| ≤ C*|z|^eₘ) ∧
        ∀ u ∈ Icc uIn a, ∀ z ∈ Icc (V u) (V a),
          (∫ w in V u..z, (out w)^2) ≤ C*|u|^(2+(4*m-1)/(4*m^2)) := by
  intro d uA
  obtain ⟨A,hA,U₀,hU₀,e₀,he₀,H₀⟩ := rr64A_sourceCurveScalarBounds hn hL
  obtain ⟨Klo,hKlo,Khi,_,HK⟩ := Rrx294.rrP_uniformCurveCoefficient hn hL
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨C,hC,HC⟩ := rr64A_uniformCurveScalarChartFlux
    (N := (n:ℝ)) (Khi := Khi) (by linarith only [hnR]) hKlo hA.le
  let U := min U₀ (1/2:ℝ)
  let e₁ := min (1/16:ℝ) (1/(200*(n:ℝ)^2))
  let e := min e₀ e₁
  refine ⟨C,hC,U,lt_min hU₀ (by norm_num),e,lt_min he₀ (by dsimp only [e₁]; positivity),?_⟩
  intro c hc uIn hu eps he a G ce S
  have hAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1,min_le_left U uA]
  have hu1 : -1 < uIn := by
    have h := hAbs.trans (min_le_right U₀ (1/2:ℝ))
    rw [abs_of_neg hu.2] at h
    linarith only [h]
  have hua : uIn < a := ((bn01_between_iff hu.2 hu1 he.1).mpr
    (he.2.trans_le (min_le_right _ _))).1
  have ha := uEps_neg he.1
  have he₁ : eps ≤ e₁ := he.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have he16 : eps ≤ 1/16 := he₁.trans (min_le_left _ _)
  have heN : eps ≤ 1/(200*(n:ℝ)^2) := he₁.trans (min_le_right _ _)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hPar := Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16
  have hxlo : 3/4 ≤ ce^2 := hPar.2.2.2.1.le
  have hx : ce^2 < 1 := hPar.2.2.2.2.1.trans_lt hc1
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hxlo])
  have hIndex : 1/(2*(1-ce^2)) = nEps n eps := by
    have hd : d = 1-1/(2*(n:ℝ)) := by dsimp only [d]; field_simp
    dsimp only [ce,cEps,nEps]
    rw [mul_pow,hc,hd]
  obtain ⟨_,hmLo,hmHi⟩ := Rrx294.rrP_realIndex hn he.1.le he16
  have hLoss : 4*(n:ℝ)^2*eps ≤ 1/50 := by
    have h := (le_div_iff₀ (by positivity : 0 < 200*(n:ℝ)^2)).1 heN
    linarith only [h]
  have hm : 15/4 ≤ 1/(2*(1-ce^2)) := by rw [hIndex]; linarith only [hnR,hmLo,hLoss]
  have hmN : 1/(2*(1-ce^2)) ≤ n := by rw [hIndex]; exact hmHi
  have hK : Klo ≤ Riid288.curveK ce L ∧ Riid288.curveK ce L ≤ Khi := by
    simpa only [Riid288.curveK,curveCoeffEps,zEps,zC,Real.rpow_eq_pow,ce]
      using HK c eps hc he.1.le he16
  have hu₀ : uIn ∈ Ico (-(min U₀ uA)) (0:ℝ) :=
    ⟨(neg_le_neg (min_le_min_right _ (min_le_left U₀ (1/2:ℝ)))).trans hu.1,hu.2⟩
  have he₀' : eps ∈ Ioo 0 (min e₀ (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  obtain ⟨Ω,r,φ,hSol,hData,hTrace,hS,hReg,HR⟩ := H₀ c hc uIn hu₀ eps he₀'
  refine ⟨Ω,r,φ,hSol,hData,hTrace,?_⟩
  let θC := fun v => Real.sqrt (r (uCurve ce L v,v))*partialV G φ (uCurve ce L v,v) /
    partialV G r (uCurve ce L v,v)
  let F := phiA ce L θC (fun u => φ (u,vCurve ce L u))
  let f := fun p => partialV G φ p-partialV S F p
  have hcv : vCurveEps c L eps = vCurve ce L := Eps290.vCurveEps_eq_vCurve c L eps
  simp only [hcv] at HR
  have hGmap : (fun u => (u,vCurve ce L u)) '' Icc uIn a ⊆ G := by
    rintro _ ⟨u,hu,rfl⟩
    exact (HR u hu).1
  have hSmap : (fun u => (u,vCurve ce L u)) '' Icc uIn a ⊆ S := by
    rintro _ ⟨u,hu,rfl⟩
    have hu0 := hu.2.trans_lt ha
    exact ⟨hu,le_rfl,
      (Riixi300.xi_vCurve_le_iff_le_uCurve hce hL hu0
        (Riixi300.xi_vCurve_neg_of_neg hce hL ha)).2
        ((Riid288.uCurve_vCurve (sq_pos_of_ne_zero hce) hL ha).symm ▸ hu.2)⟩
  have hFcont : ContinuousOn f ((fun u => (u,vCurve ce L u)) '' Icc uIn a) := by
    have hφ : ContDiffOn ℝ 1 φ G := hSol.2.2.2.2.1.of_le (by norm_num)
    have hF : ContDiffOn ℝ 1 F S := hReg.of_le (by norm_num)
    exact ((contDiffOn_partialV (n := 0) hφ hSol.2.1).continuousOn.mono hGmap).sub
      ((contDiffOn_partialV (n := 0) hF hS).continuousOn.mono hSmap)
  exact HC hce hx hL hua.le ha hK.1 hK.2 hm hmN hFcont (fun u hu => (HR u hu).2.2.2.1)

end CriticalCollapse.RrChainB
