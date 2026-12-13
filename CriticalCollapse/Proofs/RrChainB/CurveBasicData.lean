module

public import CriticalCollapse.Proofs.RrChainB.CurveRadius
public import CriticalCollapse.Proofs.RrChainB.CurveScalarData
public import CriticalCollapse.Proofs.RrChainB.CurveThetaFlux
public import CriticalCollapse.Proofs.RrChainB.CurveThetaSlope

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData Elem MiscBGB RrChainA

/-- Graph node RR-64-A, part A (RR-64A-CLOSE §2.1). All basic curve data
hold on one prescribed clipped development, including the squared scalar
flux and its product with the slope of the matching curve. -/
theorem rr64A_sourceCurveBasicData {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
    let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps (Real.sqrt d) L 0)^(-4/7:ℝ)
    ∃ C > 0, ∃ U > 0, ∃ e > 0,
    ∀ c : ℝ, c^2 = d →
    ∀ uIn ∈ Ico (-(min U uA)) (0:ℝ),
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let G := regionIEps uIn a c L eps
      let ce := cEps c eps
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 L G Ω r φ ∧
        HasCenterData G (phiCenterLog ce) Ω r φ ∧
        (∀ v, (a,v) ∈ G →
          r (a,v) = bgSourceRadius hn hL uIn (a,v) ∧
          φ (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hL uIn (a,v))) ∧
        ∀ u ∈ Icc uIn a,
          let p := (u,vCurveEps c L eps u)
          let X := |u|
          let Y := |p.2|
          let s := Real.sqrt (Y/X)
          let x := ce^2
          let α := x*(x+1)
          let g := Ω p/partialV G r p
          let Q := r p*(partialV G φ p)^2/partialV G r p
          p ∈ G ∧
          |φ p-(-ce*Real.log X-2*ce*Real.log ((1+s)/2))| ≤ C*X^(2-α+(x+1)/2) ∧
          |partialU G φ p-(ce/X)*(1-s)| ≤ C*X^(1-α+(x+1)/2) ∧
          |partialU G φ p-ce/X| ≤ C*X^(1-α) ∧
          |partialV G φ p-ce/(Y+Real.sqrt (X*Y))| ≤ C*X^(1-α) ∧
          |Q-x/Y| ≤ C*X^(2-α)/Y ∧
          |r p-(X-Y)/2| ≤ C*X^3 ∧
          |partialU G r p+1/2| ≤ C*X^2 ∧
          |partialV G r p-1/2| ≤ C*X^(2-α) ∧
          X/C ≤ r p ∧ r p ≤ C*X ∧
          |Real.log g-(Real.log 2-2*x*Real.log (4*s))| ≤ C*X^(2-α) ∧
          |g/((4/|L|)*X^(-α))-1| ≤ C*X^(2-α) ∧
          |-(derivWithin (vCurveEps c L eps) (Icc uIn a) u)*Q+(x+α)/X| ≤ C*X^(1-α) := by
  intro d uA
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rr64A_sourceCurveRadiusGamma hn hL
  obtain ⟨S,hS,US,hUS,eS,heS,HS⟩ := rr64A_sourceCurveScalarData hn hL
  obtain ⟨_,_,U₀,hU₀,e₀,he₀,_,H₀⟩ := r63b3_source hn hL
  obtain ⟨_,_,Kmax,hKmax,HK⟩ := Rrx294.rrP_uniformCurveCoefficient hn hL
  let eP := min (1/16:ℝ) (1/(16*(1+|Real.log |L|/Real.log 4|)))
  let U := min (1/2:ℝ) (min (min UR US) U₀)
  let e := min eP (min (min eR eS) e₀)
  let A := R+S
  let B := Real.sqrt Kmax
  let F := 2*((2*A+B)*(1+(A+B))^2+(A+B)*(2+(A+B))+2*A)
  let C := A+3*F
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hRC : R ≤ C := by dsimp only [C,A]; linarith only [hS,hF]
  have hSC : S ≤ C := by dsimp only [C,A]; linarith only [hR,hF]
  have hFC : F ≤ C := by dsimp only [C]; linarith only [hA,hF]
  have hC : 0 < C := hR.trans_le hRC
  refine ⟨C,hC,U,lt_min (by norm_num) (lt_min (lt_min hUR hUS) hU₀),
    e,lt_min (by dsimp [eP]; positivity) (lt_min (lt_min heR heS) he₀),?_⟩
  intro c hc uIn hu eps he a G ce
  have hU1 : U ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hUtail := min_le_right (1/2:ℝ) (min (min UR US) U₀)
  have hEtail := he.2.trans_le ((min_le_left _ _).trans (min_le_right eP (min (min eR eS) e₀)))
  have uMono {W : ℝ} (hW : U ≤ W) : uIn ∈ Ico (-(min W uA)) 0 :=
    ⟨(neg_le_neg (min_le_min_right _ hW)).trans hu.1,hu.2⟩
  have eMono {E : ℝ} (hE : e ≤ E) : eps ∈ Ioo 0 (min E (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ hE)⟩
  have hAbs : |uIn| ≤ U := by
    rw [abs_of_neg hu.2]
    linarith only [hu.1,min_le_left U uA]
  have hIn1 : -1 < uIn := by
    have H := hAbs.trans (min_le_left (1/2:ℝ) (min (min UR US) U₀))
    rw [abs_of_neg hu.2] at H
    linarith only [H]
  have hua : uIn < a := ((bn01_between_iff hu.2 hIn1 he.1).mpr
    (he.2.trans_le (min_le_right _ _))).1
  have ha : a < 0 := uEps_neg he.1
  have heP : eps ∈ Ioc 0 eP := ⟨he.1,he.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have he16 := heP.2.trans (min_le_left _ _)
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hPar := Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16
  have hxlo : 3/4 ≤ ce^2 := hPar.2.2.2.1.le
  have hxhi : ce^2 ≤ 1 := hPar.2.2.2.2.1.trans hc1.le
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hxlo])
  have hCurve (u : ℝ) (huC : u ∈ Icc uIn a) :=
    (rr64A_sourceCurveCutoff hn hL).2 c hc uIn (uMono hU1) eps heP u huC
  have hEnd : a < vCurveEps c L eps a := by
    have H := (hCurve a ⟨hua.le,le_rfl⟩).2
    rw [abs_of_neg ha,abs_of_neg (vCurveEps_neg c L eps a hL hce ha)] at H
    linarith only [ha,H]
  obtain ⟨Ω,r,φ,hSol,hData,hTrace,H⟩ := H₀ c hc uIn hu.2
    (hAbs.trans (hUtail.trans (min_le_right _ _))) eps he.1 (hEtail.trans_le (min_le_right _ _)) hua
  obtain ⟨O₁,r₁,φ₁,hSol₁,hData₁,hTrace₁,H₁⟩ := HR c hc
    uIn (uMono (hUtail.trans ((min_le_left _ _).trans (min_le_left _ _)))) eps
    (eMono ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  obtain ⟨O₂,r₂,φ₂,hSol₂,hData₂,hTrace₂,H₂⟩ := HS c hc
    uIn (uMono (hUtail.trans ((min_le_left _ _).trans (min_le_right _ _)))) eps
    (eMono ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hCone (v : ℝ) (hv : v ∈ Icc a (vCurveEps c L eps a)) : (a,v) ∈ G :=
    ⟨hua.le,le_rfl,hv.1,hv.2⟩
  have hPos (p : ℝ × ℝ) (hp : p ∈ G) : 1/4 ≤ partialV G r p :=
    (H p hp).2.2.2.1
  have eqFields {O T P : ℝ × ℝ → ℝ}
      (hs : IsDoubleNullSolution 3 L G O T P) (hd : HasCenterData G (phiCenterLog ce) O T P)
      (ht : ∀ v, (a,v) ∈ G →
        T (a,v) = bgSourceRadius hn hL uIn (a,v) ∧
        P (a,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hL uIn (a,v))) :
      ∀ p ∈ G, O p = Ω p ∧ T p = r p ∧ P p = φ p :=
    r63b4_prescribedRegionI_eq hL ha hua.le hEnd hs hSol hd hData
      (fun v hv => (ht v (hCone v hv)).1.trans (hTrace v (hCone v hv)).1.symm)
      (fun v hv => (ht v (hCone v hv)).2.trans (hTrace v (hCone v hv)).2.symm)
      (fun v hv => lt_of_lt_of_le (by norm_num) (hPos _ (hCone v hv)))
  have heq₁ := eqFields hSol₁ hData₁ hTrace₁
  have heq₂ := eqFields hSol₂ hData₂ hTrace₂
  have hrEq : EqOn r₁ r G := fun p hp => (heq₁ p hp).2.1
  have hφEq : EqOn φ₂ φ G := fun p hp => (heq₂ p hp).2.2
  refine ⟨Ω,r,φ,hSol,hData,hTrace,?_⟩
  intro u huC p X Y s x α g Q
  obtain ⟨hp,hYhalf⟩ := hCurve u huC
  obtain ⟨_,hr,hru,hrv,hrl,hrh,hg,hg'⟩ := H₁ u huC
  obtain ⟨_,hφ,hφu,hφu',hφv⟩ := H₂ u huC
  have hruEq := partialU_congr hrEq hp
  have hrvEq := partialV_congr hrEq hp
  have hφuEq := partialU_congr hφEq hp
  have hφvEq := partialV_congr hφEq hp
  have hOEq := (heq₁ p hp).1
  dsimp only [G,a,p] at hruEq hrvEq hφuEq hφvEq hOEq
  rw [hruEq] at hru
  rw [hrvEq] at hrv hg hg'
  rw [hOEq] at hg hg'
  rw [hφuEq] at hφu hφu'
  rw [hφvEq] at hφv
  simp only [hrEq hp] at hr hrl hrh
  simp only [hφEq hp] at hφ
  have hu0 := huC.2.trans_lt ha
  have hX : 0 < X := abs_pos.mpr hu0.ne
  have hX1 : X ≤ 1 := by dsimp only [X]; rw [abs_of_neg hu0]; linarith only [huC.1,hIn1]
  have hv := vCurveEps_neg c L eps u hL hce hu0
  have hY : 0 < Y := abs_pos.mpr hv.ne
  have hK : 0 < curveCoeffEps c L eps := rrP_curveCoefficient_pos hL
  have hYK : Y = curveCoeffEps c L eps*X^(x+2) := by
    change |vCurveEps c L eps u| = _
    rw [abs_of_neg hv,rrP_curveFormula hce,neg_neg]
  have hSform : s = Real.sqrt (curveCoeffEps c L eps)*X^((x+1)/2) := by
    have hQuot : Y/X = curveCoeffEps c L eps*X^(x+1) := by
      rw [hYK,show x+2 = x+1+1 by ring,Real.rpow_add hX,Real.rpow_one]
      field_simp
    dsimp only [s]
    rw [hQuot,Real.sqrt_mul hK.le,Real.sqrt_eq_rpow (X^(x+1)),← Real.rpow_mul hX.le]
    congr 1
    ring
  have hs : s ≤ B*X^(2-α) := by
    rw [hSform]
    exact mul_le_mul (Real.sqrt_le_sqrt (HK c eps hc he.1.le he16).2)
      (Real.rpow_le_rpow_of_exponent_ge hX hX1 (by
        have H := (rr64A_curveMargins hxlo hxhi).1
        change 2-x*(x+1) ≤ (x+1)/2
        linarith only [H])) (by positivity) hB
  have hcAbs : |ce| ≤ 1 := (sq_le_sq₀ (abs_nonneg ce) zero_le_one).mp (by simpa using hxhi)
  have hα : 0 ≤ α := by dsimp only [α,x]; positivity
  have hα2 : α ≤ 2 := by
    change x*(x+1) ≤ 2
    nlinarith only [hxhi,mul_nonneg (sub_nonneg.mpr hxhi) (show 0 ≤ x+1 by positivity)]
  have liftBound {b w M : ℝ} (hb : b ≤ M) (hw : 0 ≤ w) {t : ℝ} (ht : t ≤ b*w) : t ≤ M*w :=
    ht.trans (mul_le_mul_of_nonneg_right hb hw)
  have hRA : R ≤ A := by dsimp only [A]; linarith only [hS]
  have hSA : S ≤ A := by dsimp only [A]; linarith only [hR]
  have hQ := rr64A_curveThetaFlux hX hX1 hY (by linarith only [hYhalf,hX]) hcAbs hα hα2
    (hPos p hp) hA.le hB hs (liftBound hRA (by positivity) hr)
    (liftBound hRA (by positivity) hrv) (liftBound hSA (by positivity) hφv)
  have hSlope := (rr64A_curveThetaSlope hL hce hu0 (uniqueDiffOn_Icc hua u huC) hQ).2
  refine ⟨hp,liftBound hSC (by positivity) hφ,liftBound hSC (by positivity) hφu,
    liftBound hSC (by positivity) hφu',liftBound hSC (by positivity) hφv,?_,
    liftBound hRC (by positivity) hr,liftBound hRC (by positivity) hru,
    liftBound hRC (by positivity) hrv,(div_le_div_of_nonneg_left hX.le hR hRC).trans hrl,
    liftBound hRC hX.le hrh,liftBound hRC (by positivity) hg,liftBound hRC (by positivity) hg',?_⟩
  · exact hQ.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hFC (by positivity)) hY.le)
  · refine liftBound ?_ (by positivity) hSlope
    change (x+2)*F ≤ A+3*F
    nlinarith only [mul_le_mul_of_nonneg_right (show x+2 ≤ 3 by linarith only [hxhi]) hF,hA]

end CriticalCollapse.RrChainB
