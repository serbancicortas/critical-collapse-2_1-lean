module

public import CriticalCollapse.Proofs.RrChainB.CurveCutoff
public import CriticalCollapse.Proofs.RrChainB.CurveGamma
public import CriticalCollapse.Proofs.RrChainA.ClippedFullSource

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData Elem

/-- Graph node RR-64-A, parts A4, A5 and the first A6 clause (RR-64A-CLOSE §2.1).
On the actual closed matching curve the clipped radius rows give
the cubic radius error, both first-jet errors, radius comparability
and the two gamma estimates on the same prescribed development. -/
theorem rr64A_sourceCurveRadiusGamma {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
    let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps (Real.sqrt d) L 0)^(-4/7:ℝ)
    ∃ C > 0, ∃ U > 0, ∃ e > 0,
    ∀ c : ℝ, c^2 = d →
    ∀ uIn ∈ Ico (-(min U uA)) (0:ℝ),
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let G := regionIEps uIn (uEps eps) c L eps
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 L G Ω r φ ∧
        HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ ∧
        (∀ v, (uEps eps,v) ∈ G →
          r (uEps eps,v) = MiscBGB.bgSourceRadius hn hL uIn (uEps eps,v) ∧
          φ (uEps eps,v) =
            (1-eps)*((c/b0c n)*MiscBGB.bgSourceScalar hn hL uIn (uEps eps,v))) ∧
        ∀ u ∈ Icc uIn (uEps eps),
          let p := (u,vCurveEps c L eps u)
          let Y := |p.2|
          let X := |u|
          p ∈ G ∧
          |r p-(X-Y)/2| ≤ C*X^3 ∧
          |partialU G r p+1/2| ≤ C*X^2 ∧
          |partialV G r p-1/2| ≤ C*X^(2-alphaEps c eps) ∧
          X/C ≤ r p ∧ r p ≤ C*X ∧
          (let s := Real.sqrt (Y/X)
           let x := (cEps c eps)^2
           let α := alphaEps c eps
           let g := Ω p/partialV G r p
           |Real.log g-(Real.log 2-2*x*Real.log (4*s))| ≤ C*X^(2-α) ∧
           |g/((4/|L|)*X^(-α))-1| ≤ C*X^(2-α)) := by
  intro d uA
  obtain ⟨A,hA,UA,hUA,eA,heA,_,HA⟩ := RrChainA.r63b3_source hn hL
  obtain ⟨Klo,hKlo,Khi,hKhi,HK⟩ := Rrx294.rrP_uniformCurveCoefficient hn hL
  let U := min (1/2:ℝ) UA
  let eP := min (1/16:ℝ) (1/(16*(1+|Real.log |L|/Real.log 4|)))
  let e := min eA eP
  let B := A+4*Real.sqrt Khi
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let C := max (max A 8) (max B (Real.exp B*B))
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have h8C : 8 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC : 0 < C := hA.trans_le hAC
  refine ⟨C,hC,U,lt_min (by norm_num) hUA,e,lt_min heA (by dsimp [eP]; positivity),?_⟩
  intro c hc uIn hIn eps he G
  have hAbs : |uIn| ≤ min U uA := by rw [abs_of_neg hIn.2]; linarith only [hIn.1]
  have hAbsU := hAbs.trans (min_le_left _ _)
  have hIn1 : -1 < uIn := by
    have h := hAbsU.trans (min_le_left (1/2:ℝ) UA)
    rw [abs_of_neg hIn.2] at h
    linarith only [h]
  have hua : uIn < uEps eps := ((bn01_between_iff hIn.2 hIn1 he.1).mpr
    (he.2.trans_le (min_le_right _ _))).1
  have heA' := he.2.trans_le ((min_le_left _ _).trans (min_le_left eA eP))
  obtain ⟨Ω,r,φ,hs,hd,htrace,H⟩ :=
    HA c hc uIn hIn.2 (hAbsU.trans (min_le_right _ _)) eps he.1 heA' hua
  refine ⟨Ω,r,φ,hs,hd,htrace,?_⟩
  intro u hu p Y X
  have hCutU : uIn ∈ Ico (-(min 1 uA)) (0:ℝ) :=
    ⟨(neg_le_neg (min_le_min_right _ (show U ≤ 1 from
      (min_le_left (1/2:ℝ) UA).trans (by norm_num)))).trans hIn.1,hIn.2⟩
  have hCutE : eps ∈ Ioc 0 eP :=
    ⟨he.1,he.2.le.trans ((min_le_left _ _).trans (min_le_right eA eP))⟩
  obtain ⟨hp,hY⟩ := (rr64A_sourceCurveCutoff hn hL).2 c hc uIn hCutU eps hCutE u hu
  have hu0 : u < 0 := hu.2.trans_lt (uEps_neg he.1)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have he16 := hCutE.2.trans (min_le_left _ _)
  have hShifts := Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hShifts.2.2.2.1])
  have hY' : p.2 < 0 := vCurveEps_neg c L eps u hL hce hu0
  have hgap : p.2-p.1 = X-Y := by
    dsimp [X,Y,p]
    rw [abs_of_neg hu0,abs_of_neg hY']
    ring
  have hX : 0 ≤ X := abs_nonneg _
  have hY0 : 0 ≤ Y := abs_nonneg _
  have hgap0 : 0 ≤ X-Y := by linarith only [hY,hX]
  have hgapX : X-Y ≤ X := by linarith only [hY0]
  obtain ⟨_,_,_,hrv,_,hrlo,hrhi,_,_,_,_,_,_,_,hV,hU,hr,_,hlog,_,_,_,_⟩ := H p hp
  rw [hgap] at hrlo hrhi hU hr
  refine ⟨hp,?_,?_,?_,?_,?_,?_⟩
  · calc
      _ ≤ A*((X-Y)^2*X) := hr.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le)
      _ ≤ C*X^3 := by
        calc
          _ ≤ A*(X^2*X) := by gcongr
          _ = A*X^3 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hAC (by positivity)
  · calc
      _ ≤ A*((X-Y)*X) := hU.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le)
      _ ≤ C*X^2 := by
        calc
          _ ≤ A*(X*X) := by gcongr
          _ = A*X^2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hAC (by positivity)
  · exact hV.trans (mul_le_mul_of_nonneg_right hAC (Real.rpow_nonneg hX _))
  · calc
      X/C ≤ X/8 := div_le_div_of_nonneg_left hX (by norm_num) h8C
      _ ≤ (X-Y)/4 := by linarith only [hY]
      _ ≤ r p := hrlo
  · calc
      r p ≤ 3*(X-Y)/4 := hrhi
      _ ≤ X := by linarith only [hgapX,hX]
      _ ≤ C*X := le_mul_of_one_le_left hX (by linarith only [h8C])
  · intro s x α g
    let K := curveCoeffEps c L eps
    have hK : 0 < K := RrChainA.rrP_curveCoefficient_pos hL
    have hKhi' : K ≤ Khi := (HK c eps hc he.1.le he16).2
    have hXpos : 0 < X := abs_pos.mpr hu0.ne
    have hX1 : X ≤ 1 := by
      dsimp only [X]
      rw [abs_of_neg hu0]
      linarith only [hu.1,hIn1]
    have hxlo : 3/4 ≤ x := hShifts.2.2.2.1.le
    have hxhi : x ≤ 1 := (hShifts.2.2.2.2.1.trans_lt hc1).le
    have hYK : Y = K*X^(x+2) := by
      rw [show Y = -vCurveEps c L eps u from abs_of_neg hY',RrChainA.rrP_curveFormula hce,neg_neg]
    have hpEq : p = (-X,-Y) := by
      dsimp only [p,X,Y]
      rw [abs_of_neg hu0,abs_of_neg hY',neg_neg,neg_neg]
    have hLog := rr64A_curveLogGamma (c := cEps c eps) (A := A) (g := g)
      hxlo hxhi hK hXpos hX1 (by rw [← hYK,← hpEq]; exact hlog)
    have hLogB : |Real.log g-(Real.log 2-2*x*Real.log (4*s))| ≤ B*X^(2-α) := by
      dsimp only [s]
      rw [hYK]
      exact hLog.trans (mul_le_mul_of_nonneg_right
        (by dsimp only [B]; gcongr) (Real.rpow_nonneg hX _))
    have hS : s = Real.sqrt K*X^((x+1)/2) := by
      have hRatio : Y/X = K*X^(x+1) := by
        rw [hYK,show x+2 = x+1+1 by ring,Real.rpow_add hXpos,Real.rpow_one]
        field_simp
      dsimp only [s]
      rw [hRatio,Real.sqrt_mul hK.le,Real.sqrt_eq_rpow (X^(x+1)),← Real.rpow_mul hXpos.le]
      congr 1
      ring
    have hg : 0 < g := div_pos (hs.2.2.2.2.2.1 p hp) (by linarith only [hrv])
    have hGamma := rr64A_curveGamma (x := x) (L := L) (U := X) (B := B) (g := g)
      (by linarith only [hxlo]) hL hXpos hX1 hxhi hB hg
    have hKform : K = (4:ℝ)^(-2-1/(2*x))*|L|^(1/x) := rfl
    have hPow := Real.rpow_nonneg hX (2-α)
    refine ⟨hLogB.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hPow),?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hPow)
    apply hGamma
    rw [← hKform,← hS]
    exact hLogB

end CriticalCollapse.RrChainB
