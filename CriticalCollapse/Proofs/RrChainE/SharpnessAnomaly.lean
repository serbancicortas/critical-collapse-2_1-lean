module

public import CriticalCollapse.Proofs.RrChainB.SourceOutgoingAnomaly
public import CriticalCollapse.Proofs.RrChainC.FirstStripComparison

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set Elem GammaCe NCData Rrx294 RrChainA RrChainB RrChainC Ri211

/-- RR-F1-FA (RR-F1-DOWNSTREAM (3.1)): the prescribed anomaly has a
strictly positive epsilon-uniform lower bound at the actual terminal
outgoing coordinate of the first strip. The Region I lower bound is applied
on its valid radial subinterval, established here by shrinking the cone
before choosing epsilon. The derivative on the anomaly interval is
taken within the closed interval. -/
theorem rrF1FA_prescribedAnomalyLower {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ k > 0, ∃ U > 0, U ≤ 1 ∧
      ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0 : ℝ) (min (1/16) (eps1 uIn)),
      ∀ D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      let m := firstStripIndex c eps
      let a := uEps eps
      let v := epsilonSeam c Λ eps
      let V := firstStripPowerV c eps v
      let J := Icc (firstStripPowerV c eps a) V
      let H := fun x => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,x))
      k*eps ≤ derivWithin (H ∘ outgoingPowerInverse m) J V := by
  obtain ⟨_,_,b,hb,U0,hU0,hU01,H⟩ := Prio7.rrF1H_sourceContract hn hΛ
  obtain ⟨_,_,Kmax,hKmax,HK⟩ := rrP_uniformCurveCoefficient hn hΛ
  let B := max Kmax 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hB : 0 < B := zero_lt_one.trans_le hB1
  let U := min U0 (1/(4*B))
  let k := b*|Λ| *B^(-2 : ℝ)
  have hk : 0 < k := by
    dsimp [k]
    exact mul_pos (mul_pos hb (abs_pos.mpr hΛ.ne)) (Real.rpow_pos_of_pos hB _)
  refine ⟨k,hk,U,lt_min hU0 (by positivity),(min_le_left _ _).trans hU01,?_⟩
  intro c hc uIn hu eps he D hdom hdata m a v V J HH
  have hUle : U ≤ U0 := min_le_left _ _
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [hu.1],hu.2⟩
  have he16 : eps ≤ 1/16 := (he.2.trans_le (min_le_left _ _)).le
  have heSource : eps < eps1 uIn := he.2.trans_le (min_le_right _ _)
  have hu1 : -1 < uIn := by
    by_contra! hb
    have hUsmall : U ≤ 1/4 := (min_le_right _ _).trans
      (by apply (div_le_iff₀ (by positivity : 0 < 4*B)).mpr; linarith)
    linarith [hu.1]
  have hab := (bn01_between_iff hu.2 hu1 he.1).mpr heSource
  have hT : 0 < |a| := abs_pos.mpr hab.2.ne
  have hTin : |a| ≤ |uIn| := abs_le_abs_of_nonpos hab.2.le hab.1.le
  have hInU : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith [hu.1]
  have hT1 : |a| ≤ 1 := hTin.trans (hInU.trans (hUle.trans hU01))
  let s := (cEps c eps)^2
  let K := curveCoeffEps c Λ eps
  have hpar := rrP_sourceParameterBounds hn hc
  have hshift := rrP_parameterShifts hpar.1 hpar.2 he.1.le he16
  have hs0 : 0 < s := by dsimp [s]; linarith only [hshift.2.2.2.1]
  have hsc : s ≤ c^2 := hshift.2.2.2.2.1
  have hcE : cEps c eps ≠ 0 := sq_pos_iff.mp hs0
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have hKB : K ≤ B := (HK c eps hc he.1.le he16).2.trans (le_max_left _ _)
  have hv : v < 0 := vCurveEps_neg c Λ eps _ hΛ hcE hab.2
  have hvForm : |v| = K*|a|^(s+2) := by
    rw [abs_of_neg hv]
    change -(vCurveEps c Λ eps (uEps eps)) = _
    rw [rrP_curveFormula hcE]
    ring
  have hvsmall : |v| ≤ |a|/4 := by
    rw [hvForm]
    have hp : |a|^(s+2) ≤ |a|^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hT hT1 (show (2 : ℝ) ≤ s+2 by linarith only [hs0])
    have hBT : B*|a| ≤ 1/4 := by
      have hle := hTin.trans (hInU.trans (min_le_right U0 _))
      have hmul := (le_div_iff₀ (by positivity : 0 < 4*B)).mp hle
      linarith only [hmul]
    calc
      K*|a|^(s+2) ≤ B*|a|^2 := mul_le_mul hKB hp (Real.rpow_nonneg hT.le _) hB.le
      _ = (B*|a|)*|a| := by ring
      _ ≤ |a|/4 := by linarith only [mul_le_mul_of_nonneg_right hBT hT.le]
  have hm1 : 1 ≤ 2*m := (rr64bW_indexBounds hn hc he.1.le he16).1
  have hm : 0 < m := by linarith
  let P := firstStripPowerV c eps
  have hPa : P a < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos hT _)
  have hV : V < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
  have hPaV : P a < V := by
    apply neg_lt_neg
    exact Real.rpow_lt_rpow (abs_nonneg v)
      (by rw [abs_of_neg hv,abs_of_neg hab.2]; exact neg_lt_neg D.hab) (by positivity)
  have hinva : outgoingPowerInverse m (P a) = a :=
    rrF1ChDef_powerInverse_left hm hab.2
  have hinvv : outgoingPowerInverse m V = v := rrF1ChDef_powerInverse_left hm hv
  have hmono := (rrF1ChDef_powerInverseGeometry hm).2.monotoneOn
  have hmap : MapsTo (outgoingPowerInverse m) J (Icc a v) := by
    intro y hy
    have hy0 : y < 0 := hy.2.trans_lt hV
    exact ⟨hinva ▸ hmono hPa hy0 hy.1,hinvv ▸ hmono hy0 hV hy.2⟩
  have hVmem : V ∈ J := ⟨hPaV.le,le_rfl⟩
  obtain ⟨Hrows,_,_,_,_,_⟩ := H U0 (1/16) le_rfl le_rfl c hc uIn hu0 eps he D hdom hdata
  have hvI : v ∈ Icc a v := ⟨D.hab.le,le_rfl⟩
  have hvRows := Hrows v hvI
  let h1 := eps*(2-eps)*
    (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
  have hdH : HasDerivWithinAt HH h1 (Icc a v) v := hvRows.2.1
  have h1lower : b*eps*|Λ| * |a|^(c^2+2)*|v|^(-c^2-1) ≤ h1 :=
    (hvRows.2.2.2.2.2.2 hvsmall).2
  have hcoord := (rrF1ChDef_powerInverseJets (m := m) hV).1
  have hdH' : HasDerivWithinAt HH h1 (Icc a v) (outgoingPowerInverse m V) := by
    simpa only [hinvv] using hdH
  have hder := (hdH'.comp V hcoord.hasDerivWithinAt hmap).derivWithin
    (uniqueDiffOn_Icc hPaV V hVmem)
  rw [mul_comm h1] at hder
  have hweight : (-V)^(2*m-1) = |v|^s := by
    rw [← abs_of_neg hV]
    exact rr64bW_powerChartWeight (hsc.trans_lt hpar.2)
  rw [hder,hweight]
  have hprod := mul_le_mul_of_nonneg_left h1lower (by positivity : 0 ≤ 2*m*|v|^s)
  apply le_trans _ hprod
  have hcombine : (2*m*|v|^s)*(b*eps*|Λ| * |a|^(c^2+2)*|v|^(-c^2-1)) =
      (b*|Λ| *eps)*(2*m)*(K^(s-c^2-1)*|a|^((s-c^2)*(s+1))) := by
    have hex : s + (-c^2-1) = s-c^2-1 := by ring
    have hexa : c^2+2+(s+2)*(s-c^2-1) = (s-c^2)*(s+1) := by ring
    calc
      _ = (b*|Λ| *eps)*(2*m)*(|a|^(c^2+2)*|v|^(s-c^2-1)) := by
        rw [← hex, Real.rpow_add (abs_pos.mpr hv.ne)]
        ring
      _ = _ := by
        rw [hvForm, Real.mul_rpow hK.le (Real.rpow_nonneg hT.le _),
          ← Real.rpow_mul hT.le, mul_left_comm (|a|^(c^2+2)),
          ← Real.rpow_add hT, hexa]
  rw [hcombine]
  have hex0 : s-c^2-1 ≤ 0 := by linarith
  have hKpow : B^(-2 : ℝ) ≤ K^(s-c^2-1) :=
    (Real.rpow_le_rpow_of_exponent_le hB1 (by linarith [hpar.2])).trans
      (Real.rpow_le_rpow_of_nonpos hK hKB hex0)
  have hApow : 1 ≤ |a|^((s-c^2)*(s+1)) := by
    rw [← Real.rpow_zero |a|]
    exact Real.rpow_le_rpow_of_exponent_ge hT hT1
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsc) (by positivity))
  have hboth := mul_le_mul hKpow hApow zero_le_one (Real.rpow_nonneg hK.le _)
  have hfactor := mul_le_mul hm1 hboth (by positivity) (by positivity : 0 ≤ 2*m)
  have hlast := mul_le_mul_of_nonneg_left hfactor
    (mul_nonneg (mul_nonneg hb.le (abs_nonneg Λ)) he.1.le)
  dsimp only [k]
  nlinarith only [hlast]

end CriticalCollapse.RrChainE
