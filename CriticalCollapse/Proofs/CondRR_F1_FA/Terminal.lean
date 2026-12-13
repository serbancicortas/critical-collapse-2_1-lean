module

public import CriticalCollapse.Proofs.RrChainE.SharpnessScalarFlux
public import CriticalCollapse.Proofs.RrChainE.SharpnessScalarSign
public import CriticalCollapse.Proofs.RrChainE.SharpnessSourceScale
public import CriticalCollapse.Proofs.EpsChainB.SourcePowerJacobian
public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Elem NCData Rrx294 RrChainA RrChainC RrChainE DoubleNull EpsChainB
open scoped Topology

set_option autoImplicit false

/-- At the literal F-A test point, first-order strip estimates suffice
for the weighted outgoing scalar lower bound. Its sign comes from
integrating the scalar wave equation from the matching corner. -/
theorem rrF1FA_terminal_scalar_of_firstOrder {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) {D lo C : ℝ} (hD : 0 < D) (hlo : 0 < lo) (hC : 0 < C) :
    ∃ U > 0, ∃ k > 0,
      ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn ∈ Ico (-U) 0, ∀ δ > 0, ∃ eF > 0,
      ∀ eps ∈ Ioo 0 (min eF (eps1 uIn)),
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := firstStripIndex c eps
      let v := epsilonSeam c Λ eps
      let V := firstStripPowerV c eps v
      let X := min |uIn| ((δ*eps)^(1/(c^2+1)))
      let u := -X
      let p := (u,V)
      let S := RrChainC.firstStrip c Λ uIn eps
      let T := (fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)) '' S
      p ∈ T ∧ uIn < u ∧ u < t ∧ 0 < |V| ∧ X^(c^2+1) ≤ δ*eps ∧
      (∀ x ∈ Icc u t, (x,V) ∈ T) ∧
      ∀ (Ω R P : ℝ × ℝ → ℝ), IsDoubleNullSolution 3 Λ T Ω R P →
        (∀ x ∈ Icc u t, 0 < R (x,V) ∧ R (x,V) ≤ D*|x| ∧
          lo*|x|^(a+2) ≤ partialV T R (x,V) ∧
          abs (partialU T P (x,V)-d/|x|) ≤ C*|x|^(1-alphaEps c eps)) →
        |partialV T P (t,V)| ≤ C*(|V|^(m-1)*|t|^(-(1/2):ℝ)+|t|^(a+1)) →
        k*X^(c^2+3/2) ≤ Real.sqrt (R p)*|partialV T P p| ∧
        k*X^(a+3/2) ≤ Real.sqrt (R p)*|partialV T P p| := by
  obtain ⟨US,hUS,hUS₁,hSign⟩ := rrF1FA_scalarSign hn (A := max 1 C) (le_max_left ..)
  obtain ⟨_,_,hGeometry⟩ := rrF1FA_sourceCornerAtScale hn hΛ
  obtain ⟨M,hM,hWeights⟩ := rrF1FA_cornerWeights hn hΛ
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  let U := min US (1/2)
  let K := lo*(1/4)/(2*Real.sqrt D)
  have hK : 0 < K := by
    dsimp [K]
    exact div_pos (by positivity) (mul_pos (by norm_num) (Real.sqrt_pos.mpr hD))
  let k := K/10
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨U,lt_min hUS (by norm_num),k,hk,?_⟩
  intro c hc uIn hu δ hδ
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  have hu₁ : -1 < uIn := by linarith only [hu.1,show U ≤ 1/2 from min_le_right ..]
  let A := Real.sqrt D*C*(M+1)
  have hA : 0 < A := by
    have : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
    dsimp [A]; positivity
  let e := min (1/(200*(n : ℝ)^2)) (min (1/16 : ℝ) (min (1/2) (k/A)))
  have he : 0 < e := by dsimp [e]; positivity
  have hPow : 0 < c^2+1 := by positivity
  have hCut := rrF1FA_cornerRemainder (q := c^2+1) (b := 1/2) (h := c^2+3/2)
    hu.2 hδ hPow (by norm_num) (by positivity)
  have hEventually : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (eps < eps1 uIn →
        let X := min |uIn| ((δ*eps)^(1/(c^2+1)))
        0 < X ∧ uIn < -X ∧ -X < uEps eps ∧ X^(c^2+1) ≤ δ*eps ∧
        (-X,epsilonSeam c Λ eps) ∈ RrChainC.firstStrip c Λ uIn eps) ∧
      |uEps eps|^(1/2 : ℝ) ≤ eps^2*(min |uIn| ((δ*eps)^(1/(c^2+1))))^(c^2+3/2) := by
    filter_upwards [hGeometry c uIn δ hc hu₁ hu.2 hδ, hCut] with eps hGeo hSmall
    refine ⟨fun h => ?_,hSmall⟩
    obtain ⟨hx,hu,hend,hscale,hmem,_⟩ := hGeo h
    simpa only [one_div] using And.intro hx (And.intro hu (And.intro hend (And.intro hscale hmem)))
  obtain ⟨e₀,he₀,hevent⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hEventually
  let eF := min e₀ e
  refine ⟨eF,lt_min he₀ he,?_⟩
  intro eps hε t d a b m v V X u p S T
  have hε₀ := hε.1
  have hεe : eps < e := hε.2.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hεN : eps ≤ 1/(200*(n : ℝ)^2) := (hεe.trans_le (min_le_left ..)).le
  have hεr := hεe.trans_le (min_le_right ..)
  have hε16 : eps ≤ 1/16 := (hεr.trans_le (min_le_left ..)).le
  have hεhalf : eps ≤ 1/2 := (hεr.trans_le ((min_le_right ..).trans (min_le_left ..))).le
  have hεA : A*eps ≤ k := by
    have h := (le_div_iff₀ hA).mp (hεr.trans_le ((min_le_right ..).trans (min_le_right ..))).le
    simpa only [mul_comm] using h
  obtain ⟨hg,hSmall⟩ := hevent (show eps ∈ Ioo 0 e₀ from
    ⟨hε.1,hε.2.trans_le ((min_le_left ..).trans (min_le_left ..))⟩)
  obtain ⟨hX,hIn,hUt,hScale,hMem⟩ := hg (hε.2.trans_le (min_le_right ..))
  have hXU : X ≤ U := (min_le_left ..).trans huAbs
  have hX1 : X ≤ 1 := hXU.trans ((min_le_right ..).trans (by norm_num))
  have ht : t < 0 := uEps_neg hε₀
  have hPar := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hPar.1 hPar.2 hε₀.le hε16
  have ha0 : 0 ≤ a := sq_nonneg _
  have haC : a ≤ c^2 := hShift.2.2.2.2.1
  have ha1 : a < 1 := haC.trans_lt hPar.2
  have hd0 : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0 : ℝ) < 3/4).trans hShift.2.2.2.1)
  have hv : v < 0 := vCurveEps_neg c Λ eps t hΛ hd0 ht
  have hvEq : V = negativePowerChart b v := by
    change -|v|^(1/(2*m)) = -(-v)^b
    have hExp : 1/(2*m) = b := firstStripPower_exponent ha1
    rw [hExp,abs_of_neg hv]
  have hLine (x : ℝ) (hx : x ∈ Icc u t) : (x,V) ∈ T := by
    have hCurve := (rr64bW_curveStrictMono hΛ hd0).monotoneOn (hx.2.trans ht.le) ht.le hx.2
    exact ⟨(x,v),⟨⟨hIn.le.trans hx.1,hx.2,hCurve,hv.le⟩,le_rfl⟩,Prod.ext rfl hvEq.symm⟩
  have hVpos : 0 < |V| := abs_pos.mpr (neg_neg_of_pos
    (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) (1/(2*m)))).ne
  refine ⟨hLine u ⟨le_rfl,hUt.le⟩,hIn,hUt,hVpos,hScale,hLine,?_⟩
  intro Ω R P hSol hRows hPhi
  have ht1 : |t| ≤ 1 := by
    rw [abs_of_neg ht]
    change -X < t at hUt
    linarith only [hUt, hX1]
  have hTx (j : ℝ) (hj : 1/2 ≤ j) : |t|^j ≤ eps^2*X^(c^2+3/2) :=
    (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ht.ne) ht1 hj).trans hSmall

  have hCorner := (hWeights c eps hc hε₀ hεN).1.trans
    (mul_le_mul_of_nonneg_left hSmall hM₀)
  have hPhi' : |partialV T P (t,V)| ≤ C*((M+1)*(eps^2*X^(c^2+3/2))) := by
    refine hPhi.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    linarith only [hCorner,hTx (a+1) (by linarith only [ha0])]
  have hXR : X^(c^2+3/2) ≤ X^(a+3/2) :=
    Real.rpow_le_rpow_of_exponent_ge hX hX1 (by linarith only [haC])
  let B := K/(4*(a+3/2))
  have hBk : k ≤ B := by
    exact div_le_div_of_nonneg_left hK.le (by positivity) (by linarith only [ha1])
  have htR : Real.sqrt (R (t,V)) ≤ Real.sqrt D := Real.sqrt_le_sqrt
    ((hRows t ⟨hUt.le,le_rfl⟩).2.1.trans (mul_le_of_le_one_right hD.le ht1))
  have heSq : eps^2 ≤ eps := by
    nlinarith only [mul_nonneg hε₀.le (show 0 ≤ 1-eps by linarith only [hεhalf])]
  have hEnd : |Real.sqrt (R (t,V))*partialV T P (t,V)| ≤ B*|u|^(a+3/2) := by
    have huAbs : |u| = X := by dsimp [u]; rw [abs_neg,abs_of_pos hX]
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),huAbs]
    calc
      _ ≤ Real.sqrt D*(C*((M+1)*(eps^2*X^(c^2+3/2)))) :=
        mul_le_mul htR hPhi' (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = (A*eps^2)*X^(c^2+3/2) := by dsimp [A]; ring
      _ ≤ k*X^(c^2+3/2) := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left heSq hA.le).trans hεA) (by positivity)
      _ ≤ B*X^(a+3/2) := mul_le_mul hBk hXR (by positivity) (hk.le.trans hBk)
  have hRows' (x : ℝ) (hx : x ∈ Icc u t) :
      0 < R (x,V) ∧ R (x,V) ≤ D*|x| ∧
      lo*|x|^(a+2) ≤ partialV T R (x,V) ∧
      (1/4)/|x| ≤ (d/|d|)*partialU T P (x,V) := by
    obtain ⟨hR,hR',hV,hP⟩ := hRows x hx
    have hx0 := hx.2.trans_lt ht
    have hxU : |x| ≤ X := by
      rw [abs_of_neg hx0]
      exact neg_le.mp hx.1
    have hPS := hSign c eps |x| (partialU T P (x,V)) hc hε₀.le hε16
      (abs_pos.mpr hx0.ne) (hxU.trans (hXU.trans (min_le_left ..)))
      (hP.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (abs_nonneg _) _)))
    exact ⟨hR,hR',hV,hPS.2⟩
  have hSign₁ : abs (d/|d|) = 1 := by rw [abs_div,abs_abs,div_self (abs_pos.mpr hd0).ne']
  have hTpow : |t|^(a+3/2) ≤ |u|^(a+3/2)/2 := by
    have huAbs : |u| = X := by dsimp [u]; rw [abs_neg,abs_of_pos hX]
    rw [huAbs]
    calc
      _ ≤ eps^2*X^(c^2+3/2) := hTx _ (by linarith only [ha0])
      _ ≤ (1/2)*X^(a+3/2) := mul_le_mul (heSq.trans hεhalf) hXR (by positivity) (by norm_num)
      _ = _ := by ring
  have hFlux := rrF1FA_sourceScalarFluxLower hSol hUt.le ht ha0 hD hlo.le
    (show 0 ≤ (1/4 : ℝ) by norm_num) hSign₁ hLine hRows' hTpow hEnd
  change B*|u|^(a+3/2) ≤ _ at hFlux
  have huAbs : |u| = X := by dsimp [u]; rw [abs_neg,abs_of_pos hX]
  rw [huAbs] at hFlux
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hFlux
  have hLower := (mul_le_mul_of_nonneg_right hBk (show 0 ≤ X^(a+3/2) by positivity)).trans hFlux
  exact ⟨(mul_le_mul_of_nonneg_left hXR hk.le).trans hLower,hLower⟩

end CriticalCollapse.Cond
