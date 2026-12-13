module

public import CriticalCollapse.Proofs.RiEps.BondiSecondScalarOnSource
public import CriticalCollapse.Proofs.RiEps.ScalarZeroth
public import CriticalCollapse.Proofs.RiEps.GeometricScales

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData GammaCe Ri211 Elem Rrx294

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): orders zero through two of
the scalar on the entire actual initial slice within the common
difference range. This includes points above the characteristic.
The coefficient is fixed before epsilon and the source fields. -/
theorem rieBC3_initialConeThroughTwo_onSource {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) :
    ∃ C2 > 0, ∃ U > 0, ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∃ C > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData
        (uEps eps) (vCurveEps c Lambda eps (uEps eps)) eps Lambda,
      S.domain = regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c Lambda eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps))
        S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let chart := Gt36.bondiMap S.radiusEps
      let BE := chart '' D
      let phiB := fun q => S.phiEps (Function.invFunOn chart D q)
      ∀ v : ℝ, (uIn,v) ∈ D →
        |phiB (chart (uIn,v))| ≤ C ∧
        |partialV BE phiB (chart (uIn,v))| ≤ C ∧
        |partialV BE (partialV BE phiB) (chart (uIn,v))| ≤ C := by
  let theta := 1/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) := ⟨by dsimp [theta]; positivity,le_rfl⟩
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rieBC3_firstRadialScalar_onSource hn hLambda ht
  obtain ⟨T,hT,C2,hC2,UT,hUT,eT,heT,HT⟩ :=
    rieBC3_secondRadialScalar_onSource hn hLambda (eta := 1) (by norm_num)
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := RrChainB.rr63Dc2_sourceMetricBounds hn hLambda ht
  obtain ⟨UJ,hUJ,HJ⟩ := rieBC3_exactConversions_onSource hn hLambda
  obtain ⟨K,hK,_,_,HK⟩ := epsilonCurveCoefficient_bounds hn hLambda
  let U := min UF (min UT (min UM UJ))
  let e := min eF (min eT eM)
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heF.2
  refine ⟨C2,hC2,U,lt_min hUF (lt_min hUT (lt_min hUM hUJ.1)),
    e,⟨lt_min heF.1 (lt_min heT.1 heM),he16'⟩,?_⟩
  intro uIn hu
  let s := (2*(n:ℝ)-1)/(2*(n:ℝ))
  let u := |uIn|
  let d := K*u^(s+2)
  let C := 1+|Real.log u|+2*F+F*u^(-(1:ℝ)/2)*d^(-(1:ℝ)/2)+T*u^(-(1:ℝ)/2)*d^(-(3:ℝ)/2)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < s := div_pos (by linarith only [hnR]) (by positivity)
  have hs1 : s < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hu0 : 0 < u := abs_pos.mpr hu.2.ne
  have hu1 : u ≤ 1 := by
    have hU1 := (show U ≤ UJ by simp [U,min_le_iff]).trans (hUJ.2.trans (by norm_num : (1:ℝ)/2 ≤ 1))
    dsimp [u]
    rw [abs_of_neg hu.2]
    linarith only [hu.1,hU1]
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro c hc hs eps he S hDB hDE hdB hdE D chart BE phiB v hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have he16 : eps ≤ 1/16 := (he.2.trans_le ((min_le_left _ _).trans he16')).le
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  have hce2 : (cEps c eps)^2 ≤ s := by
    unfold cEps
    rw [mul_pow,hc]
    have he' : (1-eps)^2 ≤ 1 := by nlinarith only [he.1,he1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he' hs0.le
  have hce1 : |cEps c eps| ≤ 1 := by
    nlinarith only [sq_abs (cEps c eps),hce2,hs1,abs_nonneg (cEps c eps)]
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16])
    (sq_pos_iff.mp (hc.symm ▸ hs0))
  have hpR : (uIn,v) ∈ regionIEps uIn (uEps eps) c Lambda eps := hDE ▸ hp
  have hQ := epsilonRegion_mem_lowerCurve hK (HK c eps hc he.1.le he16).1
    hce hce2 (uEps_neg he.1) hpR hu1
  have hv : v < 0 := hQ.2.2.2.trans_lt (neg_neg_of_pos hd)
  have hdV : d ≤ |v| := by
    rw [abs_of_neg hv]
    have hneg : v ≤ -d := hQ.2.2.2
    linarith only [hneg]
  have HV := HF c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _))
    S hDB hDE hdB hdE
  have HT' := HT c hc uIn (liftU (by simp [U,min_le_iff])) hs eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE (uIn,v) hp
  have Hm := HM c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE
  have Hj := HJ c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE he16') S hDB hDE hdB hdE
  have hf := (Hj.2.2.1 S.phiEps (by simp)).2
  have hraw (q : ℝ × ℝ) (hq : q ∈ D) :
      |partialV D S.phiEps q| ≤ F*(|q.1|^(-(1:ℝ)/2)*|q.2|^(-(1:ℝ)/2)) := by
    have e1 := (hf q hq).2.1
    have hP := (Hm q hq).2.2.1
    have hP0 : 0 < partialV D S.radiusEps q := (by norm_num : (0:ℝ) < 1/4).trans_le hP.1
    have H := HV q hq
    rw [e1,abs_div,abs_of_pos hP0] at H
    calc
      _ ≤ F*|q.1*q.2|^(-1/2:ℝ)*partialV D S.radiusEps q := (div_le_iff₀ hP0).mp H
      _ ≤ F*|q.1*q.2|^(-1/2:ℝ)*1 :=
        mul_le_mul_of_nonneg_left (hP.2.trans (by norm_num)) (by positivity)
      _ = _ := by rw [mul_one,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hVal : |S.phiEps (uIn,v)| ≤ |Real.log u|+2*F := by
    let E := regionIEps uIn (uEps eps) c Lambda eps
    have heq : D = E := hDE
    rw [heq] at hraw
    have H := scalar_value_onEpsilonRegion (hDE ▸ S.solutionEps) (hDE ▸ hdE) hF.le hpR hv (by
      intro t hm
      have hq : (uIn,t) ∈ E := ⟨hpR.1,hpR.2.1,hm.1,hm.2.trans hpR.2.2.2⟩
      have ht0 := hm.2.trans_lt hv
      simpa only [abs_of_neg hu.2,abs_of_neg ht0] using hraw (uIn,t) hq)
    calc
      _ ≤ |cEps c eps| *|Real.log u|+2*F := by simpa only [u,abs_of_neg hu.2] using H
      _ ≤ _ := by
        simpa only [one_mul] using add_le_add
          (mul_le_mul_of_nonneg_right hce1 (abs_nonneg (Real.log u))) (le_refl (2*F))
  have h1 := HV (uIn,v) hp
  rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at h1
  have h1' : |partialV BE phiB (chart (uIn,v))| ≤ F*(u^(-(1:ℝ)/2)*d^(-(1:ℝ)/2)) :=
    h1.trans (by
      have hpow := Real.rpow_le_rpow_of_nonpos hd hdV (by norm_num : (-(1:ℝ)/2) ≤ 0)
      gcongr)
  have h2' : |partialV BE (partialV BE phiB) (chart (uIn,v))| ≤ T*(u^(-(1:ℝ)/2)*d^(-(3:ℝ)/2)) :=
    HT'.trans (by
      have hpow := Real.rpow_le_rpow_of_nonpos hd hdV (by norm_num : (-(3:ℝ)/2) ≤ 0)
      gcongr)
  have hFterm : 0 ≤ F*u^(-(1:ℝ)/2)*d^(-(1:ℝ)/2) := by positivity
  have hTterm : 0 ≤ T*u^(-(1:ℝ)/2)*d^(-(3:ℝ)/2) := by positivity
  have hlog := abs_nonneg (Real.log u)
  have hC0 : |Real.log u|+2*F ≤ C := by dsimp only [C]; linarith only [hFterm,hTterm]
  have hC1 : F*(u^(-(1:ℝ)/2)*d^(-(1:ℝ)/2)) ≤ C := by
    dsimp only [C]; nlinarith only [hTterm,hlog,hF]
  have hC2 : T*(u^(-(1:ℝ)/2)*d^(-(3:ℝ)/2)) ≤ C := by
    dsimp only [C]; nlinarith only [hFterm,hlog,hF]
  have heval : phiB (chart (uIn,v)) = S.phiEps (uIn,v) := (hf (uIn,v) hp).1
  exact ⟨by rw [heval]; exact hVal.trans hC0,
    h1'.trans hC1,h2'.trans hC2⟩

end CriticalCollapse.RiEps
