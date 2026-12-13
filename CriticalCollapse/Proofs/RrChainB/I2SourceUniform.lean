module

public import CriticalCollapse.Proofs.RrChainB.FromFullC

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 §2.4):
the improved energy and cubic pointwise bound have constants uniform
over the prescribed source fields and the displayed mixed-radius bound. -/
private theorem rr63Dc2I2_energyFromMixedPointwise {n : ℕ} {Lambda c theta uRR epsRR : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) (ht : theta ∈ Ioc (0 : ℝ) (1/(40*(n : ℝ)))) (huRR : 0 < uRR)
    (BD : ℝ) (hBD : 0 < BD) :
    ∃ C > 0, ∃ U > 0, U ≤ uRR ∧
      ∀ uIn ∈ Ico (-uRR) (0 : ℝ), uIn ∈ Ico (-U) 0 →
      ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)),
      ∀ T : NonCollapsingSolutionData (uEps eps) (vCurveEps c Lambda eps (uEps eps)) eps Lambda,
      T.domain = regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn →
      T.domainEps = regionIEps uIn (uEps eps) c Lambda eps →
      HasCenterData T.domain (phiCenterLog c) T.OmegaSq T.radius T.phi →
      HasCenterData T.domainEps (phiCenterLog ((1-eps)*c)) T.OmegaEpsSq T.radiusEps T.phiEps →
      let D := T.domainEps
      (∀ q ∈ D,
        |partialU D (partialV D (radiusDifference T.radius T.radiusEps)) q| ≤
          BD*eps*theta⁻¹*T.radius q*|q.1/q.2|^(c^2+theta)) →
      let f := scalarDifference T.phi T.phiEps eps
      let Z := fun q : ℝ × ℝ => |q.1|^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta)
      ∀ p ∈ D,
        deltaEnergy D f (uEps eps) p ≤ C*theta⁻¹^2*eps^2*(T.radius p)^5*(Z p)^2 ∧
        |f p| ≤ C*eps*theta⁻¹*(T.radius p)^3*Z p := by
  have ht0 : 0 < theta := ht.1
  have htop : (2*(n : ℝ)-1)/(2*(n : ℝ))+theta < 1 := by
    simpa only [hc] using (rr63Dc2I2_sourceLossMargin hn hc ht).1
  let K := BD*theta⁻¹
  have hK : 0 ≤ K := mul_nonneg hBD.le (inv_pos.mpr ht.1).le
  obtain ⟨BG,hBG,UG,hUG,eG,heG,HG⟩ := rr63Dc2I2_sourceRadiusFromMixed hn hLambda K theta hK ht.1 htop
  let CB := 6*BG+24*K
  have hBG0 : 0 ≤ BG := by linarith only [hBG]
  have hCB : 0 ≤ CB := by dsimp [CB]; positivity
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rr63Db_sourceForcingFromMixed hn hLambda BD theta hBD.le ht.1 htop
  obtain ⟨UE0,hUE0,eE,heE,HE⟩ := rr63Dc2I2_shiftedSourceEnergy hn hLambda CB F theta hCB ht.1 htop
  let UE := min UE0 UF
  have hUE : 0 < UE := lt_min hUE0 hUF
  obtain ⟨UR,hUR,_,HR⟩ := rr_admissibleRange (lt_min heG (lt_min heE heF))
  let U := min uRR (min UG (min UE UR))
  let CE := 48*F^2
  let CF := 2*Real.sqrt CE
  let C := 1+CE+CF
  have hCE : 0 ≤ CE := by dsimp [CE]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,U,lt_min huRR (lt_min hUG (lt_min hUE hUR)),min_le_left _ _,?_⟩
  intro uIn hu huU eps he T hdomB hdomE hdB hdE D HMixed f Z p hp
  have he0 : 0 < eps := he.1
  have hUGcut : U ≤ UG := (min_le_right _ _).trans (min_le_left _ _)
  have hUEcut : U ≤ UE := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hURcut : U ≤ UR := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith only [huU.1,hUGcut],huU.2⟩
  have huE : uIn ∈ Ico (-UE) 0 := ⟨by linarith only [huU.1,hUEcut],huU.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith only [huU.1,hURcut],huU.2⟩
  have he1 := he.2.trans_le (min_le_right _ _)
  have heSmall := HR uIn eps huR he.1 he1
  have heG' : eps ∈ Ioo 0 (min eG (eps1 uIn)) :=
    ⟨he.1,lt_min (heSmall.trans_le (min_le_left _ _)) he1⟩
  have heE' : eps ∈ Ioo 0 (min eE (eps1 uIn)) :=
    ⟨he.1,lt_min (heSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))) he1⟩
  have heF' : eps ∈ Ioo 0 (min eF (eps1 uIn)) :=
    ⟨he.1,lt_min (heSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))) he1⟩
  have huEE : uIn ∈ Ico (-UE0) 0 :=
    ⟨by have H : UE ≤ UE0 := min_le_left _ _; linarith only [huE.1,H],huE.2⟩
  have huF : uIn ∈ Ico (-UF) 0 :=
    ⟨by have H : UE ≤ UF := min_le_right _ _; linarith only [huE.1,H],huE.2⟩
  have hmixed : ∀ q ∈ D,
      |partialU D (partialV D (radiusDifference T.radius T.radiusEps)) q| ≤
        K*eps*T.radius q*|q.1/q.2|^(c^2+theta) := by
    intro q hq
    simpa only [K,mul_comm,mul_left_comm,mul_assoc] using HMixed q hq
  have hgeom := HG c uIn eps hc huG heG' T hdomB hdomE hdB hdE hmixed
  have hcoef : ∀ q ∈ D, q.1 < q.2 →
      (|partialV D T.radiusEps q-1/2|+|partialU D T.radiusEps q+1/2|)/T.radiusEps q ≤
        CB*T.radius q*|q.1/q.2|^(c^2+theta) := by
    intro q hq hlt
    exact (hgeom q hq).2.2.2.2.2.2.2.2.2 hlt
  have hF := HF c uIn eps hc huF heF' T hdomB hdomE hdB hdE (HMixed)
  have H := HE c uIn eps hc huEE heE' T hdomB hdomE hdB hdE hcoef hF p hp
  have hEC : CE ≤ C := by dsimp [C]; linarith only [hCF]
  have hFC : CF ≤ C := by dsimp [C]; linarith only [hCE]
  constructor
  · have HH := mul_le_mul_of_nonneg_right hEC
      (show 0 ≤ theta⁻¹^2*eps^2*(T.radius p)^5*(Z p)^2 by
        have hr := (hgeom p hp).1
        positivity)
    exact H.1.trans (by simpa only [CE,mul_assoc] using HH)
  · have HH := mul_le_mul_of_nonneg_right hFC
      (show 0 ≤ eps*theta⁻¹*(T.radius p)^3*Z p by
        have hr := (hgeom p hp).1
        dsimp [Z]
        positivity)
    exact H.2.trans (by simpa only [CF,CE,mul_assoc] using HH)

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 §§2.4–2.6):
the improved energy and both scalar C0 forms, first jets and mixed jet
hold with constants preceding every prescribed source field. -/
theorem rr63Dc2I2_fullFromMixedPointwise {n : ℕ} {Lambda c theta uRR epsRR : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) (ht : theta ∈ Ioc (0 : ℝ) (1/(40*(n : ℝ)))) (huRR : 0 < uRR)
    (BD : ℝ) (hBD : 0 < BD) :
    ∃ C > 0, ∃ U > 0, U ≤ uRR ∧
      ∀ uIn ∈ Ico (-uRR) (0 : ℝ), uIn ∈ Ico (-U) 0 →
      ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)),
      ∀ T : NonCollapsingSolutionData (uEps eps) (vCurveEps c Lambda eps (uEps eps)) eps Lambda,
      T.domain = regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn →
      T.domainEps = regionIEps uIn (uEps eps) c Lambda eps →
      HasCenterData T.domain (phiCenterLog c) T.OmegaSq T.radius T.phi →
      HasCenterData T.domainEps (phiCenterLog ((1-eps)*c)) T.OmegaEpsSq T.radiusEps T.phiEps →
      let D := T.domainEps
      (∀ q ∈ D,
        |partialU D (partialV D (radiusDifference T.radius T.radiusEps)) q| ≤
          BD*eps*theta⁻¹*T.radius q*|q.1/q.2|^(c^2+theta)) →
      let f := scalarDifference T.phi T.phiEps eps
      let Z := fun q : ℝ × ℝ => |q.1|^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta)
      ∀ p ∈ D,
        deltaEnergy D f (uEps eps) p ≤ C*theta⁻¹^2*eps^2*(T.radius p)^5*(Z p)^2 ∧
        |f p| ≤ C*eps*theta⁻¹*min ((T.radius p)^3*Z p) ((T.radius p)^2*Z p*|p.2|) ∧
        |partialV D f p| ≤ C*eps*theta⁻¹*(T.radius p)^2*Z p ∧
        |partialU D f p| ≤ C*eps*theta⁻¹*(T.radius p)^2*Z p ∧
        |partialU D (partialV D f) p| ≤ C*eps*theta⁻¹*T.radius p*Z p := by
  obtain ⟨CE,hCE,UE0,hUE0,hUEd0,HE⟩ := rr63Dc2I2_energyFromMixedPointwise
    hn hLambda hc ht huRR BD hBD
  have htop : (2*(n : ℝ)-1)/(2*(n : ℝ))+theta < 1 := by
    simpa only [hc] using (rr63Dc2I2_sourceLossMargin hn hc ht).1
  let K := BD*theta⁻¹
  have hK : 0 ≤ K := mul_nonneg hBD.le (inv_pos.mpr ht.1).le
  obtain ⟨BG,hBG,URad,hURad,eRad,heRad,HRad⟩ :=
    rr63Dc2I2_sourceRadiusFromMixed hn hLambda K theta hK ht.1 htop
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rr63Db_sourceForcingFromMixed hn hLambda BD theta hBD.le ht.1 htop
  let UE := min UE0 (min URad UF)
  have hUE : 0 < UE := lt_min hUE0 (lt_min hURad hUF)
  have hUEd : UE ≤ uRR := (min_le_left _ _).trans hUEd0
  obtain ⟨UJ,hUJ,_hUJhalf,HJ⟩ := rr63Dc2J_fullAdmissibleRange hn hLambda
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hLambda
  let eG := min (1/16 : ℝ) (1/(16*(1+|Real.log (|Lambda|)/Real.log 4|)))
  have heG : 0 < eG := lt_min (by norm_num) (by positivity)
  obtain ⟨UG,hUG,_hUGhalf,HG⟩ := rr_admissibleRange (lt_min heRad (lt_min heG heF))
  let U := min UE (min UJ (min UO UG))
  let CJ := 8*F+20*CE
  let CM := (3/2)*(F+(3/2)*CJ)
  let C := 1+CE+CJ+CM+(8/3)*CJ
  have hCJ : 0 ≤ CJ := by dsimp [CJ]; positivity
  have hCM : 0 ≤ CM := by dsimp [CM]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hEC : CE ≤ C := by dsimp only [C]; linarith only [hCJ,hCM]
  have hJC : CJ ≤ C := by dsimp only [C]; linarith only [hCE,hCJ,hCM]
  have hMC : CM ≤ C := by dsimp only [C]; linarith only [hCE,hCJ]
  have hSC : (8/3)*CJ ≤ C := by dsimp only [C]; linarith only [hCE,hCJ,hCM]
  have hU : 0 < U := lt_min hUE (lt_min hUJ (lt_min hUO.1 hUG))
  have hUd : U ≤ uRR := (min_le_left _ _).trans hUEd
  refine ⟨C,hC,U,hU,hUd,?_⟩
  intro uIn hu huU eps he T hdomB hdomE hdB hdE D HMixed f Z p hp
  have huE : uIn ∈ Ico (-UE) 0 := ⟨by linarith only [huU.1,min_le_left UE (min UJ (min UO UG))],huU.2⟩
  have huJ : uIn ∈ Ico (-UJ) 0 := ⟨by linarith only [huU.1,
    (min_le_right UE (min UJ (min UO UG))).trans (min_le_left UJ (min UO UG))],huU.2⟩
  have huO : uIn ∈ Ico (-UO) 0 := ⟨by linarith only [huU.1,
    (min_le_right UE (min UJ (min UO UG))).trans ((min_le_right UJ (min UO UG)).trans (min_le_left UO UG))],huU.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith only [huU.1,
    (min_le_right UE (min UJ (min UO UG))).trans ((min_le_right UJ (min UO UG)).trans (min_le_right UO UG))],huU.2⟩
  have he1 : eps < eps1 uIn := he.2.trans_le (min_le_right _ _)
  have heSmallAll := HG uIn eps huG he.1 he1
  have heSmall : eps < eG := heSmallAll.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have heRad' : eps ∈ Ioo 0 (min eRad (eps1 uIn)) :=
    ⟨he.1,lt_min (heSmallAll.trans_le (min_le_left _ _)) he1⟩
  have he16 : eps ≤ 1/16 := (heSmall.trans_le (min_le_left _ _)).le
  have hecut : eps ≤ 1/(16*(1+|Real.log (|Lambda|)/Real.log 4|)) :=
    (heSmall.trans_le (min_le_right _ _)).le
  have hu1 : -1 ≤ uIn := by linarith only [huO.1,hUO.2]
  have horder := HO c hc uIn huO eps ⟨he.1,lt_min (heSmall.trans_le (min_le_left _ _)) he1⟩
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have hDreg : D = regionIEps uIn (uEps eps) c Lambda eps := hdomE
  have hcommon : D ⊆ T.domain := by
    rw [hdomB,hDreg]
    exact RrChainA.rrP_enlargedRegionInclusion hLambda hc0 hc1 he.1 he16 hu1 hecut
  have hsD := Model2.isDoubleNullSolution_mono T.solution hcommon T.solutionEps.2.1
  have hsB := T.solution
  have hsE := T.solutionEps
  have hdBj := hdB
  have hdEj := hdE
  rw [hdomB] at hsB hdBj
  rw [hdomE] at hsE hdEj
  have hJ := HJ epsRR c uIn eps hc huJ he T.OmegaSq T.radius T.phi
    T.OmegaEpsSq T.radiusEps T.phiEps hsB hdBj hsE hdEj
  rw [← hdomE] at hJ
  have hsB2 : IsDoubleNullSolution 2 Lambda
      (regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn) T.OmegaSq T.radius T.phi :=
    ⟨le_rfl,hsB.2.1,hsB.2.2.1.of_le (by norm_num),hsB.2.2.2.1.of_le (by norm_num),
      hsB.2.2.2.2.1.of_le (by norm_num),hsB.2.2.2.2.2⟩
  have hK : 0 < curveCoeffEps c Lambda 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hLambda) (by norm_num)
  have hRad := rr63Dc2I2_backgroundRadiusGeometry (uE := uEps eps) hK hLambda.le hsB2 hdBj
  have huE0 : uIn ∈ Ico (-UE0) 0 :=
    ⟨by have H : UE ≤ UE0 := min_le_left _ _; linarith only [huE.1,H],huE.2⟩
  have huRad : uIn ∈ Ico (-URad) 0 :=
    ⟨by have H : UE ≤ URad := (min_le_right _ _).trans (min_le_left _ _); linarith only [huE.1,H],huE.2⟩
  have hmixed : ∀ q ∈ D,
      |partialU D (partialV D (radiusDifference T.radius T.radiusEps)) q| ≤
        K*eps*T.radius q*|q.1/q.2|^(c^2+theta) := by
    intro q hq
    simpa only [K,mul_comm,mul_left_comm,mul_assoc] using HMixed q hq
  have HB5 := HRad c uIn eps hc huRad heRad' T hdomB hdomE hdB hdE hmixed
  have hEnergy := HE uIn hu huE0 eps he T hdomB hdomE hdB hdE HMixed
  have huF : uIn ∈ Ico (-UF) 0 :=
    ⟨by have H : UE ≤ UF := (min_le_right _ _).trans (min_le_right _ _); linarith only [huE.1,H],huE.2⟩
  have heF' : eps ∈ Ioo 0 (min eF (eps1 uIn)) :=
    ⟨he.1,lt_min (heSmallAll.trans_le ((min_le_right _ _).trans (min_le_right _ _))) he1⟩
  have hForce := HF c uIn eps hc huF heF' T hdomB hdomE hdB hdE (HMixed)
  let E := eps*theta⁻¹
  have hE : 0 ≤ E := mul_nonneg he.1.le (inv_pos.mpr ht.1).le
  have hA (q : ℝ × ℝ) (hq : q ∈ D) :
      |partialV D f q| ≤ CJ*E*(T.radius q)^2*Z q ∧
      |partialU D f q| ≤ CJ*E*(T.radius q)^2*Z q := by
    have hqR : q ∈ regionIEps uIn (uEps eps) c Lambda eps := hdomE ▸ hq
    by_cases heq : q.1 = q.2
    · have hqq : q = (q.1,q.1) := Prod.ext rfl heq.symm
      obtain ⟨_,_,_,_,_,_,_,_,hjet⟩ := hJ.2 q.1 ⟨hqR.1,hqR.2.1⟩
      have hv := hjet 0 1 (by norm_num)
      have hu' := hjet 1 0 (by norm_num)
      simp only [Function.iterate_succ_apply',Function.iterate_zero_apply] at hv hu'
      have hZd : 0 ≤ Z (q.1,q.1) := by dsimp [Z]; positivity
      rw [hqq,hv,hu',abs_zero]
      constructor <;> positivity
    · have hlt : q.1 < q.2 := lt_of_le_of_ne hqR.2.2.1 heq
      have hqB : q ∈ regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn := hdomB ▸ hcommon hq
      have hrg := hRad q hqB
      have hsub : deltaTriangle (uEps eps) q ⊆ D := by
        rw [hDreg]
        exact rr63Dc2I2_triangleInRegion hce (uEps_neg he.1) hqR
      have hpiall : ∀ z ∈ deltaTriangle (uEps eps) q, z ∈ closure (interior D) := by
        intro z hz
        rw [hDreg]
        exact horder.2.2 (hdomE ▸ hsub hz)
      have hgeom : ∀ z ∈ deltaTriangle (uEps eps) q,
          0 ≤ T.radius z ∧ T.radius z ≤ T.radius q ∧ T.radius z/3 ≤ T.radiusEps z ∧
          1/4 ≤ partialV D T.radiusEps z ∧ partialV D T.radiusEps z ≤ 3/4 ∧
          1/4 ≤ -partialU D T.radiusEps z ∧ -partialU D T.radiusEps z ≤ 3/4 := by
        intro z hz
        obtain ⟨r0,compLo,rBLo,pLo,pHi,qLo,qHi,_dv,_du,_coef⟩ :=
          HB5 z (hsub hz)
        have hzR : z ∈ regionIEps uIn (uEps eps) c Lambda eps := hdomE ▸ hsub hz
        refine ⟨le_trans (div_nonneg (sub_nonneg.mpr hzR.2.2.1) (by norm_num)) rBLo,
          hrg.2.2 z hz,compLo,by linarith only [pLo],pHi,qLo,qHi⟩
      have hpos : ∀ z ∈ deltaTriangle (uEps eps) q, z.1 < z.2 → 0 < T.radius z := by
        intro z hz hzlt
        exact lt_of_lt_of_le (by linarith only [hzlt])
          (HB5 z (hsub hz)).2.2.1
      have hZv : ∀ z ∈ deltaTriangle (uEps eps) q, 0 ≤ Z z ∧ Z z ≤ Z q := by
        intro z hz
        have hvq : q.2 < 0 := hqR.2.2.2.trans_lt
          (vCurveEps_neg c Lambda eps q.1 hLambda hce (hqR.2.1.trans_lt (uEps_neg he.1)))
        have H := (rr63Dc2I2_weightMonotone hvq
          (show 0 ≤ c^2-1/2+theta by linarith only [hc0,ht.1]) (sq_nonneg c) hz).1
        refine ⟨by dsimp [Z]; positivity,?_⟩
        simpa only [show -(c^2-1/2+theta)-1 = -c^2-1/2-theta by ring] using H
      have hzcentre (s : ℝ) (hs' : (s,s) ∈ deltaTriangle (uEps eps) q) : T.radiusEps (s,s) = 0 :=
        (hdE.1 _ (hsub hs')).2.mpr rfl
      have hzcone (v : ℝ) (hv : (uEps eps,v) ∈ deltaTriangle (uEps eps) q) :
          f (uEps eps,v) = 0 ∧ partialV D f (uEps eps,v) = 0 := by
        have hvR : (uEps eps,v) ∈ regionIEps uIn (uEps eps) c Lambda eps := hdomE ▸ hsub hv
        exact rr63C_zeroCone T hcommon v ⟨hvR.2.2.1,hvR.2.2.2⟩
      have H := rr63Dc2I2_firstJetsTriangle hsD T.solutionEps hLambda.le hCE.le hF.le hE
        hlt hqR.2.1 hrg.2.1 hsub hpiall hgeom hpos hZv hzcentre hzcone
        (fun z hz => by simpa only [E,mul_assoc] using (hEnergy z (hsub hz)).2)
        (fun z hz => by simpa only [E,mul_assoc] using hForce z (hsub hz))
      exact H
  have hpR : p ∈ regionIEps uIn (uEps eps) c Lambda eps := hdomE ▸ hp
  have hpB : p ∈ regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn := hdomB ▸ hcommon hp
  have hRgp := hRad p hpB
  have hZp : 0 ≤ Z p := by dsimp [Z]; positivity
  have hrp : 0 ≤ T.radius p := hRgp.1
  have hCubic : |f p| ≤ CE*E*(T.radius p)^3*Z p := by
    simpa only [E,mul_assoc] using (hEnergy p hp).2
  have hseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
    rw [hDreg]
    exact ⟨hpR.1,hpR.2.1,ht'.1,ht'.2.trans hpR.2.2.2⟩
  have hzero : f (p.1,p.1) = 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,hjet⟩ := hJ.2 p.1 ⟨hpR.1,hpR.2.1⟩
    simpa only [Function.iterate_zero_apply] using hjet 0 0 (by norm_num)
  let a := c^2-1/2+theta
  have ha : 0 < a := by dsimp [a]; linarith only [hc0,ht.1]
  have haLower : (3/8 : ℝ) ≤ a := by dsimp [a]; linarith only [hc0,ht.1]
  have hv : p.2 < 0 := hpR.2.2.2.trans_lt
    (vCurveEps_neg c Lambda eps p.1 hLambda hce (hpR.2.1.trans_lt (uEps_neg he.1)))
  have hSecond := rr63Dc2I2_secondC0 T.solutionEps.2.1 (hJ.1.of_le (by norm_num)) hpR.2.2.1 hv ha
    hRgp.1 (mul_nonneg hCJ hE) hseg hzero
    (fun t ht' => ⟨(hRad (p.1,t) (hdomB ▸ hcommon (hseg t ht'))).1,
      hRgp.2.2 (p.1,t) ⟨le_rfl,hpR.2.1,ht'.1,ht'.2⟩⟩)
    (fun t ht' => by
      simpa only [Z,a,show -(c^2-1/2+theta)-1 = -c^2-1/2-theta by ring,mul_assoc]
        using (hA (p.1,t) (hseg t ht')).1)
  have hZeq : |p.1|^a*|p.2|^(-a-1) = Z p := by
    dsimp only [a,Z]
    congr 1
    congr 1
    ring
  rw [hZeq] at hSecond
  have hCoef : CJ*E/a ≤ ((8/3)*CJ)*E := by
    apply (div_le_iff₀ ha).2
    have H := mul_le_mul_of_nonneg_left haLower (show 0 ≤ ((8/3)*CJ)*E by positivity)
    nlinarith only [H]
  have hSecond' : |f p| ≤ ((8/3)*CJ)*E*(T.radius p)^2*Z p*|p.2| :=
    hSecond.trans (by change (CJ*E/a)*(T.radius p)^2*Z p*|p.2| ≤ _; gcongr)
  have hMixed : |partialU D (partialV D f) p| ≤ CM*E*T.radius p*Z p := by
    by_cases heq : p.1 = p.2
    · have hpp : p = (p.1,p.1) := Prod.ext rfl heq.symm
      obtain ⟨_,_,_,_,_,_,_,_,hjet⟩ := hJ.2 p.1 ⟨hpR.1,hpR.2.1⟩
      have H := hjet 1 1 (by norm_num)
      simp only [Function.iterate_succ_apply',Function.iterate_zero_apply] at H
      rw [hpp,H,abs_zero]
      have hr := hRgp.1
      rw [hpp] at hr hZp
      positivity
    · have hlt : p.1 < p.2 := lt_of_le_of_ne hpR.2.2.1 heq
      obtain ⟨r0,compLo,rBLo,pLo,pHi,qLo,qHi,_dv,_du,_coef⟩ :=
        HB5 p hp
      have hr : 0 < T.radius p := lt_of_lt_of_le (by linarith only [hlt]) rBLo
      have hpabs : |partialV D T.radiusEps p| ≤ 3/4 := abs_le.mpr ⟨by linarith only [pLo],pHi⟩
      have hqabs : |partialU D T.radiusEps p| ≤ 3/4 := abs_le.mpr ⟨by linarith only [qHi],by linarith only [qLo]⟩
      have hAv : |partialV D f p| ≤ CJ*eps*theta⁻¹*(T.radius p)^2*Z p := by
        simpa only [E,mul_assoc] using (hA p hp).1
      have hAu : |partialU D f p| ≤ CJ*eps*theta⁻¹*(T.radius p)^2*Z p := by
        simpa only [E,mul_assoc] using (hA p hp).2
      have H := rr63Dc2I2_mixedFromFirstJets hr compLo (rrF1D_scalar hsD T.solutionEps (eps := eps) hp)
        hpabs hqabs (hForce p hp) hAv hAu
      simpa only [CM,E,mul_assoc] using H
  have hEc := mul_le_mul_of_nonneg_right hEC
    (show 0 ≤ theta⁻¹^2*eps^2*(T.radius p)^5*(Z p)^2 by positivity)
  have hfc := mul_le_mul_of_nonneg_right hEC
    (show 0 ≤ E*(T.radius p)^3*Z p by positivity)
  have hsc := mul_le_mul_of_nonneg_right hSC
    (show 0 ≤ E*(T.radius p)^2*Z p*|p.2| by positivity)
  have hjc := mul_le_mul_of_nonneg_right hJC
    (show 0 ≤ E*(T.radius p)^2*Z p by positivity)
  have hmc := mul_le_mul_of_nonneg_right hMC
    (show 0 ≤ E*T.radius p*Z p by positivity)
  refine ⟨(hEnergy p hp).1.trans (by simpa only [mul_assoc] using hEc),?_,?_,?_,?_⟩
  · have h1 : |f p| ≤ (C*E)*((T.radius p)^3*Z p) :=
      hCubic.trans (by simpa only [mul_assoc] using hfc)
    have h2 : |f p| ≤ (C*E)*((T.radius p)^2*Z p*|p.2|) :=
      hSecond'.trans (by simpa only [mul_assoc] using hsc)
    have H := le_min h1 h2
    rw [← mul_min_of_nonneg _ _ (mul_nonneg hC.le hE)] at H
    simpa only [E,mul_assoc] using H
  · have H := (hA p hp).1.trans (by simpa only [mul_assoc] using hjc)
    simpa only [E,mul_assoc] using H
  · have H := (hA p hp).2.trans (by simpa only [mul_assoc] using hjc)
    simpa only [E,mul_assoc] using H
  · have H := hMixed.trans (by simpa only [mul_assoc] using hmc)
    simpa only [E,mul_assoc] using H

end CriticalCollapse.RrChainB
