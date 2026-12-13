module

public import CriticalCollapse.Proofs.RiEps.HigherMixedThirdScalarOnSource
public import CriticalCollapse.Proofs.RiEps.HigherThirdRadiusOnSource
public import CriticalCollapse.Proofs.RiEps.GraphRectangles

@[expose] public section
namespace CriticalCollapse.RiEps
open Set Filter DoubleNull NCData RrChainB Elem GammaCe Ri211
open scoped Topology

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.7, U7): the pure third
incoming scalar derivative on the prescribed epsilon solution. -/
theorem rieHU_thirdScalar_onSource {n : ℕ} {L eta : ℝ}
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
      ∀ p ∈ D,
        |partialU D (partialU D (partialU D S.phiEps)) p| ≤
          C/|p.1|^3*|p.1/p.2|^(3/2:ℝ) := by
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
  obtain ⟨P,hP,UP,hUP,eP,heP,HP⟩ := rieHU_secondScalar_onSource hn hL heta
  obtain ⟨Z,hZ,UZ,hUZ,eZ,heZ,HZ⟩ := rieHU_mixedThirdScalar_onSource hn hL heta
  obtain ⟨T,hT,UT,hUT,eT,heT,HT⟩ := rieHU_thirdRadius_onSource hn hL heta
  let U0 := min UF (min UN (min UR (min UM (min UJ (min UO (min UP (min UZ UT)))))))
  let e := min eF (min eN (min eR (min eM (min eP (min eZ eT)))))
  let Q := |L/2| *(3*M*R+M)
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  let K := 1+F+N+R+M+W+P+Z+T+Q
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hK1 : 1 ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hW,hP,hZ,hT,hQ0]
  have hKF : F ≤ K := by dsimp [K]; linarith only [hN,hR,hM,hW,hP,hZ,hT,hQ0]
  have hKN : N ≤ K := by dsimp [K]; linarith only [hF,hR,hM,hW,hP,hZ,hT,hQ0]
  have hKR : R ≤ K := by dsimp [K]; linarith only [hF,hN,hM,hW,hP,hZ,hT,hQ0]
  have hKM : M ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hW,hP,hZ,hT,hQ0]
  have hKW : W ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hP,hZ,hT,hQ0]
  have hKP : P ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hW,hZ,hT,hQ0]
  have hKZ : Z ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hW,hP,hT,hQ0]
  have hKT : T ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hW,hP,hZ,hQ0]
  have hKQ : Q ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hW,hP,hZ,hT]
  obtain ⟨C,hC,HC⟩ := scalarWave_thirdU_weighted K hK
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heF.2
  refine ⟨C,hC,U0,lt_min hUF (lt_min hUN (lt_min hUR (lt_min hUM
    (lt_min hUJ.1 (lt_min hUO.1 (lt_min hUP (lt_min hUZ hUT))))))),
    e,⟨lt_min heF.1 (lt_min heN.1 (lt_min heR.1 (lt_min heM
      (lt_min heP.1 (lt_min heZ.1 heT.1))))),he16'⟩,?_⟩
  intro c hc uIn hu eps he S hDB hDE hdB hdE D p hp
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
  have hJ := HJ c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16') S hDB hDE hdB hdE
  have hS := S.solutionEps
  have hP' := HP c hc uIn (liftU (by simp [U0,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hZ' := HZ c hc uIn (liftU (by simp [U0,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hT' := HT c hc uIn (liftU (by simp [U0,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hOrder := HO c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16')
  have hcl : D ⊆ closure (interior D) := by
    change S.domainEps ⊆ closure (interior S.domainEps)
    rw [hDE]
    exact hOrder.2.2
  have huP := hpR.2.1.trans_lt (uEps_neg he.1)
  have hu0 := abs_pos.mpr huP.ne
  let u := |p.1|
  have hu1 : u ≤ 1 := (show |p.1| ≤ |uIn| by
    rw [abs_of_neg huP,abs_of_neg hu.2]; exact neg_le_neg hpR.1).trans hcut
  let z := vCurveEps c L eps p.1
  have hz0 : z < 0 := vCurveEps_neg c L eps p.1 hL hce huP
  have hz : p.1 < z := hOrder.2.1 p.1 ⟨hpR.1,hpR.2.1⟩
  have hmap (t : ℝ) (ht' : t ∈ Icc p.1 z) : (p.1,t) ∈ D := by
    change (p.1,t) ∈ S.domainEps
    rw [hDE]
    exact ⟨hpR.1,hpR.2.1,ht'.1,ht'.2⟩
  let G := fun t => |partialU D (partialU D (partialU D S.phiEps)) (p.1,t)|
  let H := fun t => C/u^3*|p.1/t|^(3/2:ℝ)
  have point (v : ℝ) (hv : v ∈ Ioc p.1 z) : G v ≤ H v := by
    have hv0 := hv.2.trans_lt hz0
    have hvA := abs_pos.mpr hv0.ne
    let X := |p.1/v|
    have hX : 1 ≤ X := by
      rw [show X = |p.1|/|v| from abs_div _ _,one_le_div hvA,abs_of_neg huP,abs_of_neg hv0]
      exact neg_le_neg hv.1.le
    have hseg (t : ℝ) (ht' : t ∈ Icc p.1 v) : (p.1,t) ∈ D :=
      hmap t ⟨ht'.1,ht'.2.trans hv.2⟩
    have hdiag := hseg p.1 ⟨le_rfl,hv.1.le⟩
    have hzR := (hdE.1 _ hdiag).2.mpr rfl
    refine HC hS.2.1 hcl (hS.2.2.2.1.of_le (by norm_num)) hS.2.2.2.2.1
      (fun q hq => by linarith only [(hS.2.2.2.2.2.2 q hq).1])
      hv.1 (show p.1 ∈ Icc p.1 v from ⟨le_rfl,hv.1.le⟩)
      hu0 hu1 hX hseg hzR ?_ ?_
    · intro t ht' _
      rw [hDE]
      have hvR : (p.1,v) ∈ regionIEps uIn (uEps eps) c L eps :=
        ⟨hpR.1,hpR.2.1,hv.1.le,hv.2⟩
      exact epsilonRegion_transport_rectangles hOrder.1 (hDE ▸ hdE) hvR t ht'
    intro t ht'
    let q := (p.1,t)
    have hq : q ∈ D := hseg t ht'
    have hqR : q ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hq
    have ht0 := ht'.2.trans_lt hv0
    have htV := abs_pos.mpr ht0.ne
    let Y := |p.1/t|
    have hYX : Y ≤ X := by
      rw [show Y = |p.1|/|t| from abs_div _ _,show X = |p.1|/|v| from abs_div _ _]
      apply div_le_div_of_nonneg_left hu0.le hvA
      rw [abs_of_neg ht0,abs_of_neg hv0]
      exact neg_le_neg ht'.2
    have hY : 1 ≤ Y := by
      rw [show Y = |p.1|/|t| from abs_div _ _,one_le_div htV,abs_of_neg huP,abs_of_neg ht0]
      exact neg_le_neg ht'.1
    have hYX' := Real.rpow_le_rpow (abs_nonneg _) hYX (by norm_num : 0 ≤ (1/2:ℝ))
    obtain ⟨_,hr,hSlope,hQ,hO,_,_,hUV,_,_,hB⟩ := hM' q hq
    let A := Y^(c^2)
    let J := S.radius q*A
    have hr0 := (hdE.1 q hq).1
    have hb0 : 0 ≤ S.radius q := by linarith only [hr0,hr]
    have hGain : u^2*A ≤ W := by
      have hfull := HW c eps uIn (c^2) hc le_rfl hc1.le he.1 he16 huIn1 q hqR u hu0.le le_rfl
      exact hfull.trans (mul_le_of_le_one_right hW.le (Real.rpow_le_one (abs_nonneg _) hcut hgap))
    have hJScale : J*u ≤ K := calc
      _ = S.radius q*(u*A) := by dsimp [J]; ring
      _ ≤ u*(u*A) := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = u^2*A := by ring
      _ ≤ K := hGain.trans hKW
    have hruv : |partialU D (partialV D S.radiusEps) q| ≤ K*J := by
      refine hUV.trans ?_
      change M*S.radius q*A ≤ K*J
      dsimp only [J]
      rw [mul_assoc]
      gcongr
    have hru1 : |partialU D S.radiusEps q| ≤ 1 := by
      rw [abs_of_nonpos (by linarith only [hQ.1])]
      exact hQ.2.trans (by norm_num)
    have hruu : |partialU D (partialU D S.radiusEps) q| ≤ K*u :=
      (hR' q hq).2.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le).trans
        (mul_le_mul_of_nonneg_right hKR hu0.le))
    have hruuu : |partialU D (partialU D (partialU D S.radiusEps)) q| ≤ K*X := by
      have hl := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hY)
      have hTx : T*(1+Real.log Y) ≤ T*X :=
        mul_le_mul_of_nonneg_left (by linarith only [hl,hYX]) hT.le
      exact (hT' q hq).1.trans (hTx.trans (mul_le_mul_of_nonneg_right hKT (by positivity)))
    have hOu : |partialU D S.OmegaEpsSq q| ≤ M*R*A/u := by
      rw [(squaredLapse_pureU_jets hS.2.1 (hS.2.2.1.of_le (by norm_num))
        hS.2.2.2.2.2.1 hq).1,abs_mul]
      calc
        _ ≤ (M*A)*(R/u) := mul_le_mul hO (hR' q hq).1 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hruuv : |partialU D (partialU D (partialV D S.radiusEps)) q| ≤ K*A := by
      rw [(radius_secondU_transport_equation hS hcl hq).1,abs_mul]
      calc
        _ ≤ |L/2| *(|partialU D S.OmegaEpsSq q| * S.radiusEps q+
            |S.OmegaEpsSq q| * |partialU D S.radiusEps q|) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          simpa only [abs_mul,abs_of_nonneg hr0] using abs_add_le
            (partialU D S.OmegaEpsSq q*S.radiusEps q)
            (S.OmegaEpsSq q*partialU D S.radiusEps q)
        _ ≤ |L/2| *((M*R*A/u)*(3*u)+(M*A)*1) := by
          have hrU : S.radiusEps q ≤ 3*u := hr.trans (mul_le_mul_of_nonneg_left hB (by norm_num))
          gcongr
        _ = Q*A := by
          have hd : (M*R*A/u)*(3*u) = (M*R*A)*3 := by
            rw [show (3:ℝ)*u = u*3 by ring, ← mul_assoc,div_mul_cancel₀ _ (show u ≠ 0 from hu0.ne')]
          rw [hd]
          dsimp only [Q]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hKQ (by positivity)
    have hfJ := (hJ.2.2.1 S.phiEps (by simp)).2 q hq
    have hnJ := hJ.2.2.2 q hq
    have hP0 : 0 < partialV D S.radiusEps q := (by norm_num : (0:ℝ) < 1/4).trans_le hSlope.1
    have hP1 : partialV D S.radiusEps q ≤ 1 := hSlope.2.trans (by norm_num)
    obtain ⟨hNu,hNuv,_⟩ := hN' q hq
    rw [hnJ.1] at hNu
    have scalarWeight : |q.1*q.2|^(-1/2:ℝ) = 1/|p.1| *Y^(1/2:ℝ) := by
      rw [abs_mul,show Y = |p.1|/|t| from abs_div _ _,Real.div_rpow hu0.le htV.le,
        Real.mul_rpow hu0.le htV.le,show (-1/2:ℝ) = -(1/2:ℝ) by ring,
        Real.rpow_neg hu0.le,Real.rpow_neg htV.le]
      have hPow : (|p.1|^(1/2:ℝ))^2 = |p.1| := by
        rw [← Real.rpow_mul_natCast hu0.le]
        norm_num
      field_simp [hu0.ne',(Real.rpow_pos_of_pos hu0 (1/2:ℝ)).ne',
        (Real.rpow_pos_of_pos htV (1/2:ℝ)).ne']
      ring_nf
      rw [hPow]
    have hVb := (hF' q hq).trans_eq (show F*|q.1*q.2|^(-1/2:ℝ) =
      F/|p.1| *Y^(1/2:ℝ) by rw [scalarWeight]; ring)
    have hVb' : |partialV D S.phiEps q| ≤ F/|p.1| *Y^(1/2:ℝ) := by
      rw [hfJ.2.1,abs_div,abs_of_pos hP0] at hVb
      exact ((div_le_iff₀ hP0).mp hVb).trans (mul_le_of_le_one_right (by positivity) hP1)
    have hMixed : |partialU D (partialV D S.phiEps) q| ≤ N/|p.1|^2*Y^(1/2:ℝ) := by
      rw [hnJ.2.1,abs_div,abs_of_pos hP0] at hNuv
      rw [partialU_partialV_comm (hS.2.2.2.2.1.of_le (by norm_num)) hS.2.1 hq (hcl hq)]
      exact ((div_le_iff₀ hP0).mp hNuv).trans (mul_le_of_le_one_right (by positivity) hP1)
    have halfWeight {B : ℝ} {k : ℕ} (hBK : B ≤ K) (hB : 0 ≤ B) :
        B/u^k*Y^(1/2:ℝ) ≤ K/u^k*X^(1/2:ℝ) :=
      mul_le_mul (div_le_div_of_nonneg_right hBK (pow_nonneg hu0.le _)) hYX'
        (by positivity) (by positivity)
    have threeHalfWeight := Real.rpow_le_rpow (abs_nonneg _) hYX (by norm_num : 0 ≤ (3/2:ℝ))
    exact ⟨hSlope.1,hru1.trans hK1,hruu,hruuu,J,A,hJScale,by
        rw [mul_comm]
        exact hGain.trans (hKW.trans (le_mul_of_one_le_right hK hX)),
      hruv,hruuv,hNu.trans (div_le_div_of_nonneg_right hKN hu0.le),
      hVb'.trans (by simpa only [pow_one] using halfWeight (k := 1) hKF hF.le),
      hMixed.trans (halfWeight (k := 2) hKN hN.le),
      (hP' q hq).1.trans (halfWeight (k := 2) hKP hP.le),
      (hZ' q hq).trans (mul_le_mul (div_le_div_of_nonneg_right hKZ (pow_nonneg hu0.le _))
        threeHalfWeight (by positivity) (by positivity))⟩
  rcases eq_or_lt_of_le hpR.2.2.1 with hDiag | hOff
  · have hcD := hS.2.1
    have hFun : ContinuousOn G (Icc p.1 z) :=
      ((contDiffOn_partialU (n := 0) (contDiffOn_partialU (n := 1)
        (contDiffOn_partialU (n := 2) hS.2.2.2.2.1 hcD) hcD) hcD).continuousOn.abs.comp
        (by fun_prop) hmap)
    have hW : ContinuousOn H (Icc p.1 z) := by
      have h0 : ContinuousOn (fun t : ℝ => p.1/t) (Icc p.1 z) :=
        continuousOn_const.div continuousOn_id (fun t ht' => (ht'.2.trans_lt hz0).ne)
      exact continuousOn_const.mul (h0.abs.rpow_const (fun t ht' => Or.inr (by norm_num)))
    have hclose : p.1 ∈ closure (Ioo p.1 z) := by rw [closure_Ioo hz.ne]; exact ⟨le_rfl,hz.le⟩
    let : NeBot (𝓝[Ioo p.1 z] p.1) := mem_closure_iff_nhdsWithin_neBot.mp hclose
    have hh := le_of_tendsto_of_tendsto
      ((hFun p.1 ⟨le_rfl,hz.le⟩).mono Ioo_subset_Icc_self)
      ((hW p.1 ⟨le_rfl,hz.le⟩).mono Ioo_subset_Icc_self)
      (eventually_mem_nhdsWithin.mono (fun t ht' => point t ⟨ht'.1,ht'.2.le⟩))
    have ep : (p.1,p.1) = p := Prod.ext rfl hDiag
    change |partialU D (partialU D (partialU D S.phiEps)) (p.1,p.1)| ≤ C/u^3*|p.1/p.1|^(3/2:ℝ) at hh
    rw [ep] at hh
    simpa only [u,hDiag] using hh
  · simpa only [G,H,Prod.eta] using point p.2 ⟨hOff,hpR.2.2.2⟩

end CriticalCollapse.RiEps
