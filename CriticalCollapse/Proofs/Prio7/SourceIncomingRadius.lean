module

public import CriticalCollapse.Proofs.Prio7.SourceDifferenceBootstrap
public import CriticalCollapse.Proofs.Prio7.IncomingRadiusRecovery
public import CriticalCollapse.Proofs.Prio7.IncomingScalarWeights

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData Ri211 RiEps Elem GammaCe RrChainB

/-- RR-63-DC2 (RR-63D-C2 §5.1). Supply the actual metric and scalar weights on every outgoing segment. -/
private theorem incomingRadiusSourceBounds {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ B > 0, ∃ uRR > 0, ∃ epsRR > 0, epsRR ≤ 1/16 ∧
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let dr := radiusDifference S.radius S.radiusEps
      let f := scalarDifference S.phi S.phiEps eps
      let a := c^2+theta
      let δ := (1-c^2)*(3+2*c^2)/2-4*theta
      let E := eps*theta⁻¹
      D ⊆ S.domain ∧ D ⊆ closure (interior D) ∧
      (∀ t : ℝ, (t,t) ∈ D → UniqueDiffWithinAt ℝ {z : ℝ | (z,z) ∈ D} t) ∧
      ∀ p ∈ D, p.2 < 0 ∧ |p.1| ≤ 1 ∧
      (∀ t ∈ Ioo p.1 p.2,
        let q : ℝ × ℝ := (p.1,t)
        0 ≤ S.radius q ∧ S.radius q ≤ |p.1| ∧
        |S.OmegaSq q| ≤ B*|p.1/t|^(c^2) ∧ |S.OmegaEpsSq q| ≤ B*|p.1/t|^(c^2) ∧
        |S.OmegaEpsSq q-S.OmegaSq q| ≤ B*E*|p.1/t|^a ∧ |partialU D S.radiusEps q| ≤ 1 ∧
        |dr q| ≤ B*E*(S.radius q)^2*|p.1| ∧
        |partialU D dr q| ≤ B*E*S.radius q*|p.1| ∧
        |partialU D (fun z => Real.log (S.OmegaSq z)) q| ≤ B/|p.1|) ∧
      (∀ t ∈ Ioo p.1 p.2,
        let q : ℝ × ℝ := (p.1,t)
        |partialU D S.phi q| ≤ B/|p.1| ∧
        |partialV D S.phi q| ≤ B*|p.1|^(-1/2 : ℝ)*|t|^(-1/2 : ℝ) ∧
        |partialV D S.phiEps q| ≤ B*|p.1|^(-1/2 : ℝ)*|t|^(-1/2 : ℝ) ∧
        |partialU D f q| ≤ B*E*|p.1|^δ ∧
        |partialV D f q| ≤ B*E*(|p.1| *|p.1/t|^a+|p.1|^δ)) := by
  intro theta
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 40*(n:ℝ) := by positivity
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 hden,div_le_div_of_nonneg_right heta.2 hden.le⟩
  have htHalf : theta ≤ 1/2 := ht.2.trans ((div_le_iff₀ hden).2 (by linarith only [hnR]))
  have htInv : 1 ≤ theta⁻¹ := (one_le_inv₀ ht.1).mpr (htHalf.trans (by norm_num))
  have htInv0 : 0 ≤ theta⁻¹ := inv_nonneg.mpr ht.1.le
  obtain ⟨_,_,_,_,UM,hUM,hUM1,eM,heM,heM16,heMP,HM⟩ :=
    rr63Dc2_sourceOutgoingPotential hn hL ht
  obtain ⟨CD,hCD,UD,hUD,eD,heD,HD⟩ := rr63Db_sourceContract hn hL heta
  obtain ⟨CC,hCC,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨CR,hCR,UR,hUR,_,HR⟩ := rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨CG,hCG,UG,hUG,hUG1,HG⟩ := rr63E_backgroundGammaBounds hn hL
  obtain ⟨CE,hCE,UE,hUE,_,eE,heE,_,_,HE⟩ := rr63Dc2_sourceOutgoingGammaBounds hn hL ht
  obtain ⟨CX,hCX,UX,hUX,eX,heX,HX⟩ := rr63Db_sourceGammaSharp hn hL ht
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_actualSmallWeight hn hL
  obtain ⟨UI,hUI,_,HI⟩ := rr63Dc2_sourceIntrinsicWeights hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  let U := min UM (min UD (min UC (min UR (min UG (min UE (min UX (min UI UO)))))))
  let e := min eM (min eD (min eC (min eE eX)))
  let K := CD+CC+CR+CG+CE+CX
  let B := 2*K+K^2+CD*(W+1)
  have hCR0 : 0 < CR := zero_lt_one.trans_le hCR
  have hCG0 : 0 < CG := zero_lt_one.trans_le hCG
  have hK : 0 < K := by dsimp [K]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,U,lt_min hUM (lt_min hUD (lt_min hUC (lt_min hUR
    (lt_min hUG (lt_min hUE (lt_min hUX (lt_min hUI hUO.1))))))),e,
    lt_min heM (lt_min heD (lt_min heC (lt_min heE heX))),
    (min_le_left _ _).trans heM16,?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D dr f a δ E
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) (0:ℝ) :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo (0:ℝ) (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have cutU0 : U ≤ UM := min_le_left _ _
  have cutU1 : U ≤ UD := (min_le_right _ _).trans (min_le_left _ _)
  have cutU2 : U ≤ UC := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have cutU3 : U ≤ UR := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have cutU4 : U ≤ UG := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have cutU5 : U ≤ UE := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have cutU6 : U ≤ UX := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have cutU7 : U ≤ UI := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
  have cutU8 : U ≤ UO := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))
  have cute0 : e ≤ eM := min_le_left _ _
  have cute1 : e ≤ eD := (min_le_right _ _).trans (min_le_left _ _)
  have cute2 : e ≤ eC := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have cute3 : e ≤ eE := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have cute4 : e ≤ eX := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have he16 := cute0.trans heM16
  have he16' := he.2.le.trans ((min_le_left _ _).trans he16)
  have heP := cute0.trans heMP
  have he1 : eps ≤ 1 := he16'.trans (by norm_num)
  have he0 := he.1.le
  have hEeps : eps ≤ eps*theta⁻¹ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left htInv he0
  obtain ⟨hsub,hclos,hGeo⟩ := HM c hc uIn (liftU cutU0) eps (liftE cute0)
    S hdomB hdomE hdB hdE
  have hs := Model2.isDoubleNullSolution_mono S.solution hsub S.solutionEps.2.1
  have hOrder := HO c hc uIn (liftU cutU8) eps (liftE he16)
  have hdiag (t : ℝ) (ht' : (t,t) ∈ D) : UniqueDiffWithinAt ℝ {z : ℝ | (z,z) ∈ D} t := by
    have hpR : (t,t) ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ ht'
    exact (uniqueDiffOn_Icc hOrder.1 t ⟨hpR.1,hpR.2.1⟩).mono (by
      intro z hz
      change (z,z) ∈ D
      rw [show D = regionIEps uIn (uEps eps) c L eps from hdomE]
      exact ⟨hz.1,hz.2,le_rfl,(hOrder.2.1 z hz).le⟩)
  have hD := HD c hc uIn (liftU cutU1) eps (liftE cute1) S hdomB hdomE hdB hdE
  have hCrows := HC c hc uIn (liftU cutU2) eps (liftE cute2) S hdomB hdomE hdB hdE
  have hR := HR U e cutU3 he16 heP c hc uIn hu eps he S hdomB hdomE hdB
  have hE := HE c hc uIn (liftU cutU5) eps (liftE cute3) S hdomB hdomE hdB hdE
  have hX := HX c hc uIn (liftU cutU6) eps (liftE cute4) S hdomB hdomE hdB hdE
  have hIS := HI U e cutU7 he16 heP c hc uIn hu eps he S hdomB hdomE hdB
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hUIn1 := huAbs.trans (cutU0.trans hUM1)
  have hIn1 : -1 ≤ uIn := by linarith only [hUIn1,neg_abs_le uIn]
  obtain ⟨_,_,hGamma⟩ := HG c uIn hc hu.2 (huAbs.trans cutU4)
    S.OmegaSq S.radius S.phi (hdomB ▸ S.solution) (hdomB ▸ hdB)
  have hDreg : D = regionIEps uIn (uEps eps) c L eps := hdomE
  refine ⟨hsub,hclos,hdiag,?_⟩
  intro p hp
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hDreg ▸ hp
  have hv := (hGeo p hp).1
  have hU1 : |p.1| ≤ 1 := by
    rw [abs_of_neg (hpR.2.2.1.trans_lt hv)]
    linarith only [hpR.1,hIn1]
  obtain ⟨_,_,hδ,ha,hMargin⟩ := rr63Dc2_incomingSourceExponents hn hc heta
  have hKδ : CD ≤ K := by dsimp only [K]; linarith only [hCC,hCR,hCG,hCE,hCX]
  have hKC : CC ≤ K := by dsimp only [K]; linarith only [hCD,hCR,hCG,hCE,hCX]
  have hKR : CR ≤ K := by dsimp only [K]; linarith only [hCD,hCC,hCG,hCE,hCX]
  have hKG : CG ≤ K := by dsimp only [K]; linarith only [hCD,hCC,hCR,hCE,hCX]
  have hKE : CE ≤ K := by dsimp only [K]; linarith only [hCD,hCC,hCR,hCG,hCX]
  have hKX : CX ≤ K := by dsimp only [K]; linarith only [hCD,hCC,hCR,hCG,hCE]
  have hKB : K ≤ B := by
    dsimp only [B]
    nlinarith only [hK,sq_nonneg K,mul_nonneg hCD.le (by linarith only [hW] : 0 ≤ W+1)]
  have hCB : CC ≤ B := hKC.trans hKB
  have hRB : CR ≤ B := hKR.trans hKB
  have hEB : CE ≤ B := hKE.trans hKB
  have hKdiff : K+K^2*1 ≤ B := by
    dsimp only [B]
    nlinarith only [hK,mul_nonneg hCD.le (by linarith only [hW] : 0 ≤ W+1)]
  have hseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
    rw [hDreg]
    exact ⟨hpR.1,hpR.2.1,ht'.1,ht'.2.trans hpR.2.2.2⟩
  refine ⟨hv,hU1,?_,?_⟩
  · intro t ht'

    have hq := hseg t ⟨ht'.1.le,ht'.2.le⟩
    let q := (p.1,t)
    have hqD := hsub hq
    have hqB : q ∈ regionK (c^2) (curveCoeffEps c L 0/4) uIn := hdomB ▸ hqD
    obtain ⟨hvB,hgap,hlo,hhi,hVj,hUj,_,_⟩ := hGeo q hq
    obtain ⟨_,_,_,_,hr,hrU,rv,_,_,_,hOb,_,hlu⟩ := hR q hq
    obtain ⟨_,_,hRV,hRU,hR0⟩ := hCrows q hq
    let X := |p.1/t|
    have hv0 : 0 < partialV D S.radius q :=
      (by norm_num : (0:ℝ) < 1/2).trans_le rv
    have hve0 : 0 < partialV D S.radiusEps q :=
      (by norm_num : (0:ℝ) < 1/4).trans_le hVj.1
    have hVj1 : |partialV D S.radiusEps q| ≤ 1 := by
      rw [abs_of_pos hve0]
      exact hVj.2.trans (by norm_num)
    have hUj1 : |partialU D S.radiusEps q| ≤ 1 := abs_le.mpr
      (by constructor <;> linarith only [hUj.1,hUj.2])
    have hGo := (hGamma q hqB).1
    rw [← hdomB] at hGo
    have hEq := Model2.partialV_subset hsub hs.2.1 hq
      (S.solution.2.2.2.1.differentiableOn (by norm_num) q hqD)
    have hGammaD := (hX q hq).1
    change |S.OmegaSq q/partialV S.domain S.radius q| ≤ CG*X^(c^2) at hGo
    change |S.OmegaEpsSq q/partialV D S.radiusEps q-S.OmegaSq q/partialV S.domain S.radius q| ≤
      CX*eps*X^(c^2+theta) at hGammaD
    rw [← hEq] at hGo hGammaD
    have hLo := (hE q hq).1
    change |S.OmegaEpsSq q/partialV D S.radiusEps q| ≤ CE*X^(c^2) at hLo
    rw [abs_div,abs_of_pos hve0,div_le_iff₀ hve0] at hLo
    have hOE := hLo.trans (mul_le_of_le_one_right (by positivity) (hVj.2.trans (by norm_num)))
    have hdiff := rr63Dc2_lapseDifferenceGammaBound hs S.solutionEps hq hv0.ne' hve0.ne'
      hK.le (mul_nonneg he0 htInv0) (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _) zero_le_one (hIS q hq).1 hVj1
      (hGo.trans (by gcongr))
      (hGammaD.trans (by gcongr))
      (hRV.trans (by gcongr))
    exact ⟨hr,hrU,hOb.trans (by gcongr),hOE.trans (by gcongr),hdiff.trans (by gcongr),
      hUj1,hR0.trans (by gcongr),hRU.trans (by gcongr),hlu.trans (by gcongr)⟩
  · intro t ht'

    have hq := hseg t ⟨ht'.1.le,ht'.2.le⟩
    let q := (p.1,t)
    obtain ⟨hBu,hBv,_,_,_,_,_,_,_,_,_,_,_⟩ := hR q hq
    obtain ⟨_,hfu,hfv,_⟩ := hD q hq
    have ht0 := ht'.2.trans hv
    have hu0 := hpR.2.2.1.trans_lt hv
    have hU0 := abs_pos.mpr hu0.ne
    have hV0 := abs_pos.mpr ht0.ne
    have hVle : |t| ≤ |p.1| := by rw [abs_of_neg ht0,abs_of_neg hu0]; linarith only [ht'.1]
    rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at hBv
    have hBv' : |partialV D S.phi q| ≤ CR*|p.1|^(-1/2 : ℝ)*|t|^(-1/2 : ℝ) :=
      hBv.trans_eq (by change CR*(|p.1|^(-1/2 : ℝ)*|t|^(-1/2 : ℝ)) = _; ring)
    have hWeight : |p.1|^(c^2+1)*|t|^(-c^2)*|p.1/t|^theta = |p.1| *|p.1/t|^a := by
      dsimp only [a]
      rw [Real.rpow_add hU0,Real.rpow_one,Real.rpow_neg hV0.le,abs_div,
        Real.rpow_add (div_pos hU0 hV0),Real.div_rpow hU0.le hV0.le (c^2)]
      ring
    change |partialV D (scalarDifference S.phi S.phiEps eps) q| ≤
      CD*eps*(|p.1|^(c^2+1)*|t|^(-c^2)*|p.1/t|^theta+|p.1|^δ) at hfv
    rw [hWeight] at hfv
    have hSmall := HW c eps uIn hc he.1 he16' hIn1 q (hDreg ▸ hq) |p.1| (abs_nonneg _) le_rfl
    have hpow : 0 ≤ 2-c^2*(c^2+1) := by
      obtain ⟨_,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
      nlinarith only [sq_nonneg (1-c^2),mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ c^2+2 by positivity)]
    have hSmall' : |p.1|^2*(|p.1| /|t|)^(c^2) ≤ W := by
      refine (by simpa only [abs_div] using hSmall : _ ≤ W*|uIn|^(2-c^2*(c^2+1))).trans ?_
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one (abs_nonneg _) hUIn1 hpow) hW.le
    have hDiffJet : partialV D (scalarDifference S.phi S.phiEps eps) q =
        partialV D S.phiEps q-(1-eps)*partialV D S.phi q := by
      have hd := hs.2.2.2.2.1.differentiableOn (by norm_num) q hq
      have hde := S.solutionEps.2.2.2.2.1.differentiableOn (by norm_num) q hq
      unfold scalarDifference
      rw [partialV_sub (hs.2.1 q hq) hde (hd.const_mul _),
        GT03.partialV_const_mul _ (hs.2.1 q hq) hd]
    rw [hDiffJet] at hfv
    have hEphi := rr63Dc2_perturbedScalarVMajorant
      (av := partialV D S.phiEps q) (bv := partialV D S.phi q) hU0 hV0 hVle hU1 htHalf hδ
      ⟨he0,he1⟩ hCR0.le hCD.le hW.le hSmall' hBv'
      (by simpa only [abs_div,q,scalarDifference,a] using hfv)
    have hBp : CR+CD*(W+1) ≤ B := by dsimp only [B]; nlinarith only [hKR,hK,sq_nonneg K]
    have hCD' := hKδ.trans hKB
    have hfv' : |partialV D (scalarDifference S.phi S.phiEps eps) q| ≤
        CD*eps*(|p.1| *|p.1/t|^a+|p.1|^δ) := by
      rw [hDiffJet]
      exact hfv
    exact ⟨hBu.trans (by gcongr),hBv'.trans (by gcongr),hEphi.trans (by gcongr),
      hfu.trans (by gcongr),hfv'.trans (by gcongr)⟩

/-- Graph node RR-63-DC2, D2uu-r (RR-63D-C2 §§5.1–5.2).
The incoming radius jet is recovered on the actual source domain.
The lapse difference is derived from the absolute gamma and radius
differences, and the incoming lapse jet follows by transport. -/
theorem rr63Dc2_sourceIncomingRadius {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ uRR > 0, ∃ epsRR > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let dr := radiusDifference S.radius S.radiusEps
      ∀ p ∈ D, |partialU D (partialU D dr) p| ≤ C*eps*theta⁻¹*|p.1| := by
  intro theta
  obtain ⟨B,hB,U,hU,e,he,he16,H⟩ := incomingRadiusSourceBounds hn hL heta
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < theta := div_pos heta.1 (by positivity)
  let J := 7*B^2+(B^2+|L| /2*B)*(4*(n:ℝ))
  let B₁ := B+(1+theta⁻¹)*J
  let C := (|L| /2)*(B₁+3*B₁^2+B₁^3)*(4*(n:ℝ))
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hB₁ : 0 < B₁ := by dsimp [B₁]; positivity
  have hC : 0 < C := by dsimp [C]; positivity [abs_pos.mpr hL.ne]
  refine ⟨C,hC,U,hU,e,he,?_⟩
  intro c hc uIn hu eps heps S hdomB hdomE hdB hdE D dr p hp
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  obtain ⟨hsub,hclos,hdiag,hPoint⟩ := H c hc uIn hu eps heps S hdomB hdomE hdB hdE
  obtain ⟨hv,hU1,hBasic,hScalar⟩ := hPoint p hp
  obtain ⟨_,ht1,hδ,ha,hMargin⟩ := rr63Dc2_incomingSourceExponents hn hc heta
  let a := c^2+theta
  let δ := (1-c^2)*(3+2*c^2)/2-4*theta
  let J₀ := 7*B^2+(B^2+|L| /2*B)/(1-a)
  let B₀ := B+(1+theta⁻¹)*J₀
  have htInv := (one_le_inv₀ ht).mpr ht1
  have htInv0 := inv_nonneg.mpr ht.le
  have he0 := heps.1.le
  have he1 : eps ≤ 1 := by
    exact (heps.2.le.trans ((min_le_left _ _).trans he16)).trans (by norm_num)
  have hEeps : eps ≤ eps*theta⁻¹ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left htInv he0
  have hEcap : eps*theta⁻¹ ≤ theta⁻¹ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he1 htInv0
  have hJ₀J : J₀ ≤ J := by
    dsimp only [J₀,J]
    rw [div_eq_mul_inv, ← one_div]
    gcongr
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀,J₀]; positivity [sub_pos.mpr ha]
  have hB₀B₁ : B₀ ≤ B₁ := by dsimp only [B₀,B₁]; gcongr
  have hs := Model2.isDoubleNullSolution_mono S.solution hsub S.solutionEps.2.1
  have hdB' : HasCenterData D (phiCenterLog c) S.OmegaSq S.radius S.phi :=
    NonColl.nonCollapsingData_centerRestrict S.solution hdB hsub S.solutionEps.2.1
  have hseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
    rw [show D = regionIEps uIn (uEps eps) c L eps from hdomE]
    exact ⟨hpR.1,hpR.2.1,ht'.1,ht'.2.trans hpR.2.2.2⟩
  have hEstimate := rr63Dc2_incomingRadiusFromScalarBounds
    (s := c^2) (a := a) (d := δ) (eps := eps) (E := eps*theta⁻¹) (Ecap := theta⁻¹) (B := B)
    hs S.solutionEps hdB' hdE hdiag hclos hpR.2.2.1 hv hU1
    (by dsimp [δ]; linarith only [hδ]) ha (by dsimp [a]; linarith only [ht])
    (mul_nonneg he0 htInv0) htInv0 hEcap hB.le he0 he1 hEeps hseg hBasic hScalar
  change |partialU D (partialU D dr) (p.1,p.2)| ≤
    (|L| /2)*(B₀+3*B₀^2+B₀^3)*(eps*theta⁻¹)*|p.1| /(1-a) at hEstimate
  refine (by simpa only [Prod.mk.eta] using hEstimate : |partialU D (partialU D dr) p| ≤ _).trans ?_
  calc
    _ = (|L| /2)*(B₀+3*B₀^2+B₀^3)*(1/(1-a))*eps*theta⁻¹*|p.1| := by ring
    _ ≤ C*eps*theta⁻¹*|p.1| := by
      dsimp only [C]
      gcongr

end CriticalCollapse.Prio7
