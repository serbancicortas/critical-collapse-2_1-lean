module

public import CriticalCollapse.Proofs.RrChainB.CBootstrapShiftedEnergy
public import CriticalCollapse.Proofs.RrChainB.CBootstrapEnergy
public import CriticalCollapse.Proofs.RrChainB.FromFullC
public import CriticalCollapse.Proofs.Prio7.SourceDeltaContract

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull NCData GammaCe Ri211 RiEps Elem

/-- Graph node RR-63-C (P63-65-RERUNS §3.3, Step C2):
the Step C1 radius bounds yield both the shifted cubic coefficient and the
three forcing terms on the actual epsilon triangle. After the radius
constant the energy constant is fixed before the cone cutoff. -/
theorem rr63C_sourceEnergyBootstrap {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))))
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ M > 0, ∃ U > 0, ∃ eB > 0, ∀ c uIn eps : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      uIn ∈ Ico (-U) 0 → eps ∈ Ioo 0 (min eB (eps1 uIn)) →
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let df := scalarDifference S.phi S.phiEps eps
      let dr := radiusDifference S.radius S.radiusEps
      let beta := 2-c^2*(c^2+1)+c^2*(c^2+1)*(1-c^2)/c^2-4*theta
      ∀ p ∈ D,
        (∀ q ∈ deltaTriangle (uEps eps) p,
          |dr q| ≤ K*eps*(S.radius q)^2*|q.1| ∧
          |partialU D dr q| ≤ K*eps*S.radius q*|q.1| ∧
          |partialU D dr q| ≤ K*eps*(S.radius q)^2*|q.1/q.2|^(c^2+theta) ∧
          |partialV D dr q| ≤ K*eps*(S.radius q)^2*|q.1/q.2|^(c^2+theta)) →
        (∀ q ∈ deltaTriangle (uEps eps) p,
          deltaEnergy D df (uEps eps) q ≤ M*eps^2*S.radius q*|q.1|^beta) →
        deltaEnergy D df (uEps eps) p ≤ (M/2)*eps^2*S.radius p*|p.1|^beta := by
  obtain ⟨P,hP,UP,hUP,hUP1,HP⟩ := Prio7.rr63Dc2_sourceNormalizedScalarBounds hn hL
  obtain ⟨_,_,B,hB,UB,hUB,_hUB1,HB⟩ := Ria279.rr63aU_estimates7 hn hL
  obtain ⟨UJ,hUJ,eJ,heJ,HJ⟩ := rr63Dc2J_actualRegion hn hL
  obtain ⟨CS,hCS,CL,hCL,CP,hCP,HE⟩ := rr63C_bootstrapShiftedEnergyStep hn hL
  let F := 3*K*P
  let G := 12*B+48*K
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have ht1 : theta ≤ 1 := ht.2.trans ((div_le_one (by positivity)).2 (by linarith only [hnR]))
  obtain ⟨M,hM,HM⟩ := rr63C_energyBootstrapConstant (B := F) hCL.le hCP.le ht.1 ht1
  let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
  let a := d+theta
  let tau := 2-a*(a+1)
  have hdn : d*(2*(n:ℝ)) = 2*(n:ℝ)-1 := by dsimp [d]; field_simp
  have hd0 : 0 < d := div_pos (by linarith only [hnR]) (by positivity)
  have htn := (le_div_iff₀ (show 0 < 40*(n:ℝ) by positivity)).mp ht.2
  have ha : a < 1 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 2*(n:ℝ) by positivity)).mp
    dsimp only [a]
    nlinarith only [hdn,htn]
  have ha0 : 0 < a := add_pos hd0 ht.1
  have htau : 0 < tau := by
    dsimp only [tau]
    nlinarith only [mul_pos (sub_pos.mpr ha) (show 0 < a+2 by linarith only [ha0])]
  obtain ⟨US,hUS,HUS⟩ := LocRi191.improveA3_small_rpow (16*G*CS) tau (by positivity) htau
  let U := min UP (min UB (min UJ US))
  let eB := min eJ (min (1/16 : ℝ) (1/(16*(1+|Real.log (|L|)/Real.log 4|))))
  have hU1 : U ≤ 1 := (min_le_left _ _).trans hUP1
  have heB16 : eB ≤ 1/16 := (min_le_right _ _).trans (min_le_left _ _)
  have heBP : eB ≤ 1/(16*(1+|Real.log (|L|)/Real.log 4|)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨M,hM,U,lt_min hUP (lt_min hUB (lt_min hUJ hUS)),
    eB,lt_min heJ (lt_min (by norm_num) (by positivity)),?_⟩
  intro c uIn eps hc hu he S hdomB hdomE hdB hdE D df dr beta p hp hRad hBoot
  have hcut : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have hT : U ≤ min UB (min UJ US) := min_le_right _ _
  have hT' := hT.trans (min_le_right UB (min UJ US))
  have hT'' := hT'.trans (min_le_right UJ US)
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  have he16 : eps ≤ 1/16 := ((he.2.trans_le (min_le_left _ _)).le).trans heB16
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  have heP := ((he.2.trans_le (min_le_left _ _)).le).trans heBP
  have heJ' : eps ∈ Ioo 0 (min eJ (eps1 uIn)) :=
    ⟨he.1,lt_min ((he.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
      (he.2.trans_le (min_le_right _ _))⟩
  have huJ : uIn ∈ Ico (-UJ) 0 :=
    ⟨by linarith only [hu.1,hT'.trans (min_le_left _ _)],hu.2⟩
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have hcommon : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16 hu1 heP
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have hpu := hpR.2.1.trans_lt (uEps_neg he.1)
  have hpv := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce hpu)
  have hsub : deltaTriangle (uEps eps) p ⊆ D := by
    change deltaTriangle (uEps eps) p ⊆ S.domainEps
    rw [hdomE]
    exact rr63Dc2I2_triangleInRegion hce (uEps_neg he.1) hpR
  have hbmem (q : ℝ × ℝ) (hq : q ∈ deltaTriangle (uEps eps) p) :
      q ∈ regionK (c^2) (curveCoeffEps c L 0/4) uIn := hdomB ▸ hcommon (hsub hq)
  have hsB := S.solution
  have hdB' := hdB
  have hsE := S.solutionEps
  have hdE' := hdE
  rw [hdomB] at hsB hdB'
  rw [hdomE] at hsE hdE'
  have hJ := HJ c uIn eps hc huJ heJ' S.OmegaSq S.radius S.phi
    S.OmegaEpsSq S.radiusEps S.phiEps hsB hdB' hsE hdE'
  rw [← hdomE] at hJ
  have hs2 : IsDoubleNullSolution 2 L
      (regionK (c^2) (curveCoeffEps c L 0/4) uIn) S.OmegaSq S.radius S.phi :=
    ⟨le_rfl,hsB.2.1,hsB.2.2.1.of_le (by norm_num),hsB.2.2.2.1.of_le (by norm_num),
      hsB.2.2.2.2.1.of_le (by norm_num),hsB.2.2.2.2.2⟩
  have hKc : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have Hrad := rr63Dc2I2_backgroundRadiusGeometry (uE := uEps eps) hKc hL.le hs2 hdB'
  have HBG := HB c (curveCoeffEps c L 0/4) uIn (rr63Dc2I2_backgroundParameter hn hc)
    hu.2 (hcut.trans (hT.trans (min_le_left _ _))) S.OmegaSq S.radius S.phi hs2 hdB'
  have hposE := rr63Dc2I2_epsilonRadiusLower hL.le hKc hce (uEps_neg he.1) S hdomB hdomE rfl hdB hdE
  have hP' := HP U eB (min_le_left _ _) heB16 heBP c hc uIn hu eps he S hdomB hdomE hdB
  have hEqV (q : ℝ × ℝ) (hq : q ∈ D) : partialV D S.radius q = partialV S.domain S.radius q :=
    Model2.partialV_subset hcommon S.solutionEps.2.1 hq
      (S.solution.2.2.2.1.differentiableOn (by norm_num) q (hcommon hq))
  have hEqU (q : ℝ × ℝ) (hq : q ∈ D) : partialU D S.radius q = partialU S.domain S.radius q :=
    Model2.partialU_subset hcommon S.solutionEps.2.1 hq
      (S.solution.2.2.2.1.differentiableOn (by norm_num) q (hcommon hq))
  have hRa (q : ℝ × ℝ) (hq : q ∈ deltaTriangle (uEps eps) p) :
      S.radius q ≤ 3*(q.2-q.1)/4 :=
    (((HBG.2.2.1.1 q (hbmem q hq)).1).2.2.2.2.2.1)
  have hcomp (q : ℝ × ℝ) (hq : q ∈ deltaTriangle (uEps eps) p) : S.radius q/3 ≤ S.radiusEps q := by
    linarith only [hRa q hq,(hposE q (hsub hq)).2,hq.2.2.1]
  have hRu (q : ℝ × ℝ) (hq : q ∈ deltaTriangle (uEps eps) p) : S.radius q ≤ |q.1| := by
    have hqv := hq.2.2.2.trans_lt hpv
    rw [abs_of_neg (hq.2.2.1.trans_lt hqv)]
    linarith only [hRa q hq,hqv,hq.2.2.1]
  have hAeq : a = c^2+theta := by dsimp [a,d]; rw [hc]
  have hbeta : 0 ≤ beta := by
    have hcne : c ≠ 0 := sq_pos_iff.mp (by linarith only [hc0])
    have Hd : c^2*(c^2+1)*(1-c^2)/c^2 = (c^2+1)*(1-c^2) := by
      field_simp [hcne]
    dsimp only [beta]
    rw [Hd]
    have H := mul_nonneg (show 0 ≤ 1-c^2 by linarith only [hc1]) (show 0 ≤ 2*c^2-1 by linarith only [hc0])
    have Ha : c^2+theta < 1 := hAeq ▸ ha
    nlinarith only [H,Ha,hc0]
  let R := S.radius p
  have hpT : p ∈ deltaTriangle (uEps eps) p := ⟨le_rfl,hpR.2.1,hpR.2.2.1,le_rfl⟩
  have hR : 0 ≤ R := (Hrad p (hbmem p hpT)).1
  have hEq := (Prio7.rrF1D_sourceContract hn hL hc hU1 heB16 heBP
    uIn hu eps he S hdomB hdomE hdB hdE)
  have hCoeff (q : ℝ × ℝ) (hq : q ∈ deltaTriangle (uEps eps) p) (hqt : q.1 < q.2) :
      2*(|partialV D S.radiusEps q-1/2|+|partialU D S.radiusEps q+1/2|)/S.radiusEps q ≤
        G*R*|p.1/p.2|^(c^2+theta) := by
    have hqD := hsub hq
    have hqB := hbmem q hq
    have hqR := (Hrad q hqB).1
    have hqr : 0 < S.radius q := by linarith only [(Hrad q hqB).2.1,hqt]
    have hqv := hq.2.2.2.trans_lt hpv
    have hX : 1 ≤ |q.1/q.2| := by
      rw [abs_div,le_div_iff₀ (abs_pos.mpr hqv.ne),one_mul,abs_of_neg hqv,
        abs_of_neg (hq.2.2.1.trans_lt hqv)]
      exact neg_le_neg hq.2.2.1
    have hX' := Real.rpow_le_rpow_of_exponent_le hX
      (show c^2 ≤ c^2+theta by linarith only [ht.1])
    obtain ⟨_,_,_,_,_,_,eP,_,eU,_,_,_,_,_,_⟩ := HBG.1 q hqB
    rw [← hdomB,← abs_div] at eP eU
    have hPq : |partialV D S.radius q-1/2| ≤ B*(S.radius q)^2*|q.1/q.2|^(c^2+theta) := by
      rw [hEqV q hqD]
      exact eP.trans (mul_le_mul_of_nonneg_left hX' (by positivity))
    have hUq : |partialU D S.radius q+1/2| ≤ B*(S.radius q)^2*|q.1/q.2|^(c^2+theta) := by
      rw [hEqU q hqD]
      refine eU.trans ?_
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hB.le).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hX' (by positivity))
    have hrB := (S.solution.2.2.2.1.mono hcommon).differentiableOn (by norm_num) q hqD
    have hrE := S.solutionEps.2.2.2.1.differentiableOn (by norm_num) q hqD
    have ev : partialV D dr q = partialV D S.radiusEps q-partialV D S.radius q :=
      partialV_sub (S.solutionEps.2.1 q hqD) hrE hrB
    have eu : partialU D dr q = partialU D S.radiusEps q-partialU D S.radius q :=
      partialU_sub (S.solutionEps.2.1 q hqD) hrE hrB
    have hscaled : K*eps*(S.radius q)^2*|q.1/q.2|^(c^2+theta) ≤
        4*K*(S.radius q)^2*|q.1/q.2|^(c^2+theta) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg _) _)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have H := mul_le_mul_of_nonneg_left (show eps ≤ 4 by linarith only [he1]) hK
      linarith only [H]
    have HdV : |partialV D S.radiusEps q-partialV D S.radius q| ≤
        4*K*(S.radius q)^2*|q.1/q.2|^(c^2+theta) := by
      rw [← ev]
      exact (hRad q hq).2.2.2.trans hscaled
    have HdU : |partialU D S.radiusEps q-partialU D S.radius q| ≤
        4*K*(S.radius q)^2*|q.1/q.2|^(c^2+theta) := by
      rw [← eu]
      exact (hRad q hq).2.2.1.trans hscaled
    have HC := rr63Dc2I2_radiusCoefficient hqr (hcomp q hq)
      (Real.rpow_nonneg (abs_nonneg _) _) hB.le hK hPq hUq HdV HdU
    have hXmono := (rr63Dc2I2_weightMonotone (a := 0) (b := c^2+theta)
      hpv (by norm_num) (add_nonneg (sq_nonneg c) ht.1.le) hq).2
    calc
      _ = 2*((|partialV D S.radiusEps q-1/2|+|partialU D S.radiusEps q+1/2|)/S.radiusEps q) := by ring
      _ ≤ 2*((6*B+24*K)*S.radius q*|q.1/q.2|^(c^2+theta)) :=
        mul_le_mul_of_nonneg_left HC (by norm_num)
      _ ≤ 2*((6*B+24*K)*R*|p.1/p.2|^(c^2+theta)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_left ((Hrad p (hbmem p hpT)).2.2 q hq) (by positivity))
          hXmono (by positivity) (by positivity)) (by norm_num)
      _ = _ := by dsimp [G]; ring
  let force := scalarDifferenceForcing D S.radius S.radiusEps S.phi eps
  have hForce (q : ℝ × ℝ) (hq : q ∈ deltaTriangle (uEps eps) p) (hqt : q.1 < q.2) :
      (force q)^2/S.radiusEps q ≤ 6*F^2*eps^2*(R*(|q.1| * |q.2|⁻¹)+
        R^3*(|q.1|^(2*c^2+2*theta-2)*|q.2|^(-2*c^2-2*theta))) := by
    have hqv := hq.2.2.2.trans_lt hpv
    have hqu := hq.2.2.1.trans_lt hqv
    have hU := abs_pos.mpr hqu.ne
    have hV := abs_pos.mpr hqv.ne
    have hr : 0 < S.radius q := by linarith only [(Hrad q (hbmem q hq)).2.1,hqt]
    have hrE : 0 < S.radiusEps q := by linarith only [hcomp q hq,hr]
    let X := |q.1/q.2|
    have hX : 0 < X := abs_pos.mpr (div_ne_zero hqu.ne hqv.ne)
    let H := X^(1/2:ℝ)
    let J := |q.1|^(a-1)*|q.2|^(-a)
    have hH : 0 ≤ H := by dsimp [H]; positivity
    have hJ' : 0 ≤ J := by dsimp [J]; positivity
    have hHid : |q.2|⁻¹*X^(-1/2:ℝ) = |q.1|⁻¹*H := by
      dsimp only [H]
      have HH : X^(-1/2:ℝ)*X = X^(1/2:ℝ) := by
        calc
          _ = X^(-1/2:ℝ)*X^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hX]; congr 1; ring
      calc
        _ = |q.1|⁻¹*(X^(-1/2:ℝ)*X) := by
          dsimp only [X]
          rw [abs_div]
          field_simp [hU.ne',hV.ne']
        _ = _ := by rw [HH]
    have hJid : |q.1| *J = X^(c^2+theta) := by
      dsimp only [J,X]
      rw [← hAeq,abs_div,Real.div_rpow hU.le hV.le,div_eq_mul_inv,← Real.rpow_neg hV.le,
        ← mul_assoc,show |q.1| *|q.1|^(a-1) = |q.1|^a by
          calc
            _ = |q.1|^(1:ℝ)*|q.1|^(a-1) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hU]; congr 1; ring]
    have hBounds := hP' q (hsub hq) hr
    have hFv := hBounds.2.1
    have hFuv := hBounds.2.2.1
    change _ ≤ P/|q.2| *X^(-1/2:ℝ) at hFv
    change _ ≤ P/S.radius q/|q.2| *X^(-1/2:ℝ) at hFuv
    rw [div_eq_mul_inv (P : ℝ) |q.2|,mul_assoc,hHid,← mul_assoc,← div_eq_mul_inv] at hFv
    rw [div_eq_mul_inv (P/S.radius q) |q.2|,mul_assoc,hHid,← mul_assoc,← div_eq_mul_inv] at hFuv
    have hforce := rr63C_sourceForcingBound hr hU hK (zero_le_one.trans hP) he.1.le hJ'
      (hRad q hq).1 (hRad q hq).2.1 (by rw [hJid]; exact (hRad q hq).2.2.2)
      hFuv hFv hBounds.1
    have Hsq := rr63C_forcingSquareMajorant hF he.1.le hr.le hrE
      (by linarith only [hcomp q hq]) hH hJ' hforce
    have hHs : H^2 = |q.1| * |q.2|⁻¹ := by
      dsimp only [H]
      rw [← Real.rpow_mul_natCast hX.le,show (1/2:ℝ)*(2:ℕ) = 1 by norm_num,Real.rpow_one]
      dsimp only [X]
      rw [abs_div,div_eq_mul_inv]
    have hJs : J^2 = |q.1|^(2*c^2+2*theta-2)*|q.2|^(-2*c^2-2*theta) := by
      dsimp only [J]
      rw [mul_pow,← Real.rpow_mul_natCast hU.le,← Real.rpow_mul_natCast hV.le,hAeq]
      norm_num only [Nat.cast_ofNat]
      congr 2 <;> ring
    rw [← hHs,← hJs]
    exact Hsq.trans (by
      have hRmono := (Hrad p (hbmem p hpT)).2.2 q hq
      have hp3 := pow_le_pow_left₀ hr.le hRmono 3
      gcongr)
  have hEnergy := HE c theta eps uIn hc ht (by rw [← hAeq]; exact ha.le) he.1 he16 hu1
    p hpR R G F M hR (hRu p hpT) (Hrad p (hbmem p hpT)).2.1 hG hF hM.le
    D df S.radiusEps force S.solutionEps.2.1 (hJ.1.of_le (by norm_num)) hsub
    (fun s hs => by
      obtain ⟨_,_,_,_,_,_,_,_,hj⟩ := hJ.2 s ⟨hpR.1.trans hs.1,hs.2.trans (min_le_right _ _)⟩
      exact ⟨by simpa using hj 1 0 (by norm_num),by simpa using hj 0 1 (by norm_num)⟩)
    (fun t ht' => by
      have hpt : (uEps eps,t) ∈ regionIEps uIn (uEps eps) c L eps :=
        hdomE ▸ hsub ⟨hpR.2.1,le_rfl,ht'.1,ht'.2⟩
      exact (hEq.2 t ⟨ht'.1,hpt.2.2.2⟩).2.1)
    (fun q hq => (hEq.1 q (hsub hq)).2.2.1)
    (fun q hq hlt => by linarith only [hlt,(hposE q (hsub hq)).2])
    hCoeff hForce (fun q hq => by
      have hUm : |q.1| ≤ |p.1| := by
        rw [abs_of_neg ((hq.2.2.1.trans hq.2.2.2).trans_lt hpv),abs_of_neg hpu]
        exact neg_le_neg hq.1
      have hm := (Hrad p (hbmem p hpT)).2.2 q hq
      have huw := Real.rpow_le_rpow (abs_nonneg q.1) hUm hbeta
      exact (hBoot q hq).trans (by gcongr))
  have hUa : |uIn| ≤ 1 := hcut.trans hU1
  have hQ := Real.rpow_le_one (abs_nonneg uIn) hUa (div_pos ht.1 (by positivity : (0:ℝ) < n)).le
  have hsmall := HUS |uIn| ⟨abs_nonneg _,hcut.trans hT''⟩
  dsimp only [tau] at hsmall
  rw [hAeq] at hsmall
  have hcoef : 8*G*CS*|uIn|^(2-(c^2+theta)*(c^2+theta+1)) ≤ 1/4 := by linarith only [hsmall]
  have Hconst := HM _ _ hQ hcoef
  have HM' := mul_le_mul_of_nonneg_left Hconst
    (show 0 ≤ eps^2*R*|p.1|^beta by positivity)
  change deltaEnergy D df (uEps eps) p ≤ (M/2)*eps^2*R*|p.1|^beta
  exact hEnergy.trans (by nlinarith only [HM'])

end CriticalCollapse.RrChainB
