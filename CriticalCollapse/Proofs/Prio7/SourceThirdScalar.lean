module

public import CriticalCollapse.Proofs.Prio7.SourceSecondScalar
public import CriticalCollapse.Proofs.Prio7.SourceDifferenceBootstrap
public import CriticalCollapse.Proofs.Prio7.MixedThird

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData Ri211 RiEps Elem GammaCe RrChainB

/-- Graph node RR-63-DC2, D3uvv (RR-63D-C2 §3.7).
Commute the actual scalar equation and use the sharp radius factors,
the first scalar differences and the recovered second outgoing jet. -/
theorem rr63Dc2_sourceThirdScalar {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ C2 > 0, ∃ uRR > 0, ∃ epsRR > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0:ℝ), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
      ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let f := scalarDifference S.phi S.phiEps eps
      ∀ p ∈ D, |partialU D (partialV D (partialV D f)) p| ≤
        C*eps*theta⁻¹^2*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) := by
  intro theta
  have hden : 0 < 40*(n:ℝ) := by positivity
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 hden,div_le_div_of_nonneg_right heta.2 hden.le⟩
  obtain ⟨_,_,R,hR,UM,hUM,hUM1,eM,heM,heM16,heMP,HM⟩ :=
    rr63Dc2_sourceOutgoingPotential hn hL ht
  obtain ⟨CD,hCD,UD,hUD,eD,heD,HD⟩ := rr63Db_sourceContract hn hL heta
  obtain ⟨CG,hCG,TG,hTG,UG,hUG,eG,heG,HG⟩ := rr63Dc2_sourceForcingMixedAndRadius hn hL heta
  obtain ⟨CV,hCV,TV,hTV,UV,hUV,eV,heV,HV⟩ := rr63Dc2_sourceSecondScalar hn hL heta
  obtain ⟨UI,hUI,eI,heI,CI,hCI,TI,hTI,HI⟩ := rr63Dc2I2_uniformSourceContract hn hL ht
  obtain ⟨UW,hUW,_,HW⟩ := rr63Dc2_sourceIntrinsicWeights hn hL
  obtain ⟨UJ,hUJ,_,HJ⟩ := rr63Dc2J_fullAdmissibleRange hn hL
  let U := min UM (min UD (min UG (min UV (min UI (min UW UJ)))))
  let e := min eM (min eD (min eG (min eV eI)))
  let T := max TG (max TV TI)
  let K := CD+CG+CV+CI
  let C := (3/2)*(5+R*1+R)*K
  have hK : 0 < K := by dsimp [K]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hTG' : TG ≤ T := le_max_left _ _
  have hTV' : TV ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTI' : TI ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hC,T,hTG.trans_le hTG',U,
    lt_min hUM (lt_min hUD (lt_min hUG (lt_min hUV (lt_min hUI (lt_min hUW hUJ))))),
    e,lt_min heM (lt_min heD (lt_min heG (lt_min heV heI))),?_⟩
  intro c hc uIn hu hsmall eps he S hdomB hdomE hdB hdE D f p hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) (0:ℝ) :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo (0:ℝ) (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have reduceT {t : ℝ} (htp : 0 < t) (htT : t ≤ T) : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*t) :=
    hsmall.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have huD : U ≤ UD := (min_le_right _ _).trans (min_le_left _ _)
  have huG : U ≤ UG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have huV : U ≤ UV := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have huI : U ≤ UI := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have huW : U ≤ UW := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have huJ : U ≤ UJ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
  have heD' : e ≤ eD := (min_le_right _ _).trans (min_le_left _ _)
  have heG' : e ≤ eG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heV' : e ≤ eV := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have heI' : e ≤ eI := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hsub,hcl,hM⟩ := HM c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _))
    S hdomB hdomE hdB hdE
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have he0 := he.1.le
  obtain ⟨hv,hgap,hrel,_,hVj,hUj,_,_,hPotential⟩ := hM p hp
  rcases eq_or_lt_of_le hpR.2.2.1 with heq | hlt
  · have h := HJ e c uIn eps hc (liftU huJ) he S.OmegaSq S.radius S.phi
      S.OmegaEpsSq S.radiusEps S.phiEps (hdomB ▸ S.solution) (hdomB ▸ hdB)
      (hdomE ▸ S.solutionEps) (hdomE ▸ hdE)
    have hz := (h.2 p.1 ⟨hpR.1,hpR.2.1⟩).2.2.2.2.2.2.2.2 1 2 (by norm_num)
    have hp' : p = (p.1,p.1) := Prod.ext rfl heq.symm
    have hDreg : D = regionIEps uIn (uEps eps) c L eps := hdomE
    have hzero : partialU D (partialV D (partialV D f)) p = 0 := by
      rw [hp',hDreg]
      simpa only [Function.iterate_succ_apply',Function.iterate_one,Function.iterate_zero,Function.id_def] using hz
    rw [hzero,abs_zero]
    positivity
  · let X := |p.1/p.2|
    let V := |p.2|
    let s := c^2
    let H := |p.1|^((1-c^2)*(3+2*c^2)/2-4*theta)
    let Z := V⁻¹*X^(s-1/2+theta)
    let Y := V⁻¹*X^(s+theta)
    let E := eps*theta⁻¹^2
    have hV0 : 0 < V := abs_pos.mpr hv.ne
    have hu0 := hlt.trans hv
    have hρ : 0 < S.radius p := lt_of_lt_of_le (by linarith only [hlt]) hgap
    have hU1 : |p.1| ≤ 1 := by
      rw [abs_of_neg hu0]
      have hh := (min_le_left UM (min UD (min UG (min UV (min UI (min UW UJ)))))).trans hUM1
      linarith only [hpR.1,hu.1,hh]
    have hX : 1 ≤ X := by
      have hV0' : 0 < |p.2| := hV0
      dsimp [X]
      rw [abs_div,le_div_iff₀ hV0',one_mul,abs_of_neg hu0,abs_of_neg hv]
      exact neg_le_neg hpR.2.2.1
    have hs := Model2.isDoubleNullSolution_mono S.solution hsub S.solutionEps.2.1
    have ⟨ht0,ht1,hδ,_,_⟩ := rr63Dc2_incomingSourceExponents hn hc heta
    have hδ' : 0 ≤ (1-c^2)*(3+2*c^2)/2-4*theta := hδ
    have hH : 0 ≤ H := Real.rpow_nonneg (abs_nonneg _) _
    have hMax : |p.1| *H ≤ 1 := by
      simpa only [one_mul] using
        mul_le_mul hU1 (Real.rpow_le_one (abs_nonneg _) hU1 hδ') hH zero_le_one
    have hZY : Z ≤ Y :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith only)) (by positivity)
    have hWO := (HW U e (huW) ((min_le_left _ _).trans heM16) ((min_le_left _ _).trans heMP)
      c hc uIn hu eps he S hdomB hdomE hdB p hp).1
    have hZeq : |p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta) = Z := by
      have h := (rr63Dc2_similarityWeightIdentities (s := s-1/2+theta) hu0.ne hv.ne).2.2.2
      rw [show -(s-1/2+theta)-1 = -c^2-1/2-theta by dsimp [s]; ring] at h
      exact h
    have hYeq : |p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) = Y := by
      have h := (rr63Dc2_similarityWeightIdentities (s := c^2+theta) hu0.ne hv.ne).2.2.2
      rw [show -(c^2+theta)-1 = -c^2-1-theta by ring] at h
      exact h
    obtain ⟨_,_,hruv,hrvv⟩ := hPotential hlt
    have hrEq : |p.1| *Y = X^(s+1+theta) := by
      have hX0 : 0 < X := zero_lt_one.trans_le hX
      rw [show s+1+theta = (s+theta)+1 by ring,Real.rpow_add hX0,Real.rpow_one]
      dsimp [Y,V,X]
      rw [abs_div]
      ring
    have hRvv : |partialV D (partialV D S.radiusEps) p| ≤ R*S.radius p*|p.1| *Y :=
      hrvv.trans_eq (by
        change R*S.radius p*X^(s+1+theta) = R*S.radius p*|p.1| *Y
        rw [← hrEq]
        ring)
    obtain ⟨_,_,hfv,_,hfuv⟩ := HI c hc uIn (liftU huI) (reduceT hTI hTI') eps (liftE heI')
      S hdomB hdomE hdB hdE p hp
    have hfU := (HD c hc uIn (liftU huD) eps (liftE heD') S hdomB hdomE hdB hdE p hp).2.1
    have hfVv := HV c hc uIn (liftU huV) (reduceT hTV hTV') eps (liftE heV')
      S hdomB hdomE hdB hdE p hp
    have hFv := (HG c hc uIn (liftU huG) (reduceT hTG hTG') eps (liftE heG')
      S hdomB hdomE hdB hdE p hp).1
    have hInv : 1 ≤ theta⁻¹ := (one_le_inv₀ ht.1).mpr ht1
    have hi := inv_nonneg.mpr ht.1.le
    have hInv2 : theta⁻¹ ≤ theta⁻¹^2 := by
      simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hInv hi
    have hInv1 : 1 ≤ theta⁻¹^2 := hInv.trans hInv2
    have hK1 : CD ≤ K := by dsimp [K]; linarith only [hCG,hCV,hCI]
    have hK2 : CG ≤ K := by dsimp [K]; linarith only [hCD,hCV,hCI]
    have hK3 : CV ≤ K := by dsimp [K]; linarith only [hCD,hCG,hCI]
    have hK4 : CI ≤ K := by dsimp [K]; linarith only [hCD,hCG,hCV]
    change |partialV D f p| ≤ _ at hfv
    change |partialU D (partialV D f) p| ≤ _ at hfuv
    simp only at hfv hfuv
    rw [hZeq] at hfv hfuv
    change |partialV D (partialV D f) p| ≤ CV*eps*theta⁻¹^2*S.radius p*
      |p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) at hfVv
    rw [mul_assoc (CV*eps*theta⁻¹^2*S.radius p),hYeq] at hfVv
    rw [mul_assoc (C*eps*theta⁻¹^2),hYeq]
    have hE : 0 ≤ E := mul_nonneg he0 (sq_nonneg _)
    have hVj' : |partialV D S.radiusEps p| ≤ 1 := abs_le.mpr
      (by constructor <;> linarith only [hVj.1,hVj.2])
    have hUj' : |partialU D S.radiusEps p| ≤ 1 := abs_le.mpr
      (by constructor <;> linarith only [hUj.1,hUj.2])
    have h := rr63Dc2_scalarThirdBound hs S.solutionEps (eps := eps) hp (hcl hp) hρ hrel
      (abs_nonneg _) hH (Real.rpow_nonneg (abs_nonneg _) s)
      hE (by dsimp [Z,V,X]; positivity) (by dsimp [Y,V,X]; positivity)
      hK.le hR.le zero_le_one hZY hWO hMax hVj' hUj' hruv hRvv
      (hfv.trans (by dsimp only [E]; rw [← mul_assoc K eps]; gcongr))
      (hfU.trans (by
        change CD*eps*H ≤ _
        dsimp only [E]
        rw [← mul_assoc K eps]
        have hh : CD*eps ≤ K*eps*theta⁻¹^2 :=
          (mul_le_mul_of_nonneg_right hK1 he0).trans (le_mul_of_one_le_right (by positivity) hInv1)
        gcongr))
      (hFv.trans (by
        change CG*eps*theta⁻¹*S.radius p/V*X^(s+theta) ≤ K*E*S.radius p*Y
        calc
          _ = CG*eps*theta⁻¹*S.radius p*Y := by dsimp [Y]; ring
          _ ≤ _ := by dsimp only [E]; rw [← mul_assoc K eps]; gcongr))
      (hfuv.trans (by dsimp only [E]; rw [← mul_assoc K eps]; gcongr))
      (hfVv.trans (by dsimp only [E]; rw [← mul_assoc K eps]; gcongr))
    exact h.trans_eq (by dsimp [E]; ring)

end CriticalCollapse.Prio7
