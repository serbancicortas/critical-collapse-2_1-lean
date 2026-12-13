module

public import CriticalCollapse.Proofs.Prio7.SourceOutgoingPotential
public import CriticalCollapse.Proofs.Prio7.SourceDifferenceForcing
public import CriticalCollapse.Proofs.Prio7.SourceForcingWiring
public import CriticalCollapse.Proofs.Prio7.SecondJet

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData Ri211 RiEps Elem GammaCe RrChainB

/-- RR-63-DC2 (RR-63D-C2 §3.6). Differentiate the zero outgoing scalar trace within the closed cone interval. -/
private theorem sourceScalarConeSecondZero {a b eps L : ℝ}
    (S : NonCollapsingSolutionData a b eps L) (hsub : S.domainEps ⊆ S.domain)
    {v : ℝ} (hv : v ∈ Icc a b) :
    partialV S.domainEps (partialV S.domainEps (scalarDifference S.phi S.phiEps eps)) (a,v) = 0 := by
  have hf : ContDiffOn ℝ 2 (scalarDifference S.phi S.phiEps eps) S.domainEps :=
    (S.solutionEps.2.2.2.2.1.of_le (by norm_num)).sub
      (contDiffOn_const.mul ((S.solution.2.2.2.2.1.of_le (by norm_num)).mono hsub))
  have hz := rr63C_zeroCone S hsub
  have hp := S.coneEps v hv
  have h := trace_hasDerivWithinAt S.coneEps (differentiableWithinAt_partialV hf S.solutionEps.2.1 hp)
  exact (uniqueDiffOn_Icc S.hab v hv).eq_deriv _ h
    ((hasDerivWithinAt_const v (Icc a b) (0:ℝ)).congr (fun t ht => (hz t ht).2) (hz v hv).2)

/-- Graph node RR-63-DC2, D2v (RR-63D-C2 §§3.4–3.6).
The commuted scalar equation is integrated on the actual clipped
outgoing-jet segment, with its centre or prescribed-cone endpoint.
Both I2 and the first-radius forcing are supplied on the same fields. -/
theorem rr63Dc2_sourceSecondScalar {n : ℕ} {L eta : ℝ}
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
      ∀ p ∈ D, |partialV D (partialV D f) p| ≤
        C*eps*theta⁻¹^2*S.radius p*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) := by
  intro theta
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < 40*(n:ℝ) := by positivity
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 hden,div_le_div_of_nonneg_right heta.2 hden.le⟩
  have htHalf : theta ≤ 1/2 := ht.2.trans ((div_le_iff₀ hden).2 (by linarith only [hnR]))
  have hInv : 1 ≤ theta⁻¹ := (one_le_inv₀ ht.1).mpr (htHalf.trans (by norm_num))
  obtain ⟨B,hB,R,hR,UM,hUM,hUM1,eM,heM,heM16,_,HM⟩ :=
    rr63Dc2_sourceOutgoingPotential hn hL ht
  obtain ⟨CF,hCF,UF,hUF,eF,heF,HF⟩ := rr63Db_sourceDifferenceForcing hn hL ht
  obtain ⟨CG,hCG,TG,hTG,UG,hUG,eG,heG,HG⟩ := rr63Dc2_sourceForcingMixedAndRadius hn hL heta
  obtain ⟨UI,hUI,eI,heI,CI,hCI,TI,hTI,HI⟩ := rr63Dc2I2_uniformSourceContract hn hL ht
  obtain ⟨UJ,hUJ,_,HJ⟩ := rr63Dc2J_fullAdmissibleRange hn hL
  let U := min UM (min UF (min UG (min UI UJ)))
  let e := min eM (min eF (min eG eI))
  let T := max TG TI
  let K := CF+CG+CI
  let C := (8*((3+7*B)*K)+6*K+2*K*R)
  have hK : 0 < K := by dsimp [K]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hTG' : TG ≤ T := le_max_left _ _
  have hTI' : TI ≤ T := le_max_right _ _
  refine ⟨C,hC,T,hTG.trans_le hTG',U,lt_min hUM (lt_min hUF (lt_min hUG (lt_min hUI hUJ))),
    e,lt_min heM (lt_min heF (lt_min heG heI)),?_⟩
  intro c hc uIn hu hsmall eps he S hdomB hdomE hdB hdE D f p hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) (0:ℝ) :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo (0:ℝ) (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have reduceT {t : ℝ} (htp : 0 < t) (htT : t ≤ T) : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*t) :=
    hsmall.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have huF : U ≤ UF := (min_le_right _ _).trans (min_le_left _ _)
  have huG : U ≤ UG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have huI : U ≤ UI := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have huJ : U ≤ UJ := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have heF' : e ≤ eF := (min_le_right _ _).trans (min_le_left _ _)
  have heG' : e ≤ eG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heI' : e ≤ eI := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hsub,hcl,hM⟩ := HM c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _))
    S hdomB hdomE hdB hdE
  have hF := HF c hc uIn (liftU huF) eps (liftE heF') S hdomB hdomE hdB hdE
  have hG := HG c hc uIn (liftU huG) (reduceT hTG hTG') eps (liftE heG')
    S hdomB hdomE hdB hdE
  have hI := HI c hc uIn (liftU huI) (reduceT hTI hTI') eps (liftE heI')
    S hdomB hdomE hdB hdE
  have hs0 := LocRi191.gtContU_solution_two (hdomB ▸ S.solution)
  have hs := Model2.isDoubleNullSolution_mono S.solution hsub S.solutionEps.2.1
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have he16 := (liftE (min_le_left _ _)).2.le.trans ((min_le_left _ _).trans heM16)
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp
    (by linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have hDreg : D = regionIEps uIn (uEps eps) c L eps := hdomE
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hDreg ▸ hp
  have hDen (q : ℝ × ℝ) (hq : q ∈ D) : 0 ≤ S.radius q := (hdB.1 q (hsub hq)).1
  rcases eq_or_lt_of_le hpR.2.2.1 with heq | hlt
  · have H := HJ e c uIn eps hc (liftU huJ) he S.OmegaSq S.radius S.phi
      S.OmegaEpsSq S.radiusEps S.phiEps (hdomB ▸ S.solution) (hdomB ▸ hdB)
      (hdomE ▸ S.solutionEps) (hdomE ▸ hdE)
    have hz := (H.2 p.1 ⟨hpR.1,hpR.2.1⟩).2.2.2.2.2.2.2.2 0 2 (by norm_num)
    have hp' : p = (p.1,p.1) := Prod.ext rfl heq.symm
    have hzero : partialV D (partialV D f) p = 0 := by
      rw [hp',hDreg]
      simpa only [Function.iterate_zero,Function.iterate_succ_apply',Function.iterate_one,
        Function.id_def] using hz
    rw [hzero,abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le he.1.le) (sq_nonneg _)) (hDen _ hp))
      (by positivity) |> fun h => mul_nonneg h (by positivity)
  · let a := uEps eps
    let b := min p.2 a
    let v := p.2
    let E := eps*theta⁻¹
    let Z := fun t : ℝ => |v|⁻¹ *|t/v|^(c^2-1/2+theta)
    let Y := fun t : ℝ => |v|⁻¹ *|t/v|^(c^2+theta)
    have hb : p.1 ≤ b := le_min hlt.le hpR.2.1
    have hbv : b ≤ v := min_le_left _ _
    have htri := rr63Dc2I2_triangleInRegion hce (uEps_neg he.1) hpR
    have htri' (t : ℝ) (ht' : t ∈ Icc p.1 b) : (t,v) ∈ deltaTriangle a p :=
      ⟨ht'.1,ht'.2.trans (min_le_right _ _),ht'.2.trans hbv,le_rfl⟩
    have hseg (t : ℝ) (ht' : t ∈ Icc p.1 b) : (t,v) ∈ D := by
      rw [hDreg]
      exact htri (htri' t ht')
    obtain ⟨hv,hgap,_,_,_,_,_,_,_⟩ := hM p hp
    have hρ : 0 < S.radius p := lt_of_lt_of_le (by linarith only [hlt]) hgap
    have hlen : b-p.1 ≤ 4*S.radius p := by linarith only [hgap,hbv,hρ]
    have hBG := rr63Dc2I2_backgroundRadiusGeometry (uE := a)
      (div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)) hL.le hs0
      (hdomB ▸ hdB) p (hdomB ▸ hsub hp)
    have hE : 0 ≤ E := mul_nonneg he.1.le (inv_nonneg.mpr ht.1.le)
    have hZ (t : ℝ) (ht' : t ∈ Icc p.1 b) :
        |t|^(c^2-1/2+theta)*|v|^(-c^2-1/2-theta) = Z t := by
      have ht0 : t < 0 := ht'.2.trans_lt (hbv.trans_lt hv)
      have hWeight := (rr63Dc2_similarityWeightIdentities
        (s := c^2-1/2+theta) ht0.ne hv.ne).2.2.2
      rw [show -(c^2-1/2+theta)-1 = -c^2-1/2-theta by ring] at hWeight
      exact hWeight
    have hK1 : CF ≤ K := by dsimp [K]; linarith only [hCG,hCI]
    have hK2 : CG ≤ K := by dsimp [K]; linarith only [hCF,hCI]
    have hK3 : CI ≤ K := by dsimp [K]; linarith only [hCF,hCG]
    have hEnd : S.radiusEps (b,v) = 0 ∨
        (f (b,v) = 0 ∧ partialV D f (b,v) = 0 ∧ partialV D (partialV D f) (b,v) = 0) := by
      by_cases hb' : v ≤ a
      · left
        rw [show b = v from min_eq_left hb']
        have hh := hseg b ⟨hb,le_rfl⟩
        rw [show b = v from min_eq_left hb'] at hh
        exact (hdE.1 _ hh).2.mpr rfl
      · right
        have hh := hseg b ⟨hb,le_rfl⟩
        have heq : b = a := min_eq_right (le_of_not_ge hb')
        have hB : (b,v) ∈ regionIEps uIn a c L eps := hDreg ▸ hh
        rw [heq] at hB ⊢
        have hvI : v ∈ Icc a (vCurveEps c L eps a) := ⟨(lt_of_not_ge hb').le,hB.2.2.2⟩
        exact ⟨(rr63C_zeroCone S hsub v hvI).1,(rr63C_zeroCone S hsub v hvI).2,
          sourceScalarConeSecondZero S hsub hvI⟩
    have hPoint := rr63Dc2_secondJetOnSegment (s := c^2) (theta := theta) (eps := eps)
      hs S.solutionEps hb hbv hv ht.1.le htHalf
      (by linarith only [hc0,ht.1]) hE hB.le hK.le hR.le hρ hlen hseg
      (fun t ht' => hcl (hseg t ⟨ht'.1.le,ht'.2.le⟩))
      (by
        intro t ht'
        have hq := hseg t ht'
        obtain ⟨_,_,hl,hh,hvJ,_,_,hv2,_⟩ := hM _ hq
        exact ⟨hDen _ hq,hBG.2.2 _ (htri' t ht'),hl,hh,
          abs_le.mpr (by constructor <;> linarith only [hvJ.1,hvJ.2]),hv2⟩)
      (by
        intro t ht'
        have hg' := (hM _ (hseg t ⟨ht'.1.le,ht'.2.le⟩)).2.1
        have htV := ht'.2.trans_le hbv
        linarith only [htV,hg'])
      (by
        intro t ht'
        have hq := hseg t ht'
        obtain ⟨_,h0,h1,_,_⟩ := hI _ hq
        change |f (t,v)| ≤ CI*eps*theta⁻¹*
          min ((S.radius (t,v))^3*(|t|^(c^2-1/2+theta)*|v|^(-c^2-1/2-theta)))
            ((S.radius (t,v))^2*(|t|^(c^2-1/2+theta)*|v|^(-c^2-1/2-theta))*|v|) at h0
        change |partialV D f (t,v)| ≤ CI*eps*theta⁻¹*(S.radius (t,v))^2*
          (|t|^(c^2-1/2+theta)*|v|^(-c^2-1/2-theta)) at h1
        rw [hZ t ht'] at h0 h1
        have hCt : CI*eps*theta⁻¹ ≤ K*E :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK3 he.1.le)
            (inv_nonneg.mpr ht.1.le)).trans_eq (by dsimp [E]; ring)
        have hKp : 0 ≤ CI*eps*theta⁻¹ :=
          mul_nonneg (mul_nonneg hCI.le he.1.le) (inv_nonneg.mpr ht.1.le)
        have hρ0 := hDen _ hq
        have hZ0 : 0 ≤ Z t := by dsimp [Z]; positivity
        refine ⟨h0.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) hKp).trans ?_),
          h0.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hKp).trans ?_),
          h1.trans ?_⟩
        · calc
            _ ≤ (K*E)*((S.radius (t,v))^3*Z t) := by gcongr
            _ = _ := by ring
        · calc
            _ ≤ (K*E)*((S.radius (t,v))^2*Z t*|v|) := by gcongr
            _ = _ := by ring
        · gcongr)
      (by
        intro t ht'
        have htcc : t ∈ Icc p.1 b := ⟨ht'.1.le,ht'.2.le⟩
        have hq := hseg t htcc
        have hρ0 := hDen _ hq
        have h₁ := hF _ hq
        have h₂ := (hG _ hq).1
        obtain ⟨hP,hPv,_,_⟩ := (hM _ hq).2.2.2.2.2.2.2.2 (ht'.2.trans_le hbv)
        change |scalarDifferenceForcing D S.radius S.radiusEps S.phi eps (t,v)| ≤
          CF*eps*theta⁻¹*(S.radius (t,v))^2*
            (|t|^(c^2-1/2+theta)*|v|^(-c^2-1/2-theta)) at h₁
        rw [hZ t htcc] at h₁
        refine ⟨h₁.trans ?_,h₂.trans ?_,hP,hPv⟩
        · dsimp only [E]
          rw [← mul_assoc K eps theta⁻¹]
          have hε0 : 0 ≤ eps := he.1.le
          gcongr
        · change CG*eps*theta⁻¹*S.radius (t,v)/|v| *|t/v|^(c^2+theta) ≤ K*E*S.radius (t,v)*Y t
          calc
            _ = CG*E*S.radius (t,v)*Y t := by dsimp [E,Y]; ring
            _ ≤ _ := by gcongr) hEnd
    have hYeq : Y p.1 = |p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) := by
      have hWeight := (rr63Dc2_similarityWeightIdentities
        (s := c^2+theta) (hlt.trans hv).ne hv.ne).2.2.2
      rw [show -(c^2+theta)-1 = -c^2-1-theta by ring] at hWeight
      exact hWeight.symm
    have hpEst : |partialV D (partialV D f) p| ≤ C*E*S.radius p*Y p.1 := by
      simpa only [Prod.mk.eta] using hPoint
    refine hpEst.trans ?_
    rw [hYeq]
    calc
      _ = C*eps*theta⁻¹*S.radius p*|p.1|^(c^2+theta)*|p.2|^(-c^2-1-theta) := by dsimp [E]; ring
      _ ≤ _ := by
        have hε0 : 0 ≤ eps := he.1.le
        have hPow : theta⁻¹ ≤ theta⁻¹^2 := by
          simpa only [one_mul,pow_two] using
            mul_le_mul_of_nonneg_right hInv (inv_nonneg.mpr ht.1.le)
        gcongr

end CriticalCollapse.Prio7
