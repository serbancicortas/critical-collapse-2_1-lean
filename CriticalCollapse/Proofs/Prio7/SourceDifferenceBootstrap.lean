module

public import CriticalCollapse.Proofs.Prio7.SourceFirstDifferenceJets
public import CriticalCollapse.Proofs.Prio7.SourceDifferenceForcing
public import CriticalCollapse.Proofs.Prio7.RadiusCommuted
public import CriticalCollapse.Proofs.NonColl.CornerCollar

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData RiEps Elem GammaCe Ri211 RrChainB

/-- Graph node RR-63-DB (RR-63D-64C1 §§1.2–1.7a).
The complete difference bootstrap on the original closed source domain:
the value and first scalar jets, mixed and outgoing second radius jets,
first log-gamma jet, the signed radius commutation, and improved forcing. -/
theorem rr63Db_sourceContract {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    let theta := eta/(40*(n:ℝ))
    ∃ C > 0, ∃ uRR > 0, ∃ epsRR > 0, ∀ c : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let g := fun q => S.OmegaSq q/partialV D S.radius q
      let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
      let f := scalarDifference S.phi S.phiEps eps
      let dr := radiusDifference S.radius S.radiusEps
      let dl := logarithmicGammaDifference g ge eps
      let δ := (1-c^2)*(3+2*c^2)/2
      let aa := relativeGamma g ge
      let bb := relativeRadiusV D S.radius S.radiusEps
      let cc := relativeRadius S.radius S.radiusEps
      let piDiff := radiusDifferenceProduct D S.radius S.radiusEps g ge
      ∀ p ∈ D,
        |f p| ≤ C*eps*S.radius p*|p.1|^(δ-2*theta) ∧
        |partialU D f p| ≤ C*eps*|p.1|^(δ-4*theta) ∧
        |partialV D f p| ≤ C*eps*(|p.1|^(c^2+1)*|p.2|^(-c^2)*|p.1/p.2|^theta+
          |p.1|^(δ-4*theta)) ∧
        |partialU D (partialV D dr) p| ≤ C*eps*theta⁻¹*S.radius p*|p.1/p.2|^(c^2+theta) ∧
        |partialV D (partialV D dr) p| ≤ C*eps*theta⁻¹*S.radius p*|p.1/p.2|^(c^2+1+theta) ∧
        |partialV D dl p| ≤ C*eps/|p.2| ∧
        (partialU D (partialV D (partialV D dr)) p-
          (L/2)*g p*S.radius p*(1+aa p)*(1+cc p)*partialV D (partialV D dr) p =
          (L/2)*(partialV D (fun q => S.OmegaSq q*S.radius q) p*piDiff p+
            S.OmegaSq p*S.radius p*((1+bb p)*(1+cc p)*partialV D aa p-
              (1+aa p)*(1+cc p)*bb p*partialV D (partialV D S.radius) p/partialV D S.radius p+
              (1+aa p)*(1+bb p)*partialV D cc p))) ∧
        |scalarDifferenceForcing D S.radius S.radiusEps S.phi eps p| ≤
          C*eps*theta⁻¹*(S.radius p)^2*(|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta)) := by
  intro theta
  have hden : 0 < 40*(n:ℝ) := by positivity
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 hden,div_le_div_of_nonneg_right heta.2 hden.le⟩
  obtain ⟨A,hA,UA,hUA,eA,heA,HA⟩ := rr63Db_sourceDifferenceValue hn hL ht
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rr63Db_sourceFirstDifferenceJets hn hL ht
  obtain ⟨RC,hRC,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Db_sourceMixedFromCBounds hn hL RC theta hRC.le ht
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rr63Db_sourceOutgoingRadiusJets hn hL ht
  obtain ⟨G,hG,UG,hUG,eG,heG,HG⟩ := rr63Db_sourceLogJet hn hL ht
  obtain ⟨B,hB,UB,hUB,eB,heB,HB⟩ := rr63Db_sourceDifferenceForcing hn hL ht
  obtain ⟨_,_,_,_,UP,hUP,_,eP,heP,_,_,HP⟩ := rr63Dc2_sourceOutgoingPotential hn hL ht
  obtain ⟨UJ,hUJ,_,HJ⟩ := rr63Dc2J_fullAdmissibleRange hn hL
  let U := min UA (min UF (min UC (min UM (min UR (min UG (min UB (min UP (min UJ 1))))))))
  let e := min eA (min eF (min eC (min eM (min eR (min eG (min eB eP))))))
  let C := A+F+M+R+G+B
  have hCp : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hCp,U,lt_min hUA (lt_min hUF (lt_min hUC (lt_min hUM
    (lt_min hUR (lt_min hUG (lt_min hUB (lt_min hUP (lt_min hUJ one_pos)))))))),
    e,lt_min heA (lt_min heF (lt_min heC (lt_min heM (lt_min heR (lt_min heG (lt_min heB heP)))))),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D g ge f dr dl δ aa bb cc piDiff p hp
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) (0:ℝ) :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo (0:ℝ) (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have cutU0 : U ≤ UA := min_le_left _ _
  have cutU1 : U ≤ UF := (min_le_right _ _).trans (min_le_left _ _)
  have cutU2 : U ≤ UC := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have cutU3 : U ≤ UM := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have cutU4 : U ≤ UR := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have cutU5 : U ≤ UG := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have cutU6 : U ≤ UB := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have cutU7 : U ≤ UP := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
  have cutU8 : U ≤ UJ := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))))
  have cutU9 : U ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))))
  have cute0 : e ≤ eA := min_le_left _ _
  have cute1 : e ≤ eF := (min_le_right _ _).trans (min_le_left _ _)
  have cute2 : e ≤ eC := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have cute3 : e ≤ eM := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have cute4 : e ≤ eR := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have cute5 : e ≤ eG := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have cute6 : e ≤ eB := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have cute7 : e ≤ eP := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  obtain ⟨hsub,hcl,hGeom⟩ := HP c hc uIn (liftU cutU7) eps (liftE cute7) S hdomB hdomE hdB hdE
  have hs := Model2.isDoubleNullSolution_mono S.solution hsub S.solutionEps.2.1
  have hdB' : HasCenterData D (phiCenterLog c) S.OmegaSq S.radius S.phi := by
    exact NonColl.nonCollapsingData_centerRestrict S.solution hdB hsub S.solutionEps.2.1
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have hvneg := (hGeom p hp).1
  have hr0 := (hdB.1 _ (hsub hp)).1
  have he0 := he.1.le
  have ht0 := inv_nonneg.mpr ht.1.le
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hθ : theta ≤ (1-c^2)/20 := by
    have heq : 1/(40*(n:ℝ)) = (1-c^2)/20 := by rw [hc]; field_simp; ring
    exact ht.2.trans_eq heq
  have hexp : 0 ≤ 2-c^2*(c^2+1)-4*theta := by
    nlinarith only [hc1,hθ,sq_nonneg (1-c^2)]
  have hCrows := HC c hc uIn (liftU cutU2) eps (liftE cute2) S hdomB hdomE hdB hdE
  have hmix := HM c uIn eps hc (liftU cutU3) (liftE cute3) S hdomB hdomE hdB hdE (by
    intro q hq
    obtain ⟨_,hl,hv,_,hr⟩ := hCrows q hq
    have hqR : q ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hq
    have hq1 : |q.1| ≤ 1 := by
      rw [abs_of_neg (hqR.2.1.trans_lt (uEps_neg he.1))]
      linarith only [hqR.1,hu.1,cutU9]
    refine ⟨hl.trans ?_,hv,hr⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.rpow_le_one (abs_nonneg _) hq1 hexp) (mul_nonneg hRC.le he0)) p hp
  have hfirst :
      |partialU D f p| ≤ F*eps*|p.1|^(δ-4*theta) ∧
      |partialV D f p| ≤ F*eps*(|p.1|^(c^2+1)*|p.2|^(-c^2)*|p.1/p.2|^theta+
        |p.1|^(δ-4*theta)) := by
    rcases eq_or_lt_of_le hpR.2.2.1 with heq | hlt
    · have h := HJ e c uIn eps hc (liftU cutU8) he S.OmegaSq S.radius S.phi
        S.OmegaEpsSq S.radiusEps S.phiEps (hdomB ▸ S.solution) (hdomB ▸ hdB)
        (hdomE ▸ S.solutionEps) (hdomE ▸ hdE)
      have hzero := (h.2 p.1 ⟨hpR.1,hpR.2.1⟩).2.2.2.2.2.2.2.2
      have hp' : p = (p.1,p.1) := Prod.ext rfl heq.symm
      have hDreg : D = regionIEps uIn (uEps eps) c L eps := hdomE
      have hUp : partialU D f p = 0 := by
        rw [hp',hDreg]
        simpa only [Function.iterate_zero,Function.iterate_one,Function.id_def] using
          hzero 1 0 (by norm_num)
      have hVp : partialV D f p = 0 := by
        rw [hp',hDreg]
        simpa only [Function.iterate_zero,Function.iterate_one,Function.id_def] using
          hzero 0 1 (by norm_num)
      rw [hUp,hVp,abs_zero]
      exact ⟨by positivity,by positivity⟩
    · exact HF c hc uIn (liftU cutU1) eps (liftE cute1) S hdomB hdomE hdB hdE p hp hlt
  have hA' : A ≤ C := by dsimp [C]; linarith only [hF,hM,hR,hG,hB]
  have hF' : F ≤ C := by dsimp [C]; linarith only [hA,hM,hR,hG,hB]
  have hM' : M ≤ C := by dsimp [C]; linarith only [hA,hF,hR,hG,hB]
  have hR' : R ≤ C := by dsimp [C]; linarith only [hA,hF,hM,hG,hB]
  have hG' : G ≤ C := by dsimp [C]; linarith only [hA,hF,hM,hR,hB]
  have hB' : B ≤ C := by dsimp [C]; linarith only [hA,hF,hM,hR,hG]
  have hlo : 0 < partialV D S.radius p := by
    rw [Model2.partialV_subset hsub hs.2.1 hp
      (S.solution.2.2.2.1.differentiableOn (by norm_num) p (hsub hp))]
    rw [hdomB]
    apply lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    exact rr63B_backgroundOutgoingLower
      (div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)) hL.le
      (hdomB ▸ S.solution) (hdomB ▸ hdB) _ (hdomB ▸ hsub hp)
  have hhi : 0 < partialV D S.radiusEps p :=
    (by norm_num : (0:ℝ) < 1/4).trans_le (hGeom p hp).2.2.2.2.1.1
  refine ⟨(HA c hc uIn (liftU cutU0) eps (liftE cute0) S hdomB hdomE hdB hdE p hp).trans ?_,
    hfirst.1.trans ?_,hfirst.2.trans ?_,hmix.trans ?_,
    (HR c hc uIn (liftU cutU4) eps (liftE cute4) S hdomB hdomE hdB hdE p hp).1.trans ?_,
    (HG c hc uIn (liftU cutU5) eps (liftE cute5) S hdomB hdomE hdB hdE p hp).trans ?_,
    rr63Db_radiusCommutedIdentity hs S.solutionEps hdB' hdE hp (hcl hp) hlo.ne' hhi.ne',
    (HB c hc uIn (liftU cutU6) eps (liftE cute6) S hdomB hdomE hdB hdE p hp).trans ?_⟩
  all_goals gcongr

end CriticalCollapse.Prio7
