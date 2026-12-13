module

public import CriticalCollapse.Proofs.Prio7.OutgoingPaperChart
public import CriticalCollapse.Proofs.RrChainB.CBootstrapSource

@[expose] public section
namespace CriticalCollapse.Prio7
open Set B0 NCData Elem Ri211 GammaCe DoubleNull RiEps

/-- Graph node RR-63-B(b),(iv) (P63-65-RERUNS section 3.2):
the actual prescribed Region I solution has the outgoing radius range and
the positive derivative in either paper chart. Apply the complete RR-63-C
source estimate and the mixed-radius equation to the same supplied fields.
The cone and epsilon cutoffs precede the source fields. -/
theorem rr63B_sourceOutgoingChart {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ U > 0, ∃ epsRR > 0, epsRR ≤ 1/(200*(n : ℝ)^2) ∧
      ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn ∈ Ico (-U) (0 : ℝ),
      ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let r := S.radiusEps
      ∀ p ∈ D,
        partialV D r p ∈ Icc (1/4) (3/4) ∧
        -partialU D r p ∈ Icc (1/4) (3/4) ∧
        S.radius p/3 ≤ r p ∧
        HasDerivWithinAt (fun t => r (p.1,t)) (partialV D r p)
          {t | (p.1,t) ∈ D} p.2 ∧
        let w := b0Vchart n p.2
        let J := 2*(n : ℝ)*|w|^(2*(n : ℝ)-1)
        0 < partialV D r p*J ∧
          HasDerivWithinAt (fun t => r (p.1,b0vOfV n t))
            (partialV D r p*J) {t | (p.1,b0vOfV n t) ∈ D} w := by
  let theta := 1/(40*(n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : theta ∈ Ioc (0 : ℝ) (1/(40*(n : ℝ))) := ⟨by dsimp [theta]; positivity,le_rfl⟩
  let d := (2*(n : ℝ)-1)/(2*(n : ℝ))
  have hdn : d*(2*(n : ℝ)) = 2*(n : ℝ)-1 := by dsimp [d]; field_simp
  have htn : theta*(2*(n : ℝ)) = 1/20 := by dsimp [theta]; field_simp <;> ring
  have htop : d+theta < 1 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 2*(n : ℝ) by positivity)).mp
    nlinarith only [hdn,htn]
  obtain ⟨C,hC,UC,hUC,eC,heC,HC⟩ := RrChainB.rr63C_sourceContract hn hL ht
  obtain ⟨K,hK,UM,hUM,eM,heM,HM⟩ := RrChainB.rr63Db_sourceMixedFromCBounds hn hL C theta hC.le ht
  obtain ⟨_,_,UR,hUR,eR,heR,HR⟩ :=
    RrChainB.rr63Dc2I2_sourceRadiusFromMixed hn hL (K*theta⁻¹) theta
      (by positivity) ht.1 htop
  let U := min UC (min UM (min UR 1))
  let e := min eC (min eM (min eR (min (1/16) (1/(200*(n : ℝ)^2)))))
  have hecap : e ≤ 1/(200*(n : ℝ)^2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨U,lt_min hUC (lt_min hUM (lt_min hUR one_pos)),e,
    lt_min heC (lt_min heM (lt_min heR (lt_min (by norm_num) (by positivity)))),hecap,?_⟩
  intro c hc uIn hu eps he S hdb hde hdB hdE D r p hp
  have liftU {W : ℝ} (hW : U ≤ W) : uIn ∈ Ico (-W) (0 : ℝ) :=
    ⟨(neg_le_neg hW).trans hu.1,hu.2⟩
  have liftE {cut : ℝ} (hcut : e ≤ cut) : eps ∈ Ioo (0 : ℝ) (min cut (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans hcut)) (he.2.trans_le (min_le_right _ _))⟩
  have he16 : eps ≤ 1/16 := (liftE ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))).2.le.trans (min_le_left _ _)
  have HP := HC c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _))
    S hdb hde hdB hdE
  have hpar := Ria279.r63b3srcClipped_epsParameters8 hn hL hc he.1.le he16
  obtain ⟨hce0,_,hcoef⟩ :=
    (Riabc272.riaBc_campaign_compact (by omega : 2 ≤ n) hL).2 hpar
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hce0])
  have hsub := Ria279.r63b3srcClipped_epsRegion8 (uIn := uIn) (Λ := L) hce (uEps_neg he.1)
  have hpG : p ∈ regionIEps uIn (uEps eps) c L eps := hde ▸ hp
  have hp0 := Rij276.regionK_subset_D0 hcoef (hsub hpG)
  have hm := HM c uIn eps hc (liftU ((min_le_right _ _).trans (min_le_left _ _)))
    (liftE ((min_le_right _ _).trans (min_le_left _ _))) S hdb hde hdB hdE (by
      intro q hq
      have H := HP q hq
      have hqG : q ∈ regionIEps uIn (uEps eps) c L eps := hde ▸ hq
      have hq0 := Rij276.regionK_subset_D0 hcoef (hsub hqG)
      have hq1 : |q.1| ≤ 1 := by
        rw [abs_of_neg (hq0.1.trans_lt hq0.2)]
        linarith only [hqG.1,hu.1,(min_le_right UC _).trans ((min_le_right UM _).trans (min_le_right UR 1))]
      have hpow : 0 ≤ 2-c^2*(c^2+1)-4*theta := by
        have hsq := RrChainA.rrP_sourceParameterBounds hn hc
        have ha : c^2+theta < 1 := by simpa only [hc] using htop
        have hprod := mul_nonneg (sub_nonneg.mpr hsq.2.le) (show 0 ≤ c^2 by positivity)
        have htheta : 20*theta = 1-c^2 := by
          rw [hc]
          dsimp [theta]
          field_simp
          <;> ring
        nlinarith only [hprod,htheta,hsq.2]
      have hweight := Real.rpow_le_one (abs_nonneg _) hq1 hpow
      refine ⟨H.2.1.trans ?_,H.2.2.1,H.2.2.2.2⟩
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hweight (mul_nonneg hC.le he.1.le))
  have H := HR c uIn eps hc
    (liftU ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    (liftE ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    S hdb hde hdB hdE (by
      intro q hq
      simpa only [mul_comm,mul_left_comm,mul_assoc] using hm q hq) p hp
  obtain ⟨_,hcomp,_,hvLo,hvHi,huLo,huHi,_⟩ := H
  have hpos : 0 < partialV D r p := lt_of_lt_of_le (by norm_num) hvLo
  exact ⟨⟨hvLo,hvHi⟩,⟨huLo,huHi⟩,hcomp,rr63B_outgoingPaperChart hn hp0.2
    (S.solutionEps.2.2.2.1.differentiableOn (by norm_num) p hp) hpos⟩

end CriticalCollapse.Prio7
