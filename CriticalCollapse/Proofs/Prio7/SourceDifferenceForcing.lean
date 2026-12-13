module

public import CriticalCollapse.Proofs.RrChainB.FromFullC
public import CriticalCollapse.Proofs.RrChainB.CBootstrapSource

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData Ri211 RiEps Elem GammaCe RrChainB

/-- Graph node RR-63-DB, I1 (RR-63D-64C1 §1.7a).
The improved forcing bound follows on the whole source domain from
the complete RR-63-C bootstrap and the mixed radius equation. -/
theorem rr63Db_sourceDifferenceForcing {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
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
      ∀ p ∈ D,
        |scalarDifferenceForcing D S.radius S.radiusEps S.phi eps p| ≤
          C*eps*theta⁻¹*(S.radius p)^2*
            (|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta)) := by
  obtain ⟨C,hC,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨K,hK,UM,hUM,eM,heM,HM⟩ := rr63Db_sourceMixedFromCBounds hn hL C theta hC.le ht
  have htop : (2*(n:ℝ)-1)/(2*(n:ℝ))+theta < 1 := by
    have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hn' : 0 < 2*(n:ℝ) := by positivity
    have hθ : theta*(40*(n:ℝ)) ≤ 1 := (le_div_iff₀ (by positivity)).mp ht.2
    apply (mul_lt_mul_iff_right₀ hn').mp
    have hd : ((2*(n:ℝ)-1)/(2*(n:ℝ)))*(2*(n:ℝ)) = 2*(n:ℝ)-1 := by field_simp
    nlinarith only [hd,hθ]
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rr63Db_sourceForcingFromMixed hn hL K theta hK.le ht.1 htop
  let U := min UC (min UM (min UF 1))
  let e := min eC (min eM eF)
  refine ⟨F,hF,U,lt_min hUC (lt_min hUM (lt_min hUF one_pos)),e,lt_min heC (lt_min heM heF),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) (0:ℝ) :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo (0:ℝ) (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hu1 : U ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hRows := HC c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _))
    S hdomB hdomE hdB hdE
  have hMixed := HM c uIn eps hc
    (liftU ((min_le_right _ _).trans (min_le_left _ _)))
    (liftE ((min_le_right _ _).trans (min_le_left _ _))) S hdomB hdomE hdB hdE (by
      intro q hq
      obtain ⟨_,hl,hv,_,hr⟩ := hRows q hq
      have hqE : q ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hq
      have hu0 : q.1 < 0 := hqE.2.1.trans_lt (uEps_neg he.1)
      have hq1 : |q.1| ≤ 1 := by rw [abs_of_neg hu0]; linarith only [hqE.1,hu.1,hu1]
      obtain ⟨_,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
      have htheta : theta ≤ (1-c^2)/20 := by
        have heq : 1/(40*(n:ℝ)) = (1-c^2)/20 := by rw [hc]; field_simp; ring
        exact ht.2.trans_eq heq
      have hpow : 0 ≤ 2-c^2*(c^2+1)-4*theta := by
        nlinarith only [htheta,hc1,sq_nonneg (1-c^2)]
      refine ⟨hl.trans ?_,hv,hr⟩
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one (abs_nonneg _) hq1 hpow) (mul_nonneg hC.le he.1.le))
  exact HF c uIn eps hc
    (liftU ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    (liftE ((min_le_right _ _).trans (min_le_right _ _))) S hdomB hdomE hdB hdE hMixed

end CriticalCollapse.Prio7
