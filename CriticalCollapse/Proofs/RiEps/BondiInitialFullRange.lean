module

public import CriticalCollapse.Proofs.RiEps.BondiInitialCubicOnSource

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData GammaCe Ri211 Elem

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): any fixed positive
epsilon ceiling can be enforced through the source cone cutoff.
The literal bound by epsilon₁ is retained. -/
theorem epsilonCap_from_coneCutoff {e : ℝ} (he : 0 < e) :
    ∃ T ∈ Ioc (0:ℝ) (1/2), ∀ uIn ∈ Ico (-T) (0:ℝ),
    ∀ eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)),
      eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)) := by
  have haz := uEps_neg he
  let T := min (1/2:ℝ) (-uEps e)
  have hT : T ∈ Ioc (0:ℝ) (1/2) :=
    ⟨lt_min (by norm_num) (neg_pos.mpr haz),min_le_left _ _⟩
  refine ⟨T,hT,?_⟩
  intro uIn hu eps h
  have hu1 : -1 < uIn := by linarith only [hT.2,hu.1]
  have huE : uEps e ≤ uIn := by
    have hh : T ≤ -uEps e := min_le_right _ _
    linarith only [hh,hu.1]
  have hcap : eps1 uIn ≤ e :=
    le_of_not_gt (fun h' => (not_lt_of_ge huE) ((bn01_between_iff hu.2 hu1 he).2 h').1)
  have heps := h.2.trans_le (min_le_right _ _)
  exact ⟨h.1,lt_min (heps.trans_le hcap) heps⟩

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3, BC3-in): initial-slice
scalar bounds for radial orders zero through three on the full
actual Bondi image on the literal intrinsic epsilon range. The
cone cutoff depends only on n and |Lambda|. -/
theorem rieBC3_initialCubic_fullEpsilonRange {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    ∃ U > 0,
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∃ C > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let chart := Gt36.bondiMap S.radiusEps
      let BE := chart '' D
      let f := fun q => S.phiEps (Function.invFunOn chart D q)
      ∀ v : ℝ, (uIn,v) ∈ D →
        |f (chart (uIn,v))| ≤ C ∧
        |partialV BE f (chart (uIn,v))| ≤ C ∧
        |partialV BE (partialV BE f) (chart (uIn,v))| ≤ C ∧
        |partialV BE (partialV BE (partialV BE f)) (chart (uIn,v))| ≤ C := by
  obtain ⟨U,hU,e,he,H⟩ := rieBC3_initialCubic_onSource hn hL
  obtain ⟨T,hT,HE⟩ := epsilonCap_from_coneCutoff he.1
  refine ⟨min U T,lt_min hU hT.1,?_⟩
  intro uIn hu
  have huU : uIn ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left U T)).trans hu.1,hu.2⟩
  have huT : uIn ∈ Ico (-T) 0 := ⟨(neg_le_neg (min_le_right U T)).trans hu.1,hu.2⟩
  obtain ⟨C,hC,H'⟩ := H uIn huU
  exact ⟨C,hC,fun c hc eps heps => H' c hc eps (HE uIn huT eps heps)⟩

end CriticalCollapse.RiEps
