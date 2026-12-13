module

public import CriticalCollapse.Proofs.RiEps.BondiScalarNormalizedOnSource
public import CriticalCollapse.Proofs.RiEps.BondiScalarSharpOnSource
public import CriticalCollapse.Proofs.RiEps.BondiMetricNormalizedFromRows
public import CriticalCollapse.Proofs.RiEps.BondiMetricRadialPullback
public import CriticalCollapse.Proofs.RiEps.BondiGammaMixedPullback
public import CriticalCollapse.Proofs.RiEps.EpsilonBondiFullCompletion
public import CriticalCollapse.Proofs.RiEps.BondiFullFromSourceRows
public import CriticalCollapse.Proofs.RiEps.HigherSourceClosed
public import CriticalCollapse.Proofs.RiEps.BondiRestrictedClosed
public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import CriticalCollapse.Proofs.Defs170.BondiCoordinates

@[expose] public section

namespace CriticalCollapse.FrontierSeam
open Set DoubleNull NCData GammaCe Ri211 Elem Rrx294 RrChainA RrChainB RiEps

/-- Graph node RIE-BCU ( §4): the three fields on the
Region I Bondi image are classically C³, with the full frame and coordinate
bounds and the two sharp metric derivatives of order three with one null
derivative. The loss parameter is fixed before the initial cone. -/
theorem rieBCU {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    ∃ C > 0, ∃ uA > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uA) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let chart := Defs170.bondiCoordinates S.radiusEps
      let BE := chart '' D
      let inv := Function.invFunOn chart D
      let phiB := fun q => S.phiEps (inv q)
      let gammaB := fun q => S.OmegaEpsSq (inv q)/partialV D S.radiusEps (inv q)
      let barB := fun q => -2*partialU D S.radiusEps (inv q)
      let N := fun f q => BondiConv2.bondiN BE (barB q) f q
      (∀ f ∈ ({phiB,gammaB,barB} : Set (ℝ × ℝ → ℝ)), ContDiffOn ℝ 3 f BE) ∧
      (∀ p ∈ D,
        |partialV BE (partialV BE (N gammaB)) (chart p)| ≤
          C*|p.1/p.2|^(c^2)/(|p.1| * |p.2|^2) ∧
        |partialV BE (partialV BE (N barB)) (chart p)| ≤ C*|p.1/p.2|^(c^2)/|p.2| ∧
        ∀ f ∈ ({phiB,gammaB,barB} : Set (ℝ × ℝ → ℝ)),
        ∀ a j : ℕ, a+j ≤ 3 →
          |((partialV BE)^[a] (N^[j] f)) (chart p)| ≤
            C*|p.1|^(-9:ℝ)*|p.1/p.2|^(3*c^2+9) ∧
          |((partialV BE)^[a] ((partialU BE)^[j] f)) (chart p)| ≤
            C*|p.1|^(-9:ℝ)*|p.1/p.2|^(3*c^2+9)) := by
  let eta : ℝ := 1/2
  have heta : eta ∈ Ioc 0 1 := ⟨by norm_num [eta], by norm_num [eta]⟩
  let theta := eta/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  obtain ⟨T,hT,HT⟩ := epsilonRegion_uniform_productScales hn hL
  obtain ⟨A,hA,UA,hUA,eA,heA,HA⟩ := pureVLogLapse_onSource hn hL
  obtain ⟨UF,hUF,F,hF,HF⟩ := rieBC3_source hn hL
  obtain ⟨N,hN,_,_,UN,hUN,HN⟩ := rieHU_source hn hL heta
  obtain ⟨S0,hS0,US,hUS,HS⟩ := rieBCU_scalarSharp_onSource hn hL heta
  obtain ⟨P0,hP0,UP,hUP,HP⟩ := rieBCU_scalarNormalized_onSource hn hL heta
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  obtain ⟨UE,hUE,HE⟩ := epsilonCap_from_coneCutoff (lt_min heA.1 heM)
  let U := min UE (min UA (min UF (min UN (min US (min UP (min UM UO))))))
  let l := |L/2|
  let K := S0+N+4*M+l*M+l*M*(A+1)+l*M*(N+1)
  have hInK : l*M*(N+1) ≤ K := le_add_of_nonneg_left (by positivity)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hSK : S0 ≤ K := by dsimp [K]; linarith only [hN,show 0 ≤ 4*M+l*M+l*M*(A+1)+l*M*(N+1) by positivity]
  have hNK : N ≤ K := by dsimp [K]; linarith only [hS0,show 0 ≤ 4*M+l*M+l*M*(A+1)+l*M*(N+1) by positivity]
  have hMK : 4*M ≤ K := by dsimp [K]; linarith only [hS0,hN,show 0 ≤ l*M+l*M*(A+1)+l*M*(N+1) by positivity]
  have hRK : l*M ≤ K := by dsimp [K]; linarith only [hS0,hN,hM,show 0 ≤ l*M*(A+1)+l*M*(N+1) by positivity]
  have hRVK : l*M*(A+1) ≤ K := by dsimp [K]; linarith only [hS0,hN,hM,show 0 ≤ l*M+l*M*(N+1) by positivity]
  obtain ⟨J,hJ,HJ⟩ := gamma_mixedNull_from_scalarRows K S0 T hK hSK hT.le
  let R := (1+4*S0)*F
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let G0 := K+R+(1+S0)*J
  have hG0 : 0 ≤ G0 := by dsimp [G0]; positivity
  have hKG : K ≤ G0 := by dsimp [G0]; linarith only [hR,show 0 ≤ (1+S0)*J by positivity]
  have hRG : R ≤ G0 := by dsimp [G0]; linarith only [hK,show 0 ≤ (1+S0)*J by positivity]
  have hJG : J ≤ G0 := by dsimp [G0]; nlinarith only [hK,hR,mul_nonneg hS0.le hJ.le]
  have hJ2G : (1+S0)*J ≤ G0 := by dsimp [G0]; linarith only [hK,hR]
  let B0 := K+R+2
  have hB0 : 0 ≤ B0 := by dsimp [B0]; positivity
  have hKB0 : K ≤ B0 := by dsimp [B0]; linarith only [hR]
  have hNB : N ≤ B0 := hNK.trans hKB0
  have hRB : R ≤ 2*B0 := by dsimp [B0]; linarith only [hK,hR]
  have hOneB : 1 ≤ B0 := by dsimp [B0]; linarith only [hK,hR]
  let B := K+G0+2*B0+P0
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hKB : K ≤ B := by dsimp [B]; linarith only [hG0,hB0,hP0]
  have hGB : G0 ≤ B := by dsimp [B]; linarith only [hK,hB0,hP0]
  have hBB : 2*B0 ≤ B := by dsimp [B]; linarith only [hK,hG0,hP0]
  have hPB : P0 ≤ B := by dsimp [B]; linarith only [hK,hG0,hB0]
  obtain ⟨C,hC,HC⟩ := bondiFullC3_from_sourceRows B T hB hT.le
  refine ⟨C,hC,U,lt_min hUE.1 (lt_min hUA.1 (lt_min hUF.1 (lt_min hUN
    (lt_min hUS.1 (lt_min hUP.1 (lt_min hUM hUO.1)))))),?_⟩
  intro c hc uIn hu eps heps S hDB hDE hdB hdE D chart BE inv phiB gammaB barB Frame
  have liftU {Z : ℝ} (hle : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg hle).trans hu.1,hu.2⟩
  have he := HE uIn (liftU (min_le_left _ _)) eps heps
  have liftE {e : ℝ} (hle : min eA eM ≤ e) : eps ∈ Ioo 0 (min e (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans hle)) (he.2.trans_le (min_le_right _ _))⟩
  have hA' := HA c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (min_le_left _ _)) S hDB hDE hdB hdE
  have hM' := HM c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (min_le_right _ _)) S hDB hDE hdB hdE
  have hS' := HS c hc uIn (liftU (by simp [U,min_le_iff])) eps heps S hDB hDE hdB hdE
  have hP' := HP c hc uIn (liftU (by simp [U,min_le_iff])) eps heps S hDB hDE hdB hdE
  have hN' := (HN c hc).2 uIn (liftU (by simp [U,min_le_iff])) eps heps S hDB hDE hdB hdE
  have hclose := (HO c hc uIn (liftU (by simp [U,min_le_iff])) eps heps).2.2
  have hcl : D ⊆ closure (interior D) := by simpa only [D,hDE] using hclose
  obtain ⟨_,_,H⟩ := HF uIn (liftU (by simp [U,min_le_iff]))
  obtain ⟨H,_⟩ := H c hc eps heps S hDB hDE hdB hdE
  clear HA HM HS HP HN HO HF HE
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have he16 := heps.2.le.trans (min_le_left _ _)
  have hshift := rrP_parameterShifts hc0 hc1 heps.1.le he16
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hshift.2.2.2.1])
  obtain ⟨hcompact,hsections⟩ := epsilonRegion_compact_slices uIn (uEps eps) c L eps
  rw [← hDE] at hcompact hsections
  let r := S.radiusEps
  let f := S.phiEps
  let g := fun q => S.OmegaEpsSq q/partialV D r q
  let gb := fun q => -2*partialU D r q
  let hs := S.solutionEps
  have hP (q : ℝ × ℝ) (hq : q ∈ D) : 1/4 ≤ partialV D r q :=
    (hM' q hq).2.2.1.1
  have hPpos (q : ℝ × ℝ) (hq : q ∈ D) : 0 < partialV D r q := by
    linarith only [hP q hq]
  have hgReg : ContDiffOn ℝ 3 g D := hs.2.2.1.div
    (contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1) (fun q hq => (hPpos q hq).ne')
  have hreg := bondiC3_orderedRegularity_of_solution hs hcompact hsections hPpos
  refine ⟨?_,?_⟩
  · intro field hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact hreg.2.2.1
    · exact hreg.2.2.2.1
    · exact hreg.2.2.2.2.1
  · intro p hp
    let u := |p.1|
    let v := |p.2|
    let X := |p.1/p.2|
    have hpG : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
    have hpu := hpG.2.1.trans_lt (uEps_neg heps.1)
    have hpv := hpG.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce hpu)
    have hu0 : 0 < u := abs_pos.mpr hpu.ne
    have hv0 : 0 < v := abs_pos.mpr hpv.ne
    have huIn1 : -1 ≤ uIn := by
      have hh := (show U ≤ UE from min_le_left _ _).trans hUE.2
      linarith only [hu.1,hh]
    have hu1 : u ≤ 1 := by
      rw [show u = -p.1 from abs_of_neg hpu]
      linarith only [huIn1,hpG.1]
    have hvu : v ≤ u := by
      dsimp only [v,u]
      rw [abs_of_neg hpu,abs_of_neg hpv]
      exact neg_le_neg hpG.2.2.1
    have hv1 := hvu.trans hu1
    have hXV : X = u/v := abs_div _ _
    have hX : 1 ≤ X := by rw [hXV]; exact (one_le_div hv0).2 hvu
    have hx0 : 0 ≤ X := zero_le_one.trans hX
    have hXe : X^((cEps c eps)^2) ≤ X^(c^2) :=
      Real.rpow_le_rpow_of_exponent_le hX hshift.2.2.2.2.1
    have hr0 : 0 ≤ r p := (hdE.1 p hp).1
    have hseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
      change (p.1,t) ∈ S.domainEps
      rw [hDE]
      exact ⟨hpG.1,hpG.2.1,ht'.1,ht'.2.trans hpG.2.2.2⟩
    have hrU : r p ≤ u := by
      have hz := (hdE.1 _ (hseg p.1 ⟨le_rfl,hpG.2.2.1⟩)).2.mpr rfl
      have hh := (Prio7.r63b5_radiusFromOutgoing hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
        hpG.2.2.1 hseg hz (fun t ht' => (hM' _ (hseg t ht')).2.2.1)).2
      change r p ≤ (3/4)*(p.2-p.1) at hh
      rw [show u = -p.1 from abs_of_neg hpu]
      linarith only [hh,hpv,hpu]
    obtain ⟨_,_,hPp,hQp,hO,_,_,_,_,_,_⟩ := hM' p hp
    have hPv : partialV D r p ≤ 1 := hPp.2.trans (by norm_num)
    have hQ : |partialU D r p| ≤ 3/4 := by rw [← abs_neg,abs_of_nonneg (by linarith only [hQp.1])]; exact hQp.2
    have hg : |g p| ≤ K*X^(c^2) := by
      have hp0 := hPpos p hp
      rw [show |g p| = |S.OmegaEpsSq p|/partialV D r p from by dsimp only [g]; rw [abs_div,abs_of_pos hp0]]
      apply (div_le_iff₀ hp0).2
      calc
        _ ≤ M*X^(c^2) := hO
        _ = (4*M)*X^(c^2)*(1/4) := by ring
        _ ≤ K*X^(c^2)*partialV D r p := by gcongr <;> exact hPp.1
    have Hrad := bondi_mixedRadius_from_lapse hs hp hM.le hA.le hv0 hX hXV hr0 hrU
      (by rw [abs_of_pos (hPpos p hp)]; exact hPv) hO (hA' p hp).1
    have hk : |partialU D (partialV D r) p| ≤ K*r p*X^(c^2) := Hrad.1.trans (by gcongr)
    have hell : |partialV D (partialU D (partialV D r)) p| ≤ K*X^(c^2+1) := Hrad.2.trans (by gcongr)
    obtain ⟨hlu,hruu,_,_,_,_,_,hruuu,hruuuv,hruuvv,_,_,_,hruuuu,_,_,_,_,
      hgu,hguu,hguuu,hguuv,_⟩ := hN' p hp
    have hruuv0 := bondi_radiusUUV_from_lapse hs hp hM.le hN.le hu0 hx0 hr0 hrU
      (hQ.trans (by norm_num)) hO hlu
    have hruu' : |partialU D (partialU D r) p| ≤ N*u :=
      hruu.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hN.le)
    have hgu' : |partialU D g p| ≤ K*X^(c^2)/u := hgu.trans (by gcongr)
    obtain ⟨ha,hc2,hd,_,hb,he2,hh,hj⟩ := hS' p hp
    have sw : EqOn (partialV D (partialU D (partialV D f)))
        (partialU D (partialV D (partialV D f))) D :=
      fun q hq => (partialU_partialV_comm
        (contDiffOn_partialV (n := 2) hs.2.2.2.2.1 hs.2.1) hs.2.1 hq (hcl hq)).symm
    have he3 := (le_of_eq (congrArg abs (sw hp))).trans he2
    have Hg := HT c hc uIn huIn1 eps ⟨heps.1,he16⟩ p hpG (r p) hr0 hrU
    obtain ⟨hvgu',hvvgu'⟩ := HJ hs hcompact hcl hsections hP p hp hu0 hv0 hvu hx0 hXV hr0 hrU
      (hQ.trans (by norm_num)) hPv Hg.2.2.1 Hg.2.2.2.1 hg hgu' ha hb hc2 hd he3 hh hj hk hell
    obtain ⟨Hconv,_,_,_,W⟩ := H p hp
    obtain ⟨_,eg1,eg2,eg3,_,_,_⟩ := Hconv g (by
      simp only [mem_insert_iff,mem_singleton_iff]
      exact Or.inr (Or.inl rfl))
    obtain ⟨_,eb1,eb2,eb3,_,_,_⟩ := Hconv gb (by
      simp only [mem_insert_iff,mem_singleton_iff]
      exact Or.inr (Or.inr rfl))
    obtain ⟨_,_,_,wg1,wg2,wg3,wb1,wb2,wb3,_,_,_⟩ := W
    rw [eg1] at wg1
    rw [eg2] at wg2
    rw [eg3] at wg3
    have hXs : 0 ≤ X^(c^2) := Real.rpow_nonneg hx0 _
    have Hgout := bcl_inverseUniform (hPpos p hp) hPv hv0 hS0.le hF.le hXe hXs hh hj wg1 wg2 wg3
    rw [eb1] at wb1
    rw [eb2] at wb2
    rw [eb3] at wb3
    have Hbout := bcl_inverseBarUniform (hPpos p hp) hPv hv0 hS0.le hF.le
      hu0.le hu1 hv1 hXe hXs hh hj wb1 wb2 wb3
    clear Hconv H hS' hN' hA'
    have Hgj := bondi_gamma_normalized_from_rows hs.2.1 hcl hgReg hp
      hG0 hKG hRG hJG hJ2G (hNK.trans hKG) hu0 hu1 hv0 hX hg
      Hgout.1 Hgout.2.1 Hgout.2.2 hgu' hvgu' hvvgu' hguu hguuv hguuu
    have Hbj := bondi_bar_normalized_from_rows hs.2.1 hcl hs.2.2.2.1 hp
      hB0 hRB hNB (hInK.trans hKB0) hOneB hu0 hu1 hv0 hv1 hX (sq_nonneg c)
      (hQ.trans (by norm_num)) hruu' hruuv0 hruuvv hruuu hruuuv hruuuu
      Hbout.1 Hbout.2.1 Hbout.2.2
    exact HC hs hcompact hcl hsections hP p hp hu0 hu1 hv0 hX hXV (sq_nonneg c)
      hr0 hrU hQ Hg.2.2.1 Hg.2.2.2.1
      (hSK.trans hKB) hKB (hNK.trans hKB) (hInK.trans hKB) hPB hGB hBB
      hh hj hg hgu' ha hb hc2 hd he3 hk hell hruu' hruuv0 hruuvv (hP' p hp) Hgj Hbj

end CriticalCollapse.FrontierSeam
