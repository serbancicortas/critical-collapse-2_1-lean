module

public import CriticalCollapse.Proofs.RiEps.BackgroundOutgoingJets
public import CriticalCollapse.Proofs.RiEps.ScalarThirdWeights
public import CriticalCollapse.Proofs.RiEps.LapseCommutation

@[expose] public section
namespace CriticalCollapse.RiEps
open Set Filter Topology DoubleNull GarfExact Ri211 Riabc272 Rij276

/-- Graph nodes RIE-DU/RIE-HU (RIEOPEN-CLOSE §§3.4,4.1): the
unweighted mixed third background scalar bound follows from landed
RR-63A-U and the differentiated centre transport equation. No numerical
HU row is assumed. The bound includes the centre by continuity of the
finite-C3 within-domain jet. Constants precede the cone and fields. -/
theorem background_mixedThird_registered {n : ℕ} {Lambda c K : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (hparam : (c^2,K) ∈ campaignParameters n Lambda) :
    ∃ U0 ∈ Ioc (0 : ℝ) 1, ∃ C > 0,
      ∀ uIn < (0 : ℝ), |uIn| ≤ U0 → ∀ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda (regionK (c^2) K uIn) O r phi →
      HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) O r phi →
      let D := regionK (c^2) K uIn
      ∀ p ∈ D,
      |partialU D (partialU D (partialV D phi)) p| ≤
        C/|p.1|^3*|p.1/p.2|^(3/2 : ℝ) := by
  obtain ⟨hc,hc1,hK⟩ := (riaBc_campaign_compact (by omega : 2 ≤ n) hLambda).2 hparam
  have hgap : 0 < 2-c^2*(c^2+1) := by
    have H := mul_pos (sub_pos.mpr hc1) (by nlinarith only [sq_nonneg c] : 0 < c^2+2)
    nlinarith only [H]
  obtain ⟨M,hM,HM⟩ := regionK_uniform_productScales (c^2) K (sq_nonneg c) hc1.le hgap hK
  obtain ⟨C0,_hC0,BG,hBG,UB,hUB,hUB1,HB⟩ := Ria279.rr63aU_estimates7 hn hLambda
  obtain ⟨UC,hUC,BC,hBC,HC⟩ := background_secondU_registered hn hLambda hparam
  let BT := bootstrapThreshold Lambda (c^2) K
  have hBT : 0 < BT := riaBc_threshold_positive hLambda hc hc1 hK
  let U0 := min UB (min UC BT)
  have hU0 : 0 < U0 := lt_min hUB (lt_min hUC.1 hBT)
  have hU01 : U0 ≤ 1 := (min_le_left _ _).trans hUB1
  let B := 2+BG+M+BC+BG*M+2*|Lambda/2| *BG
  have hB : 0 ≤ B := by dsimp [B]; nlinarith only [hBG,hM,hBC,mul_nonneg hBG.le hM.le,mul_nonneg (abs_nonneg (Lambda/2)) hBG.le]
  have hB1 : 1 ≤ B := by dsimp [B]; nlinarith only [hBG,hM,hBC,mul_nonneg hBG.le hM.le,mul_nonneg (abs_nonneg (Lambda/2)) hBG.le]
  have hBGb : BG ≤ B := by dsimp [B]; nlinarith only [hBG,hM,hBC,mul_nonneg hBG.le hM.le,mul_nonneg (abs_nonneg (Lambda/2)) hBG.le]
  have hMb : M ≤ B := by dsimp [B]; nlinarith only [hBG,hM,hBC,mul_nonneg hBG.le hM.le,mul_nonneg (abs_nonneg (Lambda/2)) hBG.le]
  have hBCb : BC ≤ B := by dsimp [B]; nlinarith only [hBG,hM,hBC,mul_nonneg hBG.le hM.le,mul_nonneg (abs_nonneg (Lambda/2)) hBG.le]
  have hBM : BG*M ≤ B := by dsimp [B]; nlinarith only [hBG,hM,hBC,mul_nonneg hBG.le hM.le,mul_nonneg (abs_nonneg (Lambda/2)) hBG.le]
  have hBMr : BG*M+1 ≤ B := by dsimp [B]; nlinarith only [hBG,hM,hBC,mul_nonneg hBG.le hM.le,mul_nonneg (abs_nonneg (Lambda/2)) hBG.le]
  have hBL : 2*|Lambda/2| *BG ≤ B := by dsimp [B]; nlinarith only [hBG,hM,hBC,mul_nonneg hBG.le hM.le,mul_nonneg (abs_nonneg (Lambda/2)) hBG.le]
  have hBL1 : |Lambda/2| *BG ≤ B := by nlinarith only [hBL,mul_nonneg (abs_nonneg (Lambda/2)) hBG.le]
  obtain ⟨C,hC,H⟩ := scalarWave_secondU_firstV_weighted B hB
  refine ⟨U0,⟨hU0,hU01⟩,C,hC,?_⟩
  intro uIn huIn hcut O r phi hs hd D
  have hcutB : |uIn| ≤ UB := hcut.trans (min_le_left _ _)
  have hcutC : |uIn| ≤ UC := hcut.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcutT : |uIn| ≤ BT := hcut.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs2 : IsDoubleNullSolution 2 Lambda D O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  obtain ⟨H0,H1,H2,_H3,_H4,_H5⟩ := HB c K uIn hparam huIn hcutB O r phi hs2 hd
  clear HB _H3 _H4 _H5
  have HUU := HC uIn huIn hcutC O r phi hs hd
  clear HC
  have hP1 := riaBc_threshold_p1 hLambda hc hc1 hK huIn hcutT
  have hclosure : D ⊆ closure (interior D) :=
    Riasm275.MetricBridge.region_subset_closure_interior (sq_nonneg c) hK huIn hP1
  have hsub : D ⊆ D0 := regionK_subset_D0 hK
  have hcabs : |c| ≤ 1 := by nlinarith only [sq_abs c,hc1,abs_nonneg c]
  have hU1 (p : ℝ × ℝ) (hp : p ∈ D) : |p.1| ≤ 1 := by
    rw [abs_of_neg hp.2.1]
    have hh : -uIn ≤ 1 := by rw [← abs_of_neg huIn]; exact hcut.trans hU01
    linarith only [hh,hp.1]
  have hru (p : ℝ × ℝ) (hp : p ∈ D) : |partialU D r p| ≤ 1 := by
    have hh := (H2.1 p hp).1
    rw [abs_of_nonpos (by linarith only [hh.2.2.1] : partialU D r p ≤ 0)]
    exact hh.2.2.2.1.trans (by norm_num)
  have hrv (p : ℝ × ℝ) (hp : p ∈ D) : |partialV D r p| ≤ 1 := by
    have hh := (H2.1 p hp).1
    rw [abs_of_nonneg (by linarith only [hh.1] : 0 ≤ partialV D r p)]
    exact hh.2.1.trans (by norm_num)
  have hrU (p : ℝ × ℝ) (hp : p ∈ D) : r p ≤ |p.1| := by
    have hh := (H2.1 p hp).1.2.2.2.2.2.1
    rw [abs_of_neg hp.2.1]
    linarith only [hh,(hsub hp).2,hp.2.1]
  have hsc (p : ℝ × ℝ) (hp : p ∈ D) := HM hp (hU1 p hp) (hd.1 p hp).1 (hrU p hp)
  have hwave (q : ℝ × ℝ) (hq : q ∈ D) :
      2*r q*partialU D (partialV D phi) q+
        partialU D r q*partialV D phi q+partialV D r q*partialU D phi q = 0 := by
    linear_combination (hs.2.2.2.2.2.2 q hq).1
  have hOff (p : ℝ × ℝ) (hp : p ∈ D) (hoff : p.1 < p.2) :
      |partialU D (partialU D (partialV D phi)) p| ≤
        C/|p.1|^3*|p.1/p.2|^(3/2 : ℝ) := by
    have hU : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
    have hV : 0 < |p.2| := abs_pos.mpr (hsub hp).2.ne
    have hX : 1 ≤ |p.1/p.2| := by
      rw [abs_div]
      apply (one_le_div hV).2
      rw [abs_of_neg hp.2.1,abs_of_neg (hsub hp).2]
      exact neg_le_neg hp.2.2.1
    have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D :=
      ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
    have hr0 : r (p.1,p.1) = 0 := (hd.1 _ (hseg p.1 ⟨le_rfl,hp.2.2.1⟩)).2.mpr rfl
    apply H hs.2.1 hclosure (hs.2.2.2.1.of_le (by norm_num)) hs.2.2.2.2.1
      hwave hoff hU (hU1 p hp) hX hseg hr0
    intro t ht
    have hq := hseg t ht
    have htneg : t < 0 := ht.2.trans_lt (hsub hp).2
    have htV : 0 < |t| := abs_pos.mpr htneg.ne
    have hXt : 1 ≤ |p.1/t| := by
      rw [abs_div]
      apply (one_le_div htV).2
      rw [abs_of_neg hp.2.1,abs_of_neg htneg]
      exact neg_le_neg ht.1
    have hXt0 : 0 < |p.1/t| := lt_of_lt_of_le (by norm_num) hXt
    have hXtP : |p.1/t| ≤ |p.1/p.2| := by
      rw [abs_div,abs_div]
      apply div_le_div_of_nonneg_left hU.le hV
      rw [abs_of_neg htneg,abs_of_neg (hsub hp).2]
      exact neg_le_neg ht.2
    have hscl := hsc (p.1,t) hq
    have hrq : 0 ≤ r (p.1,t) := (hd.1 _ hq).1
    have hrqU := hrU (p.1,t) hq
    have hqG := (H2.1 (p.1,t) hq).1
    obtain ⟨hpu,hpv,_⟩ := H2.2.1 (p.1,t) hq
    obtain ⟨_hf,_hF,_hW,_hWU,_hWV,_hfU,_hfV,_hlV,_hlU,_hOV,hOU,_hrVV,hrUU,_hrest⟩ := H1 (p.1,t) hq
    obtain ⟨_hg0,_hglo,_hghi,_hrd,_hrlo,_hrhi,_hrv,_hrvc,_hru,_hrm,_henergy,_hlog,_hOlo,hO,_hgRest⟩ := H0 (p.1,t) hq
    have hlow := background_scalar_outgoingJets hs.2.1 hsub hs.2.2.2.2.1 hcabs hBG.le hM.le hq
      hscl.2.2.2.1 hscl.1 (H2.1 (p.1,t) hq).2.2.2.2.2.2
      (H2.2.2.1 (p.1,t) hq).2.2.1 (H2.2.2.1 (p.1,t) hq).2.2.2
    have hratio : |p.1|^ (c^2)*|t|^(-c^2-1) = |p.1/t|^(c^2)/|t| := by
      rw [abs_div,Real.div_rpow hU.le htV.le,div_eq_mul_inv,div_eq_mul_inv,
        ← Real.rpow_neg htV.le,← Real.rpow_neg_one,mul_assoc,← Real.rpow_add htV]
      congr 1
    have hOv : |partialV D O (p.1,t)| ≤ BG*|p.1/t|^(c^2)/|t| := by
      have hh := (H2.2.1 (p.1,t) hq).2.2.2.1
      simpa only [mul_assoc,hratio,mul_div_assoc] using hh
    have hOu : |partialU D O (p.1,t)| ≤ BG*|p.1/t|^(c^2)/|p.1| := by
      simpa only [abs_div] using hOU
    have hO' : |O (p.1,t)| ≤ BG*|p.1/t|^(c^2) := by
      rw [abs_of_pos (hs.2.2.2.2.2.1 _ hq)]
      simpa only [abs_div] using hO
    have heq : EqOn (partialU D (partialV D r)) (fun z => (Lambda/2)*O z*r z) D := by
      intro z hz
      have hh := (hs.2.2.2.2.2.2 z hz).2.1
      linarith only [hh]
    have hruv : |partialU D (partialV D r) (p.1,t)| ≤
        (|Lambda/2| *BG)*(r (p.1,t)*|p.1/t|^(c^2)) := by
      rw [heq hq,abs_mul,abs_mul,abs_of_nonneg hrq]
      calc
        _ ≤ |Lambda/2| *(BG*|p.1/t|^(c^2))*r (p.1,t) := by gcongr
        _ = _ := by ring
    have hruuv : |partialU D (partialU D (partialV D r)) (p.1,t)| ≤
        (2*|Lambda/2| *BG)*|p.1/t|^(c^2) := by
      rw [(radius_secondU_transport_equation hs hclosure hq).1,abs_mul]
      calc
        _ ≤ |Lambda/2| *(|partialU D O (p.1,t)| *r (p.1,t)+|O (p.1,t)| *|partialU D r (p.1,t)|) := by
          gcongr
          exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul,abs_of_nonneg hrq])
        _ ≤ |Lambda/2| *((BG*|p.1/t|^(c^2)/|p.1|)*|p.1|+(BG*|p.1/t|^(c^2))*1) := by
          gcongr; exact hru (p.1,t) hq
        _ = _ := by field_simp; ring
    have hrV3 : ContDiffOn ℝ 3 (partialV D r) D := contDiffOn_partialV hs.2.2.2.1 hs.2.1
    have heV : partialU D (partialV D (partialV D r)) (p.1,t) =
        (Lambda/2)*(partialV D O (p.1,t)*r (p.1,t)+O (p.1,t)*partialV D r (p.1,t)) := by
      rw [partialU_partialV_comm (hrV3.of_le (by norm_num)) hs.2.1 hq (hclosure hq),
        partialV_congr heq hq]
      have hdO := hs.2.2.1.differentiableOn (by norm_num) _ hq
      have hdr := hs.2.2.2.1.differentiableOn (by norm_num) _ hq
      have hh := partialV_eq_of_hasFDerivWithinAt
        ((hdO.hasFDerivWithinAt.const_mul (Lambda/2)).mul hdr.hasFDerivWithinAt) (hs.2.1 _ hq)
      change partialV D (fun z => (Lambda/2)*O z*r z) (p.1,t) = _ at hh
      rw [hh]
      change (Lambda/2)*O (p.1,t)*partialV D r (p.1,t)+r (p.1,t)*((Lambda/2)*partialV D O (p.1,t)) = _
      ring
    have hPv : 0 ≤ partialV D r (p.1,t) := by linarith only [hqG.1]
    have hPvBound := (hrv (p.1,t) hq).trans hXt
    have hruvv : |partialU D (partialV D (partialV D r)) (p.1,t)| ≤
        (2*|Lambda/2| *BG)*|p.1/t|^(c^2)*|p.1/t| := by
      rw [heV,abs_mul]
      calc
        _ ≤ |Lambda/2| *(|partialV D O (p.1,t)| *r (p.1,t)+|O (p.1,t)| *|partialV D r (p.1,t)|) := by
          gcongr
          exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul,abs_of_nonneg hrq])
        _ ≤ |Lambda/2| *((BG*|p.1/t|^(c^2)/|t|)*|p.1|+(BG*|p.1/t|^(c^2))*|p.1/t|) := by
          gcongr
        _ = _ := by simp only [abs_div]; ring
    have hrvv : |partialV D (partialV D r) (p.1,t)| ≤ BG*M/|p.1| *|p.1/t| := by
      have hh := (H2.2.1 (p.1,t) hq).2.2.2.2
      calc
        _ ≤ BG*r (p.1,t)*|p.1/t|^(c^2+1) := by simpa only [abs_div] using hh
        _ = BG*(r (p.1,t)*|p.1| *|p.1/t|^(c^2))/|p.1| *|p.1/t| := by
          rw [Real.rpow_add hXt0,Real.rpow_one]; field_simp
        _ ≤ _ := by gcongr; exact hscl.2.2.2.1
    have hpv' : |partialV D phi (p.1,t)| ≤ BG/|p.1| *|p.1/t|^(1/2 : ℝ) := by
      have hw : |p.1*t|^(-(1:ℝ)/2) = |p.1|⁻¹*|p.1/t|^(1/2 : ℝ) := by
        rw [abs_mul,abs_div,Real.div_rpow hU.le htV.le,Real.mul_rpow hU.le htV.le,
          div_eq_mul_inv (|p.1|^(1/2 : ℝ)) (|t|^(1/2 : ℝ)),← Real.rpow_neg htV.le,
          ← Real.rpow_neg_one,← mul_assoc,← Real.rpow_add hU]
        norm_num
      change |partialV D phi (p.1,t)| ≤ BG*|p.1*t|^(-(1:ℝ)/2) at hpv
      rw [hw] at hpv
      simpa only [div_eq_mul_inv,mul_assoc] using hpv
    refine ⟨hqG.1,(hru (p.1,t) hq).trans hB1,hrUU.trans (by gcongr),
      r (p.1,t)*|p.1/t|^(c^2),|p.1/t|^(c^2),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · nlinarith only [hscl.2.2.2.1,hMb]
    · have hh : |p.1/t|^(c^2)*|p.1|^2 ≤ M := by nlinarith only [hscl.1]
      exact hh.trans (hMb.trans (le_mul_of_one_le_right hB (Real.one_le_rpow hX (by norm_num))))
    · exact hruv.trans (by gcongr)
    · exact hruuv.trans (by gcongr)
    · exact hruvv.trans (by gcongr)
    · exact hrvv.trans (by gcongr)
    · exact hpu.trans (by gcongr)
    · exact hpv'.trans (by gcongr)
    · exact hlow.1.trans (by gcongr)
    · exact hlow.2.1.trans (by gcongr)
    · exact hlow.2.2.trans (by gcongr)
    · exact (HUU (p.1,t) hq).1.trans (by gcongr)
  intro p hp
  let S := {q : ℝ × ℝ | q ∈ D ∧ q.1 < q.2}
  have hcl : p ∈ closure S :=
    Riasm275.MetricBridge.region_subset_closure_offCentre (sq_nonneg c) hK huIn hP1 hp
  have : NeBot (𝓝[S] p) := mem_closure_iff_clusterPt.mp hcl
  have hjet : ContinuousOn (partialU D (partialU D (partialV D phi))) D :=
    (contDiffOn_partialU (n := 0) (contDiffOn_partialU (n := 1)
      (contDiffOn_partialV (n := 2) hs.2.2.2.2.1 hs.2.1) hs.2.1) hs.2.1).continuousOn
  have hleft := (hjet.abs p hp).mono (show S ⊆ D from fun _ hq => hq.1)
  have hright : ContinuousAt (fun q : ℝ × ℝ => C/|q.1|^3*|q.1/q.2|^(3/2 : ℝ)) p := by
    have hu : p.1 ≠ 0 := hp.2.1.ne
    have hv : p.2 ≠ 0 := (hsub hp).2.ne
    have hau : |p.1|^3 ≠ 0 := pow_ne_zero 3 (abs_ne_zero.mpr hu)
    exact (continuousAt_const.div (continuousAt_fst.abs.pow 3) hau).mul
      ((continuousAt_fst.div continuousAt_snd hv).abs.rpow_const (Or.inr (by norm_num)))
  apply le_of_tendsto_of_tendsto hleft hright.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact hOff q hq.1 hq.2

end CriticalCollapse.RiEps
