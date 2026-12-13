module

public import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification
public import CriticalCollapse.Proofs.MiscBGB.FirstStripGammaBackground
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.RrChainC.ZeroOrderSourceGeometry

@[expose] public section

namespace CriticalCollapse.Prio10

open Set B0 B0x287 Elem Gt36 MiscBGB NCData

/-- Identification of the standing background with the canonical IIF
background on the complete negative chart (II-F-CLOSE §2.1). -/
theorem bd_firstStrip_standing_background_agreement {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 : ℝ} (hΛ : Λ < 0)
    (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0) (hV0 : 0 < V0)
    {O r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ (b0P n uIn V0) O r φ)
    (hCenter : HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n O)
      (fun p => r (toUV n p)) (fun p => φ (toUV n p))) :
    let D := toUV n '' b0D uIn
    EqOn O (bgCommonLapse hn hΛ uIn) D ∧
    EqOn r (bgCommonRadius hn hΛ uIn) D ∧
    EqOn φ (bgCommonScalar hn hΛ uIn) D := by
  intro D
  have hNeg := Prio12.rr64A_standingBackgroundNegative hn hΛ hu hV0 hSol hCenter
  have hFields (q : ℝ × ℝ) (hq : q ∈ b0D uIn) :
      O (toUV n q) = bgCommonLapse hn hΛ uIn (toUV n q) ∧
      r (toUV n q) = bgCommonRadius hn hΛ uIn (toUV n q) ∧
      φ (toUV n q) = bgCommonScalar hn hΛ uIn (toUV n q) := by
    have hv : b0Vchart n q.2 < 0 := b0Vchart_neg hq.2.2
    have hj : (2*(n:ℝ)*|b0Vchart n q.2|^(2*(n:ℝ)-1)) ≠ 0 := by
      have hnR : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hv' := abs_pos.mpr hv.ne
      positivity
    have hInv := (background_power_chart 2 hn).leftInvOn hq.2.2
    change b0vOfV n (b0Vchart n q.2) = q.2 at hInv
    obtain ⟨ho,hr,hp⟩ := hNeg q hq
    refine ⟨?_,?_,?_⟩
    · change O (toUV n q) / (2*(n:ℝ)*|b0Vchart n q.2|^(2*(n:ℝ)-1)) = _ at ho
      rw [bgCommon_lapse_eq hn hΛ uIn _ hv]
      change O (toUV n q) = (2*(n:ℝ)*|b0Vchart n q.2|^(2*(n:ℝ)-1)) *
        bgSourceLapse hn hΛ uIn (q.1,b0vOfV n (b0Vchart n q.2))
      rw [hInv, mul_comm]
      exact (div_eq_iff hj).mp ho
    · change r (toUV n q) = bgSourceRadius hn hΛ uIn (q.1,b0vOfV n (b0Vchart n q.2))
      rw [hInv]
      exact hr
    · change φ (toUV n q) = bgSourceScalar hn hΛ uIn (q.1,b0vOfV n (b0Vchart n q.2))
      rw [hInv]
      exact hp
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact (hFields q hq).1
  · rintro _ ⟨q,hq,rfl⟩
    exact (hFields q hq).2.1
  · rintro _ ⟨q,hq,rfl⟩
    exact (hFields q hq).2.2

/-- Full IIF-BG rows (II-F-CLOSE §2.1 S1–S7) for each standing B0
background. The common-chart estimates use the actual first strip
and the last row uses the physical-chart trace on the matching curve.
The uniform coefficient and cutoffs come from the landed IIF-BG. -/
theorem bd_firstStrip_standing_background {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ E > 0, E ≤ 1/16 ∧ ∃ C > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0, ∀ {O r φ : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) O r φ →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n O)
        (fun p => r (toUV n p)) (fun p => φ (toUV n p)) →
      ∀ eps, 0 < eps → eps ≤ E → eps < eps1 uIn →
      let c := b0c n
      let a := c^2
      let S := firstStripCommonDomain n c Λ eps uIn
      let g := bondiGamma S O r
      (∀ p ∈ S, |p.1|/3 ≤ r p ∧ r p ≤ |p.1| ∧ |partialU S r p| ≤ 1 ∧
        O p = g p * partialV S r p ∧ O p ≤ C*|p.1|^a ∧
        partialV S r p ≤ C*(|p.1|^(a+2)+|p.2|^(2*(n:ℝ)-1)) ∧
        g p ≤ C*|p.1|^a/(|p.1|^(a+2)+|p.2|^(2*(n:ℝ)-1)) ∧
        |partialU S φ p| ≤ C*|p.1|^(-1:ℝ) ∧
        |partialV S φ p| ≤ C*(|p.2|^((n:ℝ)-1)*|p.1|^(-1/2:ℝ)+|p.1|^(a+1))) ∧
      (∀ u ∈ Icc uIn (uEps eps),
        |partialV (b0D uIn) (fun p => φ (toUV n p)) (u,vCurveEps c Λ eps u)| ≤
          C*|u|^(-1/2:ℝ)*|vCurveEps c Λ eps u|^(-1/2:ℝ)) := by
  obtain ⟨UB,hUB,_,hUBS,EB,hEB,hEB16,C,hC,HB⟩ := iifBg hn hΛ
  obtain ⟨UG,EG,_,_,_,hUG,_,_,hEG,_,_,_,_,HG⟩ := firstStrip_actual_slice_geometry hn hΛ
  let U := min (1/2 : ℝ) (min UB UG)
  let E := min EB EG
  refine ⟨U,lt_min (by norm_num) (lt_min hUB hUG),(min_le_left _ _).trans (by norm_num),
    E,lt_min hEB hEG,(min_le_left _ _).trans hEB16,C,hC,?_⟩
  intro uIn huIn V0 hV0 O r φ hSol hCenter eps he heE heCut c a S g
  have huB : uIn ∈ Ico (-UB) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans huIn.1,huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))).trans huIn.1,huIn.2⟩
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨(neg_le_neg hUBS).trans huB.1,huB.2⟩
  have heB := heE.trans (min_le_left EB EG)
  have heG := heE.trans (min_le_right EB EG)
  have he16 := heB.trans hEB16
  have huOne : -1 < uIn := by
    have hU : U ≤ (1/2 : ℝ) := min_le_left _ _
    linarith only [huIn.1,hU]
  have huStrict := ((bn01_between_iff huIn.2 huOne he).mpr heCut).1
  have hcE : cEps c eps ≠ 0 :=
    mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hvEnd := vCurveEps_neg c Λ eps _ hΛ hcE (uEps_neg he)
  let D := toUV n '' b0D uIn
  have hInc : S ⊆ D := by
    rintro _ ⟨⟨u,v⟩,hq,rfl⟩
    have hg := HG eps uIn u v he heG huG hq.1 hq.2.1 hq.2.2
    have hv := b0Vchart_neg (n := n) (hq.2.2.trans_lt hvEnd)
    have hh := (hg.2.2.2.2.2.2.2.2 _ ⟨le_rfl,hg.2.2.2.1⟩).1
    simpa only [toUV,abs_of_neg hv,neg_neg] using hh
  have hUnique := (firstStripCommonDomain_geometry hn (b0Par_c_sq n hn) hΛ he he16 huStrict).1
  have hCanonical := bgSource_common_chart_solution hn hΛ uIn huS 2 le_rfl
  obtain ⟨ho,hr,hp⟩ := bd_firstStrip_standing_background_agreement hn hΛ huS hV0 hSol hCenter
  obtain ⟨hRows,hTrace⟩ := HB eps uIn he heB huB
  constructor
  · rintro _ ⟨⟨u,v⟩,hq,rfl⟩
    let p := toUV n (u,v)
    have hmem : p ∈ S := ⟨(u,v),hq,rfl⟩
    have hD := hInc hmem
    have huEq (f f' : ℝ × ℝ → ℝ) (heq : EqOn f f' D) (hf : ContDiffOn ℝ 1 f' D) :
        partialU S f p = partialU D f' p :=
      (Calc.partialU_congr (heq.mono hInc) hmem).trans
        (Model2.partialU_subset hInc hUnique hmem (hf.differentiableOn one_ne_zero _ hD))
    have hvEq (f f' : ℝ × ℝ → ℝ) (heq : EqOn f f' D) (hf : ContDiffOn ℝ 1 f' D) :
        partialV S f p = partialV D f' p :=
      (Calc.partialV_congr (heq.mono hInc) hmem).trans
        (Model2.partialV_subset hInc hUnique hmem (hf.differentiableOn one_ne_zero _ hD))
    have hr1 := hCanonical.2.2.2.1.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
    have hp1 := hCanonical.2.2.2.2.1.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
    have hgEq : g p = bondiGamma D (bgCommonLapse hn hΛ uIn) (bgCommonRadius hn hΛ uIn) p := by
      unfold g bondiGamma
      rw [ho hD,hvEq _ _ hr hr1]
    change |p.1|/3 ≤ r p ∧ r p ≤ |p.1| ∧ |partialU S r p| ≤ 1 ∧
      O p = g p * partialV S r p ∧ O p ≤ C*|p.1|^a ∧
      partialV S r p ≤ C*(|p.1|^(a+2)+|p.2|^(2*(n:ℝ)-1)) ∧
      g p ≤ C*|p.1|^a/(|p.1|^(a+2)+|p.2|^(2*(n:ℝ)-1)) ∧
      |partialU S φ p| ≤ C*|p.1|^(-1:ℝ) ∧
      |partialV S φ p| ≤ C*(|p.2|^((n:ℝ)-1)*|p.1|^(-1/2:ℝ)+|p.1|^(a+1))
    rw [hr hD,huEq _ _ hr hr1,ho hD,hgEq,hvEq _ _ hr hr1,huEq _ _ hp hp1,hvEq _ _ hp hp1]
    exact hRows u v hq.1 hq.2.1 hq.2.2
  · intro u hu
    have hq : (u,vCurveEps c Λ eps u) ∈ b0D uIn := by
      have hv := vCurveEps_neg c Λ eps u hΛ hcE (hu.2.trans_lt (uEps_neg he))
      have htop : vCurveEps c Λ eps u ≤ vCurveEps c Λ eps (uEps eps) :=
        (RrChainC.strip2Z0_incomingInFirstStrip hΛ hcE he hu).1.2.2.1
      have hh := hInc (show toUV n (u,vCurveEps c Λ eps u) ∈ S from
        ⟨(u,vCurveEps c Λ eps u),⟨hu,le_rfl,htop⟩,rfl⟩)
      obtain ⟨q,hq,heq⟩ := hh
      have hpEq : q = (u,vCurveEps c Λ eps u) := by
        have hleft := (background_power_chart 2 hn).leftInvOn hq.2.2
        have hright := (background_power_chart 2 hn).leftInvOn hv
        have hfst : q.1 = u := by
          simpa only [toUV] using congrArg Prod.fst heq
        exact Prod.ext hfst
          (hleft.symm.trans ((congrArg (fun p => b0vOfV n p.2) heq).trans hright))
      simpa only [hpEq] using hq
    have hEq : EqOn (fun p => φ (toUV n p)) (bgSourceScalar hn hΛ uIn) (b0D uIn) :=
      fun p hp => (Prio12.rr64A_standingBackgroundNegative hn hΛ huS hV0 hSol hCenter p hp).2.2
    rw [Calc.partialV_congr hEq hq]
    exact hTrace u hu

end CriticalCollapse.Prio10
