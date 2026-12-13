module

public import CriticalCollapse.Proofs.Prio10.WholeWidths
public import CriticalCollapse.Proofs.Prio10.ClosedRestriction
public import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification

@[expose] public section
namespace CriticalCollapse.Prio10
open Set B0 Elem Gt36 BdFam Rrx294 MiscBGB B0x287

/-- The closed strip slope and width estimates on the standing B0 fields.
Centre uniqueness and continuity identify the canonical comparison
background with the restriction of the prescribed background. -/
theorem bd_standing_background_slopes_and_width {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ e > 0, e ≤ 1/16 ∧ ∃ C > 0, ∃ K ≥ (1 : ℝ),
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0, ∀ {O r φ : ℝ × ℝ → ℝ},
      let D := b0P n uIn V0
      IsDoubleNullSolution 3 Λ D O r φ →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n O)
        (fun p => r (toUV n p)) (fun p => φ (toUV n p)) →
      ∀ eps : ℝ, 0 < eps → eps ≤ e → eps < eps1 uIn →
        let t := uEps eps
        let v := epsilonVSeam n (b0c n) Λ eps
        let a := b0c n ^ 2
        let w := tildeV eps a |t| (fun x => bondiGamma D O r (t,x))
        (|v| ≤ K*|t|^(1/(n:ℝ)) ∧
          |v|^n ≤ 2*K^n*|t|^((a+2)/2) ∧
          |v|^(2*n) ≤ 4*K^(2*n)*|t|^(a+2) ∧ |w v| ≤ |v|) ∧
        (∀ u ∈ Icc uIn t, ∀ x ∈ Icc v 0,
          (u,x) ∈ D ∧
          |partialV D (bondiGammabar D r) (u,x)| ≤ C*|u|^(a+1) ∧
          |partialV D (partialU D φ) (u,x)| ≤
            C*(|u|^a + |x|^(n-1)*|u|^(-3/2:ℝ))) := by
  obtain ⟨UB,hUB,hUB1,e,he,he16,C,hC,HB⟩ := bd_whole_background_slopes n hn Λ hΛ
  obtain ⟨K,hK,HW⟩ := bd_whole_seam_widths hn hΛ
  let U := min (1/2 : ℝ) (min UB (bgSourceCutoff hn hΛ))
  refine ⟨U,lt_min (by norm_num) (lt_min hUB (bgSourceCutoff_pos hn hΛ)), (min_le_left _ _).trans (by norm_num),
    e,he,he16,C,hC,K,hK,?_⟩
  intro uIn huIn V0 hV0 O r φ D hSol hCenter eps heps heCut he1 t v a w
  have hB : uIn ∈ Ico (-UB) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left UB _))).trans huIn.1,huIn.2⟩
  have hSrc : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_right UB _))).trans huIn.1,huIn.2⟩
  obtain ⟨Ob,rb,pb,hSb,hOb,hrb,hpb,hVb,hRows⟩ := HB uIn hB
  let P := b0P n uIn 0
  let S := toUV n '' b0D uIn
  have hPS : P ⊆ D := fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hV0.le⟩
  have hShape := toUV_image_b0D (by omega : 1 ≤ n) uIn
  have hSP : S ⊆ P := by
    rw [show S = _ from hShape]
    exact fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.le⟩
  have hDense : P ⊆ closure S := by
    intro p hp
    rcases hp.2.2.2.lt_or_eq with hneg | hzero
    · exact subset_closure (by rw [show S = _ from hShape]; exact ⟨hp.1,hp.2.1,hp.2.2.1,hneg⟩)
    · have hlow : b0VGamma n p.1 < 0 := b0Vchart_neg hp.2.1
      have hMap : MapsTo (fun x : ℝ => (p.1,x)) (Ico (b0VGamma n p.1) 0) S := by
        rw [show S = _ from hShape]
        exact fun x hx => ⟨hp.1,hp.2.1,hx.1,hx.2⟩
      have hmem : p.2 ∈ closure (Ico (b0VGamma n p.1) (0:ℝ)) := by
        rw [closure_Ico hlow.ne,hzero]
        exact ⟨hlow.le,le_rfl⟩
      exact (show (p.1,p.2) ∈ closure S from hMap.closure
        (continuous_const.prodMk continuous_id) hmem)
  have hNeg := Prio12.rr64A_standingBackgroundNegative hn hΛ hSrc hV0 hSol hCenter
  have hEqO : EqOn O Ob P := by
    apply EqOn.of_subset_closure _ (hSol.2.2.1.continuousOn.mono hPS)
      hSb.2.2.1.continuousOn hSP hDense
    rintro _ ⟨q,hq,rfl⟩
    have hv : b0Vchart n q.2 < 0 := b0Vchart_neg hq.2.2
    have hJ : (2*(n:ℝ)*|b0Vchart n q.2|^(2*(n:ℝ)-1)) ≠ 0 := by
      have hnR : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hv' := abs_pos.mpr hv.ne
      positivity
    have h := (hNeg q hq).1
    change O (toUV n q) / (2*(n:ℝ)*|b0Vchart n q.2|^(2*(n:ℝ)-1)) = _ at h
    rw [hOb ⟨q,hq,rfl⟩, bgCommon_lapse_eq hn hΛ uIn _ hv]
    have hInv := (background_power_chart 2 hn).leftInvOn hq.2.2
    change b0vOfV n (b0Vchart n q.2) = q.2 at hInv
    change O (toUV n q) = (2*(n:ℝ)*|b0Vchart n q.2|^(2*(n:ℝ)-1)) *
      bgSourceLapse hn hΛ uIn (q.1,b0vOfV n (b0Vchart n q.2))
    rw [hInv,mul_comm]
    exact (div_eq_iff hJ).mp h
  have hEqR : EqOn r rb P := by
    apply EqOn.of_subset_closure _ (hSol.2.2.2.1.continuousOn.mono hPS)
      hSb.2.2.2.1.continuousOn hSP hDense
    rintro _ ⟨q,hq,rfl⟩
    have hInv := (background_power_chart 2 hn).leftInvOn hq.2.2
    change b0vOfV n (b0Vchart n q.2) = q.2 at hInv
    rw [hrb ⟨q,hq,rfl⟩]
    change r (toUV n q) = bgSourceRadius hn hΛ uIn (q.1,b0vOfV n (b0Vchart n q.2))
    rw [hInv]
    exact (hNeg q hq).2.1
  have hEqP : EqOn φ pb P := by
    apply EqOn.of_subset_closure _ (hSol.2.2.2.2.1.continuousOn.mono hPS)
      hSb.2.2.2.2.1.continuousOn hSP hDense
    rintro _ ⟨q,hq,rfl⟩
    have hInv := (background_power_chart 2 hn).leftInvOn hq.2.2
    change b0vOfV n (b0Vchart n q.2) = q.2 at hInv
    rw [hpb ⟨q,hq,rfl⟩]
    change φ (toUV n q) = bgSourceScalar hn hΛ uIn (q.1,b0vOfV n (b0Vchart n q.2))
    rw [hInv]
    exact (hNeg q hq).2.2
  have ht := uEps_neg heps
  have hu1 : -1 < uIn := by
    have hU : U ≤ 1/2 := min_le_left _ _
    linarith only [huIn.1,hU]
  have hu := ((bn01_between_iff huIn.2 hu1 heps).mpr he1).1
  have hSeam : v < 0 := by
    have hc : NCData.cEps (b0c n) eps ≠ 0 :=
      mul_ne_zero (by linarith only [heCut.trans he16]) (b0Par_c_pos n hn).ne'
    exact b0Vchart_neg (NCData.vCurveEps_neg _ _ _ _ hΛ hc ht)
  have hVeq := partialV_eq_of_extension hPS hSb.2.1 hEqR
    (hSol.2.2.2.1.differentiableOn (by norm_num))
  have hG : EqOn (bondiGamma D O r) (bondiGamma P Ob rb) P := by
    intro p hp
    unfold bondiGamma
    rw [hEqO hp, ← hVeq hp]
  have hAt := hRows eps heps heCut he1 t ⟨hu.le,le_rfl⟩ v ⟨le_rfl,hSeam.le⟩
  have hW := HW uIn hSrc hSb hOb hrb hVb eps heps (heCut.trans he16)
    hu.le hAt.1.2.2.1 hSeam.le
  refine ⟨⟨hW.1,hW.2.1,hW.2.2.1,?_⟩,?_⟩
  · have hw : w v = tildeV eps a |t| (fun x => bondiGamma P Ob rb (t,x)) v := by
      unfold w tildeV
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_ge hSeam.le] at hx
      dsimp only
      rw [hG (hRows eps heps heCut he1 t ⟨hu.le,le_rfl⟩ x hx).1]
    rw [hw]
    exact hW.2.2.2
  · intro u hu' x hx
    have hRu := partialU_eq_of_extension hPS hSb.2.1 hEqR
      (hSol.2.2.2.1.differentiableOn (by norm_num))
    have hGbar : EqOn (bondiGammabar D r) (bondiGammabar P rb) P := by
      intro p hp
      unfold bondiGammabar
      rw [← hRu hp]
    have hGu := partialV_eq_of_extension hPS hSb.2.1 hGbar
      (by
        unfold bondiGammabar
        exact ((contDiffOn_const (c := (-2 : ℝ))).mul (Calc.contDiffOn_partialU hSol.2.1 hSol.2.2.2.1)).differentiableOn
          (by norm_num))
    have hPu := partialU_eq_of_extension hPS hSb.2.1 hEqP
      (hSol.2.2.2.2.1.differentiableOn (by norm_num))
    have hPv := partialV_eq_of_extension hPS hSb.2.1 hPu.symm
      ((Calc.contDiffOn_partialU hSol.2.1 hSol.2.2.2.2.1).differentiableOn (by norm_num))
    have h := hRows eps heps heCut he1 u hu' x hx
    exact ⟨hPS h.1,hGu h.1 ▸ h.2.2.1,hPv h.1 ▸ h.2.2.2⟩

end CriticalCollapse.Prio10
