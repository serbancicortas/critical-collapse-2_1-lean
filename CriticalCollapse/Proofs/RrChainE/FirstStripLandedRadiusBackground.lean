module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground
public import CriticalCollapse.Proofs.MiscBGB.RegionIRadiusRefined
public import CriticalCollapse.Proofs.RiiEps.FirstStripDomain
public import CriticalCollapse.Proofs.RrChainE.FirstStripTriangle

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set B0 Elem NCData MiscBGB RiiEps

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.2–2.5). On the physical
strip the background has a positive outgoing radius derivative and the
sharp radius and incoming derivative remainders. On the Region I part,
the raw outgoing displacement is absorbed by the matching width. -/
theorem rr64c1_landedRadiusBackground {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ E > 0, E ≤ 1/16 ∧ ∃ C > 0,
      ∀ uIn eps : ℝ, uIn ∈ Ico (-U) 0 → 0 < eps → eps ≤ E →
      let D := firstStripSourceDomain n Λ uIn eps
      let r := bgCommonRadius hn hΛ uIn
      UniqueDiffOn ℝ D →
      ∀ p ∈ D, 0 < partialV D r p ∧
        |r p - |p.1|/2| ≤ C*|p.1|^(b0c n^2+2) ∧
        |partialU D r p+1/2| ≤ C*|p.1|^2 := by
  obtain ⟨UI,hUI,hUI1,EI,hEI,hEI16,HI⟩ :=
    iifBg_firstStrip_source_split hn (b0Par_c_sq n hn) hΛ
  obtain ⟨CR,hCR,UR,hUR,_,hURS,HR⟩ := bgSource_regionI_radius_errors hn hΛ
  obtain ⟨_,_,UP,hUP,_,_,HP⟩ := bgSource_regionI_bounds hn hΛ
  obtain ⟨_,_,K,hK,HK⟩ := rr64c1_prescribedCurveWidth hn hΛ
  let U := min UI (min UR (min UP (u9SourceCutoff hn hΛ)))
  let C := CR+K^(2*(n:ℝ))/2+bgSourceCoefficient hn hΛ
  have hBG := bgSourceCoefficient_pos hn hΛ
  have hUI' : U ≤ UI := min_le_left _ _
  have hUR' : U ≤ UR := (min_le_right _ _).trans (min_le_left _ _)
  have hUP' : U ≤ UP := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hU9' : U ≤ u9SourceCutoff hn hΛ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCR' : CR ≤ C := by
    dsimp only [C]
    linarith only [hBG, show 0 ≤ K^(2*(n:ℝ))/2 by positivity]
  have hBG' : bgSourceCoefficient hn hΛ ≤ C := by
    dsimp only [C]
    linarith only [hCR, show 0 ≤ K^(2*(n:ℝ))/2 by positivity]
  refine ⟨U,lt_min hUI (lt_min hUR (lt_min hUP (u9SourceCutoff_spec hn hΛ).1)),
    EI,hEI,hEI16,C,by dsimp only [C]; positivity,?_⟩
  intro uIn eps hu he heE D r hD
  have hcut : |uIn| ≤ U := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨(neg_le_neg (hUR'.trans hURS)).trans hu.1,hu.2⟩
  have he16 := heE.trans hEI16
  have hce : cEps (b0c n) eps ≠ 0 :=
    mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  have hEnd := uEps_neg he
  let A := toUV n '' b0D uIn
  have hRaw (p : ℝ × ℝ) (hp : p ∈ D) :
      ∃ q : ℝ × ℝ, q.1 ∈ Icc uIn (uEps eps) ∧
        vCurveEps (b0c n) Λ eps q.1 ≤ q.2 ∧
        q.2 ≤ vCurveEps (b0c n) Λ eps (uEps eps) ∧ toUV n q = p := by
    change p ∈ firstStripSourceDomain n Λ uIn eps at hp
    rw [first_strip_source_eq_image (by omega : 1 ≤ n) hΛ] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    exact ⟨q,⟨hq.1.1,hq.1.2.1⟩,hq.1.2.2.1,hq.2,rfl⟩
  have ha0 : 0 < b0c n^2 := sq_pos_of_pos (b0Par_c_pos n hn)
  have hexp : 1+alphaC (b0c n)/b0c n^2 = b0c n^2+2 := by
    rw [alphaC,mul_div_cancel_left₀ _ ha0.ne']
    ring
  have hreg : B0.regionII n Λ uIn = CriticalCollapse.regionII (b0c n) Λ uIn := by
    simp only [B0.regionII,CriticalCollapse.regionII,b0vC,b0K,b0z,zC,hexp,neg_mul]
  have hsplit (q : ℝ × ℝ) (hq : q.1 ∈ Icc uIn (uEps eps))
      (hlo : vCurveEps (b0c n) Λ eps q.1 ≤ q.2)
      (hhi : q.2 ≤ vCurveEps (b0c n) Λ eps (uEps eps)) :=
    HI eps uIn q.1 q.2 he heE (hcut.trans hUI') hq hlo hhi
  have hSub : D ⊆ A := by
    intro p hp
    obtain ⟨q,hq,hlo,hhi,rfl⟩ := hRaw p hp
    have hs := hsplit q hq hlo hhi
    refine ⟨q,?_,rfl⟩
    rcases hs.1 with hpI | hpII
    · exact bgSource_regionI_subset hn hΛ uIn (hs.2 hpI)
    · exact bgSource_regionII_subset hn hΛ uIn huS (hreg.symm ▸ hpII)
  have hSolA := bgSource_common_chart_solution hn hΛ uIn huS 3 (by norm_num)
  intro p hp
  have hdr := (hSolA.2.2.2.1.differentiableOn (by norm_num)) p (hSub hp)
  rw [Model2.partialV_subset hSub hD hp hdr,Model2.partialU_subset hSub hD hp hdr]
  obtain ⟨q,hq,hlo,hhi,rfl⟩ := hRaw p hp
  have hu0 := hq.2.trans_lt hEnd
  have hv0 := hhi.trans_lt (vCurveEps_neg (b0c n) Λ eps (uEps eps) hΛ hce hEnd)
  have hw : 0 < |q.1| := abs_pos.mpr hu0.ne
  have hq1 : |q.1| ≤ 1 := by
    rw [abs_of_neg hu0]
    rw [abs_of_neg hu.2] at hcut
    linarith only [hcut,hUI',hUI1,hq.1]
  have hs := hsplit q hq hlo hhi
  rcases hs.1 with hpI | hpII
  · have hpK := hs.2 hpI
    obtain ⟨hR,hRu⟩ := HR uIn hu.2 (hcut.trans hUR') q hpK
    have hPos := (HP uIn hu.2 (hcut.trans hUP') q hpK).1
    have hSolRaw := (bgSource_solution hn hΛ uIn huS).1 2 le_rfl
    obtain ⟨hU,hV⟩ := bgCommon_regionI_pullback_partials hn hΛ uIn huS
      (hcut.trans hU9') (hSolRaw.2.2.2.1.of_le (by norm_num)) q hpK
    have hchart : B0.b0vOfV n (B0.b0Vchart n q.2) = q.2 :=
      (background_power_chart 2 hn).leftInvOn hv0
    have hrEq : r (toUV n q) = bgSourceRadius hn hΛ uIn q := by
      change bgSourceRadius hn hΛ uIn (q.1,B0.b0vOfV n (B0.b0Vchart n q.2)) = _
      rw [hchart,Prod.mk.eta]
    have hc : b0c n^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := by
      rw [b0Par_c_sq n hn]
      field_simp
    have hWidth := (HK hc he he16 ⟨by simpa only [abs_of_neg hu0, neg_neg] using neg_le_neg hq1,hq.2⟩).2
    let m := 2*(n:ℝ)
    have hm : 0 < m := by dsimp [m]; positivity
    have hW := Real.rpow_le_rpow (by positivity : 0 ≤ |vCurveEps (b0c n) Λ eps q.1|^(1/m))
      hWidth hm.le
    rw [← Real.rpow_mul (abs_nonneg _),one_div_mul_cancel hm.ne',Real.rpow_one,
      Real.mul_rpow hK.le (by positivity),← Real.rpow_mul hw.le,
      div_mul_cancel₀ _ hm.ne'] at hW
    have hrawWidth : |q.2| ≤ K^m*|q.1|^(b0c n^2+2) := by
      apply le_trans _ hW
      rw [abs_of_neg hv0,abs_of_neg (hlo.trans_lt hv0)]
      exact neg_le_neg hlo
    have hPow : |q.1|^3 ≤ |q.1|^(b0c n^2+2) := by
      rw [← Real.rpow_natCast]
      have hA := (b0Par_c_sq_mem n hn).1.2
      exact Real.rpow_le_rpow_of_exponent_ge hw hq1 (by push_cast; linarith only [hA])
    have hEq : r (toUV n q)-|q.1|/2 =
        (bgSourceRadius hn hΛ uIn q-(q.2-q.1)/2)+q.2/2 := by
      rw [hrEq,abs_of_neg hu0]
      ring
    change partialU A r (toUV n q) = _ at hU
    change partialV A r (toUV n q) = _ at hV
    refine ⟨?_,?_,?_⟩
    · rw [hV]
      have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      exact mul_pos (mul_pos (mul_pos (by norm_num) hnR)
        (Real.rpow_pos_of_pos (abs_pos.mpr (b0Vchart_neg (n := n) hv0).ne) _))
        (lt_of_lt_of_le (by norm_num) hPos)
    · change |r (toUV n q)-|q.1|/2| ≤ C*|q.1|^(b0c n^2+2)
      rw [hEq]
      have hSum := abs_add_le (bgSourceRadius hn hΛ uIn q-(q.2-q.1)/2) (q.2/2)
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hSum
      exact hSum.trans (by
        have h1 := hR.trans (mul_le_mul_of_nonneg_left hPow hCR.le)
        have h2 := div_le_div_of_nonneg_right hrawWidth (by norm_num : (0:ℝ) ≤ 2)
        dsimp only [C,m] at *
        nlinarith only [h1,h2,mul_nonneg hBG.le (Real.rpow_nonneg hw.le (b0c n^2+2))])
    · rw [hU]
      exact hRu.trans (mul_le_mul_of_nonneg_right hCR' (by positivity))
  · have hpOut : toUV n q ∈ toUV n '' B0.regionII n Λ uIn :=
      ⟨q,hreg.symm ▸ hpII,rfl⟩
    have hrEq := (bgCommon_regionII_eq hn hΛ uIn huS).2.1 hpOut
    have huEq := (bgCommon_regionII_partials hn hΛ uIn huS (toUV n q) hpOut).1
    have hPos := (bgCommon_regionII_W_bound hn hΛ uIn huS (toUV n q) hpOut).1
    obtain ⟨_,_,_,_,_,_,_,_,hR,hRu,_⟩ :=
      (bgSource_spec hn hΛ uIn huS).2.1.2.2.2.2.2.1 (toUV n q) hpOut
    change r (toUV n q) = _ at hrEq
    change partialU A r (toUV n q) = _ at huEq
    refine ⟨hPos,?_,?_⟩
    · change |r (toUV n q)-|q.1|/2| ≤ C*|q.1|^(b0c n^2+2)
      rw [hrEq]
      have hR' : |bgSourceOutgoingRadius hn hΛ uIn (toUV n q)-|q.1|/2| ≤
          bgSourceCoefficient hn hΛ*|q.1|^(b0c n^2+2) := by
        simpa only [B0.toUV,abs_of_neg hu0] using hR
      exact hR'.trans (mul_le_mul_of_nonneg_right hBG' (Real.rpow_nonneg hw.le _))
    · rw [huEq]
      exact hRu.trans (mul_le_mul_of_nonneg_right hBG' (by positivity))

end CriticalCollapse.RrChainE
