module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground

public import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification
public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.Cond

open Set MiscBGB Elem Gt36 NCData Ri211

/-- Graph node O2-D2 (RR-63D-64C1 §3.4): the absolute lower outgoing
radius bound on the actual standing background, across the Region I/II
seam. In Region I the outgoing scale dominates by the enlarged-region
inequality. In Region II the bound is a row of the full physical
background theorem. -/
private theorem firstStrip_commonOutgoingLower {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hΛ ∧
    ∃ E > 0, E ≤ 1 / 16 ∧ ∃ L > 0, ∀ ε uIn : ℝ,
      0 < ε → ε ≤ E → uIn ∈ Ico (-U) 0 →
      ∀ u v : ℝ, u ∈ Icc uIn (Elem.uEps ε) →
        vCurveEps (b0c n) Λ ε u ≤ v →
        v ≤ vCurveEps (b0c n) Λ ε (Elem.uEps ε) →
        let D := B0.toUV n '' B0.b0D uIn
        let r := bgCommonRadius hn hΛ uIn
        let p : ℝ × ℝ := (u, B0.b0Vchart n v)
        L * (|u| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV D r p := by
  obtain ⟨_, _, UI, hUI, hUI1, hUIS, hI⟩ := bgSource_regionI_bounds hn hΛ
  obtain ⟨US, hUS, _, E, hE, hE1, hsplit⟩ :=
    iifBg_firstStrip_source_split hn (b0Par_c_sq n hn) hΛ
  let U := min UI (min US (u9SourceCutoff hn hΛ))
  have hU : 0 < U := lt_min hUI (lt_min hUS (u9SourceCutoff_spec hn hΛ).1)
  have hUI' : U ≤ UI := min_le_left _ _
  have hUS' : U ≤ US := (min_le_right _ _).trans (min_le_left _ _)
  have hU9 : U ≤ u9SourceCutoff hn hΛ := (min_le_right _ _).trans (min_le_right _ _)
  let K := (4 : ℝ) ^ (zC (b0c n) - 1) * |Λ| ^ (1 / b0c n ^ 2)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let C := bgSourceCoefficient hn hΛ
  have hC : 0 < C := bgSourceCoefficient_pos hn hΛ
  let L := min (n / (2 * (K⁻¹ + 1))) C⁻¹
  have hL : 0 < L := lt_min (by positivity) (inv_pos.mpr hC)
  have hU1 : U ≤ 1 := hUI'.trans hUI1
  have hSource : U ≤ bgSourceCutoff hn hΛ := hUI'.trans hUIS
  refine ⟨U, hU, hU1, hSource, E, hE, hE1, L, hL, ?_⟩
  intro ε uIn hε hεE huIn u v hu hvlo hvhi D r p
  have hcut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨by linarith only [huIn.1, hSource], huIn.2⟩
  have hs := hsplit ε uIn u v hε hεE (hcut.trans hUS') hu hvlo hvhi
  rcases hs.1 with hpI | hpII
  · have hRaw := hs.2 hpI
    have hv : v < 0 := (bgSource_regionI_subset hn hΛ uIn hRaw).2.2
    let y := |B0.b0Vchart n v|
    let X := |u| ^ (b0c n ^ 2 + 2)
    let Y := y ^ (2 * (n : ℝ) - 1)
    have hv1 : |v| ≤ 1 := by
      rw [abs_of_neg hv]
      have hh : u ≤ v := hpI.2.2.1
      linarith only [hh, hu.1, huIn.1, hU1]
    have hy : 0 < y := abs_pos.mpr (B0.b0Vchart_neg hv).ne
    have hy1 : y ≤ 1 := by
      change |- |v| ^ (1 / (2 * (n : ℝ)))| ≤ 1
      rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_one (abs_nonneg _) hv1 (by positivity)
    have hpow : |v| = Y * y := by
      rw [← (background_chart_nat_weights hn hv).1, ← Real.rpow_natCast,
        Nat.cast_mul, Nat.cast_ofNat]
      change y ^ (2 * (n : ℝ)) = y ^ (2 * (n : ℝ) - 1) * y
      calc
        _ = y ^ ((2 * (n : ℝ) - 1) + 1) := by ring_nf
        _ = _ := by rw [Real.rpow_add hy, Real.rpow_one]
    have hXY : X ≤ K⁻¹ * Y := by
      have hRaw' : K * X ≤ |v| := by
        rw [abs_of_neg hv]
        have hh := hRaw.2.2.2
        change v ≤ -(K * X) at hh
        linarith only [hh]
      calc
        X = K⁻¹ * (K * X) := by field_simp
        _ ≤ K⁻¹ * (Y * y) := by rw [← hpow]; gcongr
        _ ≤ K⁻¹ * Y := by
          gcongr
          exact mul_le_of_le_one_right (Real.rpow_nonneg hy.le _) hy1
    have hsol := (bgSource_solution hn hΛ uIn huS).1 2 le_rfl
    have hJet := (bgCommon_regionI_pullback_partials hn hΛ uIn huS
      (hcut.trans hU9) (hsol.2.2.2.1.of_le (by norm_num)) (u,v) hRaw).2
    change partialV D r p = (2 * (n : ℝ) * Y) *
      partialV (regionK (b0c n ^ 2) K uIn) (bgSourceRadius hn hΛ uIn) (u,v) at hJet
    have hrv := (hI uIn huIn.2 (hcut.trans hUI') (u,v) hRaw).1
    change L * (X + Y) ≤ partialV D r p
    rw [hJet]
    calc
      L * (X + Y) ≤ (n / (2 * (K⁻¹ + 1))) * ((K⁻¹ + 1) * Y) := by
        apply mul_le_mul (min_le_left _ _) _ (by positivity) (by positivity)
        linarith only [hXY]
      _ = (2 * (n : ℝ) * Y) * (1 / 4) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrv (by positivity)
  · have hc : 0 < b0c n ^ 2 := sq_pos_of_pos (b0Par_c_pos n hn)
    have hexp : 1 + alphaC (b0c n) / b0c n ^ 2 = b0c n ^ 2 + 2 := by
      rw [alphaC, mul_div_cancel_left₀ _ hc.ne']
      ring
    have hreg : B0.regionII n Λ uIn = CriticalCollapse.regionII (b0c n) Λ uIn := by
      simp only [B0.regionII, CriticalCollapse.regionII, Elem.b0vC, Elem.b0K, Elem.b0z,
        zC, hexp, neg_mul]
    have hp : p ∈ B0.toUV n '' B0.regionII n Λ uIn :=
      ⟨(u,v), by rwa [hreg], rfl⟩
    rw [(bgCommon_regionII_partials hn hΛ uIn huS p hp).2.1]
    have hh := (bgSource_spec hn hΛ uIn huS).2.1.2.2.2.2.2.1 p hp
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))).trans hh.2.2.1

open B0 B0x287 O2Chain

/-- Proposition 6.4 (L.2607–2612). The standing Sections 3–5 background
supplies the physical coefficient bounds of the double-null difference estimate
on the entire perturbed strip, including the part below the background curve. -/
theorem firstStrip_c1BackgroundCoefficients {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ B > 0, ∃ U > 0, ∃ E > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      ∀ ε ∈ Ioo (0 : ℝ) E,
        let D := b0D uIn
        let r := rb ∘ toUV n
        let φ := φb ∘ toUV n
        let γ := Model2.renormLapse D (paperLapse n Ωb) r
        let dv := chartVPartial n (c^2) D r
        ∀ p ∈ RrChainC.firstStrip c Λ uIn ε,
          let W := |p.1|^(c^2+2) + |p.2|^(c^2)
          p ∈ D ∧ 0 < partialV D r p ∧ |p.1| / 3 ≤ r p ∧ r p ≤ |p.1| ∧
          |partialU D r p| ≤ 1 ∧ W/B ≤ dv p ∧ dv p ≤ B*W ∧
          γ p * dv p ≤ B * |p.1|^(c^2) ∧ γ p ≤ B * |p.1|^(c^2) / W ∧
          |partialU D φ p| ≤ B * |p.1|^(-(1 : ℝ)) ∧
          |chartVPartial n (c^2) D φ p| ≤ B *
            (|b0Vchart n p.2|^((n:ℝ)-1) * |p.1|^(-(1/2 : ℝ)) + |p.1|^(c^2+1)) := by
  intro c
  obtain ⟨UI,hUI,_,hUS,EI,hEI,h16,C,hC,HI⟩ := iifBg hn hΛ
  obtain ⟨UL,hUL,_,_,EL,hEL,_,L,hL,HL⟩ := firstStrip_commonOutgoingLower hn hΛ
  obtain ⟨UG,hUG,_,EG,hEG,_,HG⟩ := bgStrip_curve_inclusion hn (b0Par_c_sq n hn) hΛ
  let U := min UI (min UL UG)
  let E := min EI (min EL EG)
  let B := max C L⁻¹
  have hCB : C ≤ B := le_max_left _ _
  have hB := hC.trans_le hCB
  refine ⟨B,hB,U,lt_min hUI (lt_min hUL hUG),E,lt_min hEI (lt_min hEL hEG),?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hSol hCentre ε he D r φ γ dv p hp W
  have cone {A : ℝ} (h : U ≤ A) : uIn ∈ Ico (-A) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have cut {A : ℝ} (h : E ≤ A) : ε ≤ A := he.2.le.trans h
  have huS := cone ((min_le_left _ _).trans hUS)
  have ht : p.1 ∈ Icc uIn (uEps ε) := ⟨hp.1.1,hp.1.2.1⟩
  have huG := cone (A := UG) (by simp [U,min_le_iff])
  have habs : |uIn| ≤ UG := by rw [abs_of_neg hu.2]; linarith only [huG.1]
  have hd : cEps c ε ≠ 0 := mul_ne_zero (sub_pos.mpr
    ((cut (min_le_left _ _)).trans_lt (h16.trans_lt (by norm_num)))).ne' (b0Par_c_pos n hn).ne'
  have hpD : p ∈ D := ⟨hp.1.1,
    (HG ε uIn p.1 he.1 (cut (by simp [E,min_le_iff])) habs ht).2.2.1.trans hp.1.2.2.1,
    hp.2.trans_lt (vCurveEps_neg _ _ _ _ hΛ hd (uEps_neg he.1))⟩
  let A := toUV n '' D
  let q := toUV n p
  let R := bgCommonRadius hn hΛ uIn
  let F := bgCommonScalar hn hΛ uIn
  let O := bgCommonLapse hn hΛ uIn
  let J := 2*(n:ℝ)*|p.2|^(c^2)
  have hJ : 0 < J := by
    have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact mul_pos (mul_pos two_pos hnR) (Real.rpow_pos_of_pos (abs_pos.mpr hpD.2.2.ne) _)
  have hw : |q.2|^(2*(n:ℝ)-1) = |p.2|^(c^2) := background_chart_power_weight hn _
  have hEq := Prio12.rr64A_standingBackgroundNegative hn hΛ huS hV₀ hSol hCentre
  have hr : EqOn r (bgSourceRadius hn hΛ uIn) D := fun z hz => (hEq z hz).2.1
  have hf : EqOn φ (bgSourceScalar hn hΛ uIn) D := fun z hz => (hEq z hz).2.2
  have hInv := (background_power_chart 2 hn).leftInvOn hpD.2.2
  have hRq : R q = r p := by
    change bgSourceRadius hn hΛ uIn (p.1,b0vOfV n (b0Vchart n p.2)) = r p
    rw [hInv]; exact (hr hpD).symm
  have hs := (bgSource_solution hn hΛ uIn huS).1 2 le_rfl
  have hR := bgCommon_pullback_partials hn hΛ uIn huS
    (hs.2.2.2.1.of_le (by norm_num)) p hpD
  have hF := bgCommon_pullback_partials hn hΛ uIn huS
    (hs.2.2.2.2.1.of_le (by norm_num)) p hpD
  change partialU A R q = _ ∧ partialV A R q = 2*(n:ℝ)*|q.2|^(2*(n:ℝ)-1)*_ at hR
  change partialU A F q = _ ∧ partialV A F q = 2*(n:ℝ)*|q.2|^(2*(n:ℝ)-1)*_ at hF
  rw [hw,← Calc.partialU_congr hr hpD,← Calc.partialV_congr hr hpD] at hR
  rw [hw,← Calc.partialU_congr hf hpD,← Calc.partialV_congr hf hpD] at hF
  have hO : O q = J*paperLapse n Ωb p := by
    rw [(hEq p hpD).1]
    change bgCommonLapse hn hΛ uIn q = _
    rw [bgCommon_lapse_eq hn hΛ uIn q (b0Vchart_neg hpD.2.2)]
    change 2*(n:ℝ)*|q.2|^(2*(n:ℝ)-1)*bgSourceLapse hn hΛ uIn
      (p.1,b0vOfV n (b0Vchart n p.2)) = _
    rw [hw,hInv]
  have hγ : bondiGamma A O R q = γ p := by
    unfold bondiGamma
    rw [hO,hR.2]
    exact mul_div_mul_left _ _ hJ.ne'
  have rows := (HI ε uIn he.1 (cut (min_le_left _ _)) (cone (min_le_left _ _))).1
    p.1 p.2 ht hp.1.2.2.1 hp.2
  change |p.1|/3 ≤ R q ∧ R q ≤ |p.1| ∧ |partialU A R q| ≤ 1 ∧
    O q = bondiGamma A O R q * partialV A R q ∧ O q ≤ C * |p.1|^(c^2) ∧
    partialV A R q ≤ C*(|p.1|^(c^2+2) + |q.2|^(2*(n:ℝ)-1)) ∧
    bondiGamma A O R q ≤ C*|p.1|^(c^2)/(|p.1|^(c^2+2) + |q.2|^(2*(n:ℝ)-1)) ∧
    |partialU A F q| ≤ _ ∧ |partialV A F q| ≤ _ at rows
  rw [hRq,hR.1,hR.2,hF.1,hF.2,hγ,hw] at rows
  obtain ⟨rlo,rhi,ru,hlapse,Ωhi,rvhi,γhi,φu,φv⟩ := rows
  rw [neg_div] at φv
  have hlo := HL ε uIn he.1 (cut (by simp [E,min_le_iff])) (cone (by simp [U,min_le_iff]))
    p.1 p.2 ht hp.1.2.2.1 hp.2
  change L*(|p.1|^(c^2+2) + |q.2|^(2*(n:ℝ)-1)) ≤ partialV A R q at hlo
  rw [hR.2,hw] at hlo
  have hW : 0 < W := add_pos_of_pos_of_nonneg
    (Real.rpow_pos_of_pos (abs_pos.mpr (ht.2.trans_lt (uEps_neg he.1)).ne) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hrv := pos_of_mul_pos_right ((mul_pos hL hW).trans_le hlo) hJ.le
  have hdiv : W/B ≤ L*W := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ hB hL).mpr (le_max_right _ _)) hW.le
  refine ⟨hpD,hrv,rlo,rhi,ru,hdiv.trans hlo,rvhi.trans (mul_le_mul_of_nonneg_right hCB hW.le),
    (hlapse.ge.trans Ωhi).trans (mul_le_mul_of_nonneg_right hCB (by positivity)),
    γhi.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCB (by positivity)) hW.le),
    φu.trans (mul_le_mul_of_nonneg_right hCB (by positivity)),
    φv.trans (mul_le_mul_of_nonneg_right hCB (add_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)))⟩

end CriticalCollapse.Cond
