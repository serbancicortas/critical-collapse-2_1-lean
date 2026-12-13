module

public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set Elem NCData Rrx294 RrChainC DoubleNull

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps
(RIIE1-CLOSE E2, matching scalar datum and leading incoming scalar derivative).
Integrating the leading incoming derivative at a fixed outgoing label bounds
the scalar relative to its logarithmic term. The interval stays in the physical
first strip, including its two endpoints. -/
theorem firstStrip_scalarValueFromMatching {c Λ uIn eps C B : ℝ}
    {φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hc : cEps c eps ≠ 0)
    (hβ : 0 < 2-alphaC (cEps c eps)) (hC : 0 ≤ C) :
    let S := firstStrip c Λ uIn eps
    let a := uEps eps
    let ce := cEps c eps
    ContDiffOn ℝ 1 φ S →
    (∀ p ∈ S, abs (partialU S φ p-ce/|p.1|) ≤ C*|p.1|^(1-alphaC ce)) →
    (∀ u ∈ Icc uIn a,
      |φ (u,vCurveEps c Λ eps u)+ce*Real.log (-u)| ≤ B) →
    ∀ p ∈ S,
      |φ p+ce*Real.log (-p.1)| ≤ B+(C/(2-alphaC ce))*|p.1|^(2-alphaC ce) := by
  intro S a ce hφ hDu hTrace p hp
  let β := 2-alphaC ce
  have hβ' : 0 < β := hβ
  let b := inverseEpsilonCurve c Λ eps p.2
  have ha : a < 0 := uEps_neg he
  have hEnd : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps a hΛ hc ha
  have hpv : p.2 < 0 := hp.2.trans_lt hEnd
  have hpu : p.1 < 0 := hp.1.2.1.trans_lt ha
  obtain ⟨hb,hCurve⟩ := rr64bW_inverseCurve hΛ hc hpv
  have hMono := rr64bW_curveStrictMono (c := c) (eps := eps) hΛ hc
  have hpb : p.1 ≤ b := by
    apply (hMono.le_iff_le hpu.le hb.le).mp
    rw [hCurve]
    exact hp.1.2.2.1
  have hba : b ≤ a := by
    apply (hMono.le_iff_le hb.le ha.le).mp
    rw [hCurve]
    exact hp.2
  have hmap : MapsTo (fun t : ℝ => ((t,p.2) : ℝ × ℝ)) (Icc p.1 b) S := by
    intro t ht
    have hta := ht.2.trans hba
    have hCv := hMono.monotoneOn (hta.trans ha.le) hb.le ht.2
    exact ⟨⟨hp.1.1.trans ht.1,hta,hCv.trans_eq hCurve,hpv.le⟩,hp.2⟩
  let f := fun t : ℝ => φ (t,p.2)+ce*Real.log (-t)
  let g := fun t : ℝ => (C/β)*(-t)^β
  have hF (t : ℝ) (ht : t ∈ Icc p.1 b) :
      HasDerivWithinAt f (partialU S φ (t,p.2)-ce/(-t)) (Icc p.1 b) t := by
    have hφt := (hφ.differentiableOn (by norm_num) _ (hmap ht)).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun t : ℝ => (t,p.2)) (1,0) (Icc p.1 b) t :=
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t p.2)).hasDerivWithinAt
    have hTraceDer := hφt.comp_hasDerivWithinAt t hline hmap
    have ht0 := ht.2.trans_lt hb
    have hLog := (((hasDerivAt_id t).neg).log (neg_ne_zero.mpr ht0.ne)).const_mul ce
    convert hTraceDer.add hLog.hasDerivWithinAt using 1
    · rfl
    · change partialU S φ (t,p.2)-ce/(-t) = partialU S φ (t,p.2)+ce*(-1/(-t))
      ring
  have hG (t : ℝ) (ht : t ∈ Icc p.1 b) :
      HasDerivWithinAt g (-(C*(-t)^(β-1))) (Icc p.1 b) t := by
    have ht0 := ht.2.trans_lt hb
    have hh := (((hasDerivAt_id t).neg).rpow_const
      (p := β) (Or.inl (neg_ne_zero.mpr ht0.ne))).const_mul (C/β)
    have hEq : (C/β)*(-1*β*(-t)^(β-1)) = -(C*(-t)^(β-1)) := by
      field_simp [hβ'.ne']
    rw [← hEq]
    exact hh.hasDerivWithinAt
  have hUpper : MonotoneOn (fun t => f t-g t) (Icc p.1 b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun t => partialU S φ (t,p.2)-ce/(-t)-(-(C*(-t)^(β-1))))
      (fun t ht => ((hF t ht).sub (hG t ht)).continuousWithinAt) ?_ ?_
    · intro t ht
      exact ((hF t (interior_subset ht)).sub (hG t (interior_subset ht))).mono interior_subset
    · intro t ht
      have ht : t ∈ Icc p.1 b := interior_subset ht
      have ht0 := ht.2.trans_lt hb
      have h := hDu (t,p.2) (hmap ht)
      rw [abs_of_neg ht0] at h
      have hExp : β-1 = 1-alphaC ce := by dsimp [β]; ring
      rw [hExp]
      linarith only [(abs_le.mp h).1]
  have hLower : MonotoneOn (fun t => -f t-g t) (Icc p.1 b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun t => -(partialU S φ (t,p.2)-ce/(-t))-(-(C*(-t)^(β-1))))
      (fun t ht => ((hF t ht).neg.sub (hG t ht)).continuousWithinAt) ?_ ?_
    · intro t ht
      exact ((hF t (interior_subset ht)).neg.sub (hG t (interior_subset ht))).mono interior_subset
    · intro t ht
      have ht : t ∈ Icc p.1 b := interior_subset ht
      have ht0 := ht.2.trans_lt hb
      have h := hDu (t,p.2) (hmap ht)
      rw [abs_of_neg ht0] at h
      have hExp : β-1 = 1-alphaC ce := by dsimp [β]; ring
      rw [hExp]
      linarith only [(abs_le.mp h).2]
  have hLeft := hUpper ⟨le_rfl,hpb⟩ ⟨hpb,le_rfl⟩ hpb
  have hRight := hLower ⟨le_rfl,hpb⟩ ⟨hpb,le_rfl⟩ hpb
  have hg : 0 ≤ g b :=
    mul_nonneg (div_nonneg hC hβ'.le) (Real.rpow_nonneg (neg_nonneg.mpr hb.le) _)
  have hB : |f b| ≤ B := by
    dsimp [f]
    rw [← hCurve]
    exact hTrace b ⟨hp.1.1.trans hpb,hba⟩
  have hBound : |f p.1| ≤ B+g p.1 := by
    rw [abs_le]
    constructor <;> dsimp only at hLeft hRight <;>
      linarith only [hLeft,hRight,(abs_le.mp hB).1,(abs_le.mp hB).2,hg]
  rw [abs_of_neg hpu]
  exact hBound

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps
(RIIE1-CLOSE E2, RR-64-A matching trace). The perturbed Garfinkle scalar
datum bounds the coefficient of the logarithmic scalar on the entire strip. -/
theorem firstStrip_scalarValueFromCurveData {c Λ uIn eps C B : ℝ}
    {φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hc : cEps c eps ≠ 0)
    (hα : (cEps c eps)^2 < 1) (hIn : -1 ≤ uIn) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    let S := firstStrip c Λ uIn eps
    let a := uEps eps
    let ce := cEps c eps
    ContDiffOn ℝ 1 φ S →
    (∀ p ∈ S, abs (partialU S φ p-ce/|p.1|) ≤ C*|p.1|^(1-alphaC ce)) →
    (∀ u ∈ Icc uIn a,
      let v := vCurveEps c Λ eps u
      u ≤ v ∧
      |φ (u,v)-(-ce*Real.log (-u)-2*ce*Real.log (1/2*(1+Real.sqrt (v/u))))| ≤
        B*|u|^(2-alphaC ce+alphaC ce/(2*ce^2))) →
    ∀ p ∈ S,
      |φ p+ce*Real.log (-p.1)| ≤
        B+2*Real.log 2+(C/(2-alphaC ce))*|p.1|^(2-alphaC ce) := by
  intro S a ce hφ hDu hCurve
  have hβ : 0 < 2-alphaC ce := by
    unfold alphaC
    nlinarith only [mul_pos (sub_pos.mpr hα) (by positivity : 0 < ce^2+2)]
  have hCeAbs : |ce| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    simpa using hα.le
  have hTrace (u : ℝ) (hu : u ∈ Icc uIn a) :
      |φ (u,vCurveEps c Λ eps u)+ce*Real.log (-u)| ≤ B+2*Real.log 2 := by
    let v := vCurveEps c Λ eps u
    let T := 1/2*(1+Real.sqrt (v/u))
    have huNeg := hu.2.trans_lt (uEps_neg he)
    obtain ⟨huv,hTrace⟩ := hCurve u hu
    have hRatio : v/u ≤ 1 := by
      apply (div_le_iff_of_neg huNeg).mpr
      simpa only [one_mul] using huv
    have hSqrt : Real.sqrt (v/u) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hRatio
    have hT₁ : 1/2 ≤ T := by dsimp [T]; linarith only [Real.sqrt_nonneg (v/u)]
    have hT₂ : T ≤ 1 := by dsimp [T]; linarith only [hSqrt]
    have hLog₁ := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) hT₁
    have hLog₂ := (Real.log_le_log ((by norm_num : (0:ℝ) < 1/2).trans_le hT₁) hT₂).trans_eq
      Real.log_one
    have hLog : |Real.log T| ≤ Real.log 2 := by
      rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num,Real.log_inv] at hLog₁
      rw [abs_of_nonpos hLog₂]
      linarith only [hLog₁]
    have hU : |u| ≤ 1 := by
      rw [abs_of_neg huNeg]
      linarith only [hIn,hu.1]
    have hExp : 0 ≤ 2-alphaC ce+alphaC ce/(2*ce^2) :=
      add_nonneg hβ.le (div_nonneg (by unfold alphaC; positivity) (by positivity))
    have hErr : |φ (u,v)-(-ce*Real.log (-u)-2*ce*Real.log T)| ≤ B :=
      hTrace.trans (mul_le_of_le_one_right hB (Real.rpow_le_one (abs_nonneg _) hU hExp))
    change |φ (u,v)+ce*Real.log (-u)| ≤ _
    have hTerm : |2*ce*Real.log T| ≤ 2*Real.log 2 := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have hCe := mul_le_mul hCeAbs hLog (abs_nonneg _) zero_le_one
      nlinarith only [hCe]
    calc
      _ = |(φ (u,v)-(-ce*Real.log (-u)-2*ce*Real.log T))-2*ce*Real.log T| := by
        congr 1
        ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add hErr hTerm)
  exact firstStrip_scalarValueFromMatching hΛ he hc hβ hC hφ hDu hTrace

end CriticalCollapse.EpsChainB
