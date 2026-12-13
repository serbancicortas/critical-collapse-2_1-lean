module

public import CriticalCollapse.Proofs.RrChainD.FirstStripCorrectedAnomaly
public import CriticalCollapse.Proofs.RrChainB.SourceAnomalyChart

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set DoubleNull GammaCe RrChainA RrChainB RrChainD

/-- RR-F1-T2 (RR-F1-DOWNSTREAM §3.4). The two prescribed outgoing
cones with the same perturbed radius values determine the same
background lapse correction and all its within-cone jets. -/
theorem firstStrip_coneAnomalyJets_congr {t b eps Λ : ℝ}
    (R₁ R₂ : NonCollapsingSolutionData t b eps Λ)
    (hEq : ∀ v ∈ Icc t b, R₁.radiusEps (t,v) = R₂.radiusEps (t,v)) :
    let H := fun (R : NonCollapsingSolutionData t b eps Λ) v =>
      eps*(2-eps)*Real.log (2*partialV R.domain R.radius (t,v))
    let h₁ := fun (R : NonCollapsingSolutionData t b eps Λ) v =>
      eps*(2-eps)*(partialV R.domain (partialV R.domain R.radius) (t,v) /
        partialV R.domain R.radius (t,v))
    let h₂ := fun (R : NonCollapsingSolutionData t b eps Λ) v =>
      eps*(2-eps)*
        (partialV R.domain (partialV R.domain (partialV R.domain R.radius)) (t,v) /
          partialV R.domain R.radius (t,v)-
          (partialV R.domain (partialV R.domain R.radius) (t,v) /
            partialV R.domain R.radius (t,v))^2)
    (∀ k, EqOn (iteratedDerivWithin k (H R₁) (Icc t b))
      (iteratedDerivWithin k (H R₂) (Icc t b)) (Icc t b)) ∧
    EqOn (h₁ R₁) (h₁ R₂) (Icc t b) ∧
    EqOn (h₂ R₁) (h₂ R₂) (Icc t b) ∧
    EqOn (derivWithin (h₂ R₁) (Icc t b)) (derivWithin (h₂ R₂) (Icc t b)) (Icc t b) := by
  intro H h₁ h₂
  have h := rr64b1_coneAnomaly_congr R₁ R₂ hEq
  have hH : EqOn (H R₁) (H R₂) (Icc t b) := fun v hv => (h v hv).1
  have hFirst : EqOn (h₁ R₁) (h₁ R₂) (Icc t b) := fun v hv => (h v hv).2
  have hSecond : EqOn (h₂ R₁) (h₂ R₂) (Icc t b) := by
    intro v hv
    have d₁ := rrF1H_secondDerivative R₁ hv
    have d₂ := rrF1H_secondDerivative R₂ hv
    exact (uniqueDiffOn_Icc R₁.hab v hv).eq_deriv _ d₁
      (d₂.congr_of_mem hFirst hv)
  exact ⟨fun k => iteratedDerivWithin_congr hH, hFirst, hSecond,
    fun _ hv => derivWithin_congr hSecond (hSecond hv)⟩

/-- RR-F1-T2 on the real power chart. Agreement of the prescribed radius
determines the normalized correction chart and both of its one-sided
anomaly jets, including at the seam. -/
theorem firstStrip_powerAnomalyAgreement {t b eps Λ m A : ℝ}
    (R₁ R₂ : NonCollapsingSolutionData t b eps Λ)
    (hm : 0 < m) (hb : b < 0) (hA : A < -|t|^(1/(2*m)))
    (hEq : ∀ v ∈ Icc t b, R₁.radiusEps (t,v) = R₂.radiusEps (t,v)) :
    let P := fun v : ℝ => -|v|^(1/(2*m))
    let v := outgoingPowerInverse m
    let E := fun (R : NonCollapsingSolutionData t b eps Λ) W =>
      let H := fun x => eps*(2-eps)*Real.log (2*partialV R.domain R.radius (t,x))
      if P t < W then H (v W) else H (v (P t))
    EqOn (E R₁) (E R₂) (Icc A (P b)) ∧
    EqOn (renormalizedV (E R₁) (P b)) (renormalizedV (E R₂) (P b)) (Icc A (P b)) ∧
    ∀ k, (EqOn (iteratedDerivWithin k (E R₁) (Icc A (P t)))
      (iteratedDerivWithin k (E R₂) (Icc A (P t))) (Icc A (P t))) ∧
      (EqOn (iteratedDerivWithin k (E R₁) (Icc (P t) (P b)))
      (iteratedDerivWithin k (E R₂) (Icc (P t) (P b))) (Icc (P t) (P b))) := by
  intro P v E
  have ht := R₁.hab.trans hb
  have htP : P t < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _)
  have hbP : P b < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _)
  have htb : P t < P b := by
    apply neg_lt_neg
    rw [abs_of_neg ht, abs_of_neg hb]
    exact Real.rpow_lt_rpow (neg_nonneg.mpr hb.le) (neg_lt_neg R₁.hab) (by positivity)
  have hvt : v (P t) = t := rrF1ChDef_powerInverse_left hm ht
  have hvb : v (P b) = b := rrF1ChDef_powerInverse_left hm hb
  have hMono := (rrF1ChDef_powerInverseGeometry hm).2.monotoneOn
  have h := rr64b1_coneAnomaly_congr R₁ R₂ hEq
  have hE : EqOn (E R₁) (E R₂) (Icc A (P b)) := by
    intro W hW
    dsimp only [E]
    split
    next hWright =>
      have hWneg := hW.2.trans_lt hbP
      have hlo := hMono htP hWneg hWright.le
      have hhi := hMono hWneg hbP hW.2
      change v (P t) ≤ v W at hlo
      change v W ≤ v (P b) at hhi
      rw [hvt] at hlo
      rw [hvb] at hhi
      exact (h (v W) ⟨hlo,hhi⟩).1
    next _ =>
      rw [hvt]
      exact (h t ⟨le_rfl,R₁.hab.le⟩).1
  refine ⟨hE,?_,?_⟩
  · intro W hW
    unfold renormalizedV
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge hW.2]
    exact fun x hx => congrArg Real.exp (hE ⟨hW.1.trans hx.1,hx.2⟩)
  · intro k
    exact ⟨iteratedDerivWithin_congr (hE.mono (Icc_subset_Icc le_rfl htb.le)),
      iteratedDerivWithin_congr (hE.mono (Icc_subset_Icc hA.le le_rfl))⟩

end CriticalCollapse.EpsChainB
