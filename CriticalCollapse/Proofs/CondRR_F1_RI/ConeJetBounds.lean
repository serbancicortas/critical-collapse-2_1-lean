module

public import CriticalCollapse.Proofs.CondRR_F1_RI.ConeRadius
public import CriticalCollapse.Proofs.RrChainA.FirstRadiusMajorants

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory GammaCe DoubleNull RrChainA

set_option autoImplicit false

/-- The refined anomaly controls the third radius jet on the open cone.
Integrating this bound near the centre restores the radius-gap factor in
the second jet. -/
theorem rrF1RI_coneJetBounds {a z eps Λ x C A M : ℝ}
    (D : NonCollapsingSolutionData a z eps Λ) (hz : z < 0)
    (he : 0 < eps) (he₁ : eps ≤ 1) (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hZero : partialV D.domain (partialV D.domain D.radius) (a,a) = 0) :
    let B := partialV D.domain
    let h₁ := fun v => eps*(2-eps)*(B (B D.radius) (a,v)/B D.radius (a,v))
    let h₂ := fun v => eps*(2-eps)*(B (B (B D.radius)) (a,v)/B D.radius (a,v)-
      (B (B D.radius) (a,v)/B D.radius (a,v))^2)
    (∀ v ∈ Ioc a z, B D.radius (a,v) ≤ A ∧
      |h₁ v| ≤ C*eps*|a|^(x+2)*|v|^(-x-1) ∧
      |h₂ v| ≤ C*eps*|a|^(x+2)*|v|^(-x-2) ∧ |h₁ v| ≤ M*eps/|v|) →
    ∀ v ∈ Ioc a z,
      |B (B D.radius) (a,v)| ≤ (2*A*C+8*A*C*(1+M))*(v-a)*(|a|/|v|)^(x+1) ∧
      |B (B (B D.radius)) (a,v)| ≤ A*C*(1+M)*(|a|/|v|)^(x+2) := by
  intro B h₁ h₂ H
  let K := A*C*(1+M)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ha := D.hab.trans hz
  have hAbs := abs_pos.mpr ha.ne
  have hk : 0 < eps*(2-eps) := mul_pos he (by linarith only [he₁])
  have hke : eps ≤ eps*(2-eps) := by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr he₁)]
  have hJet (v : ℝ) (hv : v ∈ Ioc a z) :
      |B (B D.radius) (a,v)| ≤ A*C*|a| *(|a|/|v|)^(x+1) ∧
      |B (B (B D.radius)) (a,v)| ≤ K*(|a|/|v|)^(x+2) := by
    have hV := abs_pos.mpr (hv.2.trans_lt hz).ne
    let X := |a|/|v|
    have hX : 0 < X := div_pos hAbs hV
    obtain ⟨hr,h1,h2,h1c⟩ := H v hv
    let r₁ := B D.radius (a,v)
    let r₂ := B (B D.radius) (a,v)
    let r₃ := B (B (B D.radius)) (a,v)
    have hr₁ : 0 < r₁ := D.dRadius_pos v ⟨hv.1.le,hv.2⟩
    have hR (w : ℝ) (x : ℝ) (hw : 0 ≤ w) (h : |eps*(2-eps)*x| ≤ eps*w) : |x| ≤ w := by
      rw [abs_mul,abs_of_pos hk] at h
      exact le_of_mul_le_mul_left (h.trans (mul_le_mul_of_nonneg_right hke hw)) hk
    have hW₁ : |a|^(x+2)*|v|^(-x-1) = |a| *X^(x+1) := by
      dsimp only [X]
      rw [show -x-1 = -(x+1) by ring,Real.div_rpow hAbs.le hV.le,
        Real.rpow_neg hV.le,show x+2 = (x+1)+1 by ring,Real.rpow_add_one hAbs.ne']
      ring
    have hW₂ : |a|^(x+2)*|v|^(-x-2) = X^(x+2) := by
      dsimp only [X]
      rw [show -x-2 = -(x+2) by ring,Real.div_rpow hAbs.le hV.le,Real.rpow_neg hV.le]
      ring
    have hm₁ : |r₂/r₁| ≤ C*|a| *X^(x+1) := by
      apply hR _ _ (by positivity)
      change |h₁ v| ≤ _
      exact h1.trans_eq (by
        rw [mul_assoc (C*eps),hW₁]
        ring)
    have hm₁' : |r₂/r₁| ≤ M/|v| := by
      apply hR _ _ (by positivity)
      change |h₁ v| ≤ _
      exact h1c.trans_eq (by ring)
    have hm₂ : |r₃/r₁-(r₂/r₁)^2| ≤ C*X^(x+2) := by
      apply hR _ _ (by positivity)
      change |h₂ v| ≤ _
      rw [← hW₂]
      exact h2.trans_eq (by ring)
    have hsq : |(r₂/r₁)^2| ≤ C*M*X^(x+2) := by
      rw [abs_pow,pow_two,show x+2=(x+1)+1 by ring,Real.rpow_add_one hX.ne']
      calc
        _ ≤ (C*|a| *X^(x+1))*(M/|v|) := mul_le_mul hm₁ hm₁' (abs_nonneg _) (by positivity)
        _ = _ := by dsimp only [X]; ring
    have hm₃ : |r₃/r₁| ≤ C*(1+M)*X^(x+2) := by
      have ht := abs_add_le (r₃/r₁-(r₂/r₁)^2) ((r₂/r₁)^2)
      rw [sub_add_cancel] at ht
      exact ht.trans ((add_le_add hm₂ hsq).trans_eq (by ring))
    have absRadius (f : ℝ) : |f| = r₁*|f/r₁| := by
      rw [abs_div,abs_of_pos hr₁]
      field_simp
    change |r₂| ≤ _ ∧ |r₃| ≤ _
    rw [absRadius r₂,absRadius r₃]
    exact ⟨(mul_le_mul hr hm₁ (abs_nonneg _) hA).trans_eq (by ring),
      (mul_le_mul hr hm₃ (abs_nonneg _) hA).trans_eq (by dsimp [K]; ring)⟩
  intro v hv
  refine ⟨?_,(hJet v hv).2⟩
  rw [show 8*A*C*(1+M) = 8*K by dsimp only [K]; ring]
  change B (B D.radius) (a,a) = 0 at hZero
  have hv0 := hv.2.trans_lt hz
  have hV := abs_pos.mpr hv0.ne
  have hX₁ : 1 ≤ |a|/|v| := (one_le_div hV).2 (by
    rw [abs_of_neg hv0,abs_of_neg ha]
    exact neg_le_neg hv.1.le)
  have hCoef : 0 ≤ 2*A*C+8*K := by positivity
  by_cases hNear : |a|/2 ≤ |v|
  · have hDiff := contDiffOn_partialV (n := 1)
      (contDiffOn_partialV (n := 2) (D.solution.2.2.2.1.of_le
        (by norm_num : (3 : WithTop ℕ∞) ≤ 4)) D.solution.2.1) D.solution.2.1
    have hDeriv (s : ℝ) (hs : s ∈ Icc a v) :
        HasDerivWithinAt (fun t => B (B D.radius) (a,t)) (B (B (B D.radius)) (a,s)) (Icc a v) s :=
      (trace_hasDerivWithinAt D.cone
        (hDiff.differentiableOn one_ne_zero _ (D.cone s ⟨hs.1,hs.2.trans hv.2⟩))).mono
        (Icc_subset_Icc le_rfl hv.2)
    have hRight (s : ℝ) (hs : s ∈ Ioo a v) : |B (B (B D.radius)) (a,s)| ≤ 8*K := by
      have hsAbs := abs_pos.mpr (hs.2.trans hv0).ne
      have hsTwo : |a|/|s| ≤ 2 := (div_le_iff₀ hsAbs).2 (by
        rw [abs_of_neg (hs.2.trans hv0),abs_of_neg ha]
        rw [abs_of_neg ha,abs_of_neg hv0] at hNear
        linarith only [hNear,hs.2])
      have hsBound := Real.rpow_le_rpow (by positivity) hsTwo (by linarith : 0 ≤ x+2)
      have hEight : (2:ℝ)^(x+2) ≤ 8 := (Real.rpow_le_rpow_of_exponent_le
        (by norm_num) (show x+2 ≤ 3 by linarith)).trans_eq (by norm_num)
      exact ((hJet s ⟨hs.1,hs.2.le.trans hv.2⟩).2.trans
        (mul_le_mul_of_nonneg_left (hsBound.trans hEight) hK)).trans_eq (by ring)
    have hDeriv' (s : ℝ) (hs : s ∈ Ioo a v) :
        HasDerivAt (fun t => B (B D.radius) (a,t)) (B (B (B D.radius)) (a,s)) s :=
      (hDeriv s ⟨hs.1.le,hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hCont : ContinuousOn (fun t => B (B D.radius) (a,t)) (Icc a v) :=
      fun s hs => (hDeriv s hs).continuousWithinAt
    have hh := norm_sub_le_integral_of_norm_deriv_le_of_le hv.1.le hCont
      (fun s hs => (hDeriv' s hs).differentiableAt.differentiableWithinAt)
      (ae_of_all _ (fun s hs => by rw [(hDeriv' s hs).deriv,Real.norm_eq_abs]; exact hRight s hs))
      (intervalIntegrable_const (c := 8*K))
    rw [Real.norm_eq_abs,hZero,sub_zero,intervalIntegral.integral_const,smul_eq_mul] at hh
    calc
      _ ≤ 8*K*(v-a) := hh.trans_eq (by ring)
      _ ≤ (2*A*C+8*K)*(v-a) := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (sub_nonneg.mpr hv.1.le)
      _ ≤ (2*A*C+8*K)*(v-a)*(|a|/|v|)^(x+1) := le_mul_of_one_le_right
        (mul_nonneg hCoef (sub_nonneg.mpr hv.1.le)) (Real.one_le_rpow hX₁ (by linarith only [hx]))
  · have hGap : |a| ≤ 2*(v-a) := by
      rw [abs_of_neg ha]
      rw [abs_of_neg ha,abs_of_neg hv0] at hNear
      linarith only [not_le.mp hNear]
    refine (hJet v hv).1.trans ?_
    calc
      _ ≤ A*C*(2*(v-a))*(|a|/|v|)^(x+1) := by gcongr
      _ = (2*A*C)*(v-a)*(|a|/|v|)^(x+1) := by ring
      _ ≤ (2*A*C+8*K)*(v-a)*(|a|/|v|)^(x+1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (sub_nonneg.mpr hv.1.le)) (by positivity)

end CriticalCollapse.Cond
