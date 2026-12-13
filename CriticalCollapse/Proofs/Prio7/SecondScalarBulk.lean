module

public import CriticalCollapse.Proofs.Ria279.C2TransportSource

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull Ria279

/-- R63B-4 K5a–K5b (RR-63B-STEPS §5.2). The already controlled
commuted-wave numerator first bounds the incoming derivative of the
radius-weighted second jet. After incoming transport bounds the jet
itself, the same numerator controls the mixed third derivative. -/
theorem r63b4_secondScalarBulk {G : Set (ℝ × ℝ)} {r f F : ℝ × ℝ → ℝ}
    (hG : UniqueDiffOn ℝ G) (hr : ContDiffOn ℝ 3 r G) (hf : ContDiffOn ℝ 3 f G)
    (he : EqOn (fun q => 2*r q*partialU G (partialV G f) q)
      (fun q => F q-partialU G r q*partialV G f q-partialV G r q*partialU G f q) G)
    {p : ℝ × ℝ} (hp : p ∈ G) (hcl : p ∈ closure (interior G))
    (hR : 0 < r p) {C T : ℝ} (hC : 0 ≤ C) (hru : |partialU G r p| ≤ 3/4) :
    let N := partialV G F p-3*partialV G r p*partialU G (partialV G f) p-
      partialU G (partialV G r) p*partialV G f p-
      partialV G (partialV G r) p*partialU G f p
    |N| ≤ C*r p*T →
    |partialU G (fun q => Real.sqrt (r q)*partialV G (partialV G f) q) p| ≤
        (C/2)*Real.sqrt (r p)*T ∧
      (∀ A ≥ 0, 0 ≤ T → |partialV G (partialV G f) p| ≤ A*r p*T →
        |partialU G (partialV G (partialV G f)) p| ≤ (C+A)*T) := by
  intro N hN
  have hr1 : ContDiffOn ℝ 1 r G := hr.of_le (by norm_num)
  have hru1 : ContDiffOn ℝ 1 (partialU G r) G :=
    (contDiffOn_partialU (n := 2) hr hG).of_le (by norm_num)
  have hrv1 : ContDiffOn ℝ 1 (partialV G r) G :=
    (contDiffOn_partialV (n := 2) hr hG).of_le (by norm_num)
  have hfu1 : ContDiffOn ℝ 1 (partialU G f) G :=
    (contDiffOn_partialU (n := 2) hf hG).of_le (by norm_num)
  have hfv2 := contDiffOn_partialV (n := 2) hf hG
  have hfv1 : ContDiffOn ℝ 1 (partialV G f) G := hfv2.of_le (by norm_num)
  have hfuv1 := contDiffOn_partialU (n := 1) hfv2 hG
  have h2r : ContDiffOn ℝ 1 (fun q => 2*r q) G := contDiffOn_const.mul hr1
  have hReg : ContDiffOn ℝ 1 (fun q => 2*r q*partialU G (partialV G f) q+
        partialU G r q*partialV G f q+partialV G r q*partialU G f q) G := by
    simpa only [Pi.add_def,Pi.mul_def] using
      ((h2r.mul hfuv1).add (hru1.mul hfv1)).add (hrv1.mul hfu1)
  have hF1 : ContDiffOn ℝ 1 F G := hReg.congr (fun q hq => by linarith only [he hq])
  have hF := hF1.differentiableOn one_ne_zero p hp
  have hDiff := c2phiMain_secondTransport hG hr hf he hp hcl hR hF
  change partialU G (fun q => Real.sqrt (r q)*partialV G (partialV G f) q) p =
    N/(2*Real.sqrt (r p)) at hDiff
  constructor
  · rw [hDiff,abs_div,abs_of_pos (by positivity : 0 < 2*Real.sqrt (r p))]
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.sqrt (r p))).2
    refine hN.trans_eq ?_
    linear_combination -(C*T)*(Real.sq_sqrt hR.le)
  · intro A hA hT hAjet
    have hcomm := c2phiMain_commutedWave hG hr hf he hp hcl hF
    exact c2phiMain_third_of_second hR hT hC hA hru hN hAjet (by
      dsimp only [N]
      linarith only [hcomm])

end CriticalCollapse.Prio7
