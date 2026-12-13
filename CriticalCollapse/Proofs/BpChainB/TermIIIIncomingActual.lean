module

public import CriticalCollapse.Proofs.BpChainB.SourceConeWeights
public import CriticalCollapse.Proofs.BpChainB.TermIIIConeIntegrals

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-b#terms,: the four actual
source incoming integrals, with lambda, height, M1 and sqrt(L) substituted.
Every numerical coefficient is exact, prior to the final upward roundings. -/
theorem termIII_actual_incoming_integrals {p : ℕ} {u0 u z L A S Q lam : ℝ}
    {w gamma x q : ℝ → ℝ}
    (hu : u ∈ Ico u0 0) (hz : 0 ≤ z) (hL : 0 < L) (hA : 0 ≤ A)
    (hwc : ContinuousOn w (Icc u0 u)) (hgc : ContinuousOn gamma (Icc u0 u))
    (hxc : ContinuousOn x (Icc u0 u))
    (hw : ∀ t ∈ Icc u0 u, 0 ≤ w t ∧ w t ≤ 1)
    (hg : ∀ t ∈ Icc u0 u, 0 ≤ gamma t)
    (hq : ∀ t ∈ Icc u0 u, 0 ≤ q t ∧ q t ≤ Q)
    (hF1 : ∀ t ∈ Icc u0 u, w t*gamma t ≤ 2*A)
    (hF3 : ∀ t ∈ Icc u0 u, w t ≤ t^2/|u0|^2)
    (hF7 : ∀ t ∈ Icc u0 u, w t*(x t)^2 ≤ (512*A/L^2)*|t|⁻¹*S^2)
    (hP2 : ∀ t ∈ Icc u0 u,
      lam^2*z^(2*p+1/2 : ℝ) ≤ (w t)^2*|t| *q t*gamma t)
    (hF4 : (∫ t in u0..u, t^2*gamma t) = (16/L)*S) :
    (∫ t in u0..u, |t|⁻¹*
      (2*M1 L*|lam| *z^(p+2)*gamma t*(w t)^2*x t)^2) ≤
      32768000000*L*A^3/|u0| *lam^2*z^(2*p+4)*S^2 ∧
    (∫ t in u0..u, |t|⁻¹*(400*lam^2*z^(2*p+2)*gamma t*w t)^2) ≤
      1280000*A^3*|u0| *Q*lam^2*z^(2*p+7/2 : ℝ) ∧
    (∫ t in u0..u, |t|⁻¹*
      (4200*Real.sqrt L*|lam| *z^(p+1)*w t*(|t| *gamma t)^(3/2 : ℝ))^2) ≤
      1128960000*A^2*lam^2*z^(2*p+2)*S ∧
    (∫ t in u0..u, |t|⁻¹*(200*lam^2*z^(2*p+1)*|t| *gamma t)^2) ≤
      2560000*A^2*Q/L*lam^2*z^(2*p+3/2 : ℝ)*S := by
  obtain ⟨hlin1,hlin3⟩ := source_linear_height_factors (p := p) (z := z) (lam := lam) hL.le
  obtain ⟨hquad2,hquad4⟩ := source_quadratic_height_factors (p := p) (lam := lam) hz
  have hbase (F : ℝ) (hF : 0 ≤ F) := termIII_incoming_cone_integrals
    (m := M1 L*|lam| *z^(p+2)) (n := 2100*Real.sqrt L*|lam| *z^(p+1))
    (N := lam^2*z^(2*p+1/2 : ℝ)) hu hL hA hF hwc hgc hxc hw hg hq hF1 hF3 hF7 hP2 hF4
  have h2 := hbase (lam^2*z^(2*p+7/2 : ℝ)) (by positivity)
  have h4 := hbase (lam^2*z^(2*p+3/2 : ℝ)) (by positivity)
  have h1eq : (∫ t in u0..u, |t|⁻¹*
      (2*M1 L*|lam| *z^(p+2)*gamma t*(w t)^2*x t)^2) =
      ∫ t in u0..u, |t|⁻¹*(2*(M1 L*|lam| *z^(p+2))*gamma t*(w t)^2*x t)^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    ring
  have h3eq : (∫ t in u0..u, |t|⁻¹*
      (4200*Real.sqrt L*|lam| *z^(p+1)*w t*(|t| *gamma t)^(3/2 : ℝ))^2) =
      ∫ t in u0..u, |t|⁻¹*
        (2*(2100*Real.sqrt L*|lam| *z^(p+1))*w t*(|t| *gamma t)^(3/2 : ℝ))^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [h1eq]
    convert h2.1 using 1
    rw [hlin1]
    field_simp
    <;> ring
  · have heq : (∫ t in u0..u, |t|⁻¹*(400*lam^2*z^(2*p+2)*gamma t*w t)^2) =
        ∫ t in u0..u, 160000*(lam^2*z^(2*p+1/2 : ℝ))*
          (lam^2*z^(2*p+7/2 : ℝ))/|t| *(gamma t)^2*(w t)^2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      have hpw : (z^(2*p+2))^2 = z^(4*p+4) := by rw [← pow_mul]; congr 1; omega
      rw [show 160000*(lam^2*z^(2*p+1/2 : ℝ))*(lam^2*z^(2*p+7/2 : ℝ)) =
        160000*((lam^2*z^(2*p+1/2 : ℝ))*(lam^2*z^(2*p+7/2 : ℝ))) by ring,hquad2]
      simp only [mul_pow,hpw]
      ring
    rw [heq]
    convert h2.2.1 using 1 <;> ring
  · rw [h3eq]
    convert h2.2.2.1 using 1
    rw [hlin3]
    field_simp
    <;> ring
  · have heq : (∫ t in u0..u, |t|⁻¹*(200*lam^2*z^(2*p+1)*|t| *gamma t)^2) =
        ∫ t in u0..u, 40000*(lam^2*z^(2*p+1/2 : ℝ))*
          (lam^2*z^(2*p+3/2 : ℝ))*|t| *(gamma t)^2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Icc u0 u := by simpa only [uIcc_of_le hu.1] using ht
      have hr : 0 < |t| := abs_pos.mpr (ht'.2.trans_lt hu.2).ne
      dsimp only
      have hpw : (z^(2*p+1))^2 = z^(4*p+2) := by rw [← pow_mul]; congr 1; omega
      rw [show 40000*(lam^2*z^(2*p+1/2 : ℝ))*(lam^2*z^(2*p+3/2 : ℝ)) =
        40000*((lam^2*z^(2*p+1/2 : ℝ))*(lam^2*z^(2*p+3/2 : ℝ))) by ring,hquad4]
      simp only [mul_pow,hpw]
      field_simp
      <;> ring
    rw [heq]
    convert h4.2.2.2 using 1 <;> ring

end CriticalCollapse.BpChainB
