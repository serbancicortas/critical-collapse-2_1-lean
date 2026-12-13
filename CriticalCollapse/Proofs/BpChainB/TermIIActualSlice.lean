module

public import CriticalCollapse.Proofs.BpChainB.SourceConeWeights
public import CriticalCollapse.Proofs.BpChainB.TermIIWeightedSlice

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-b#terms,: weighted
Cauchy-Schwarz and both cone-density integrations for the actual Term II
slice, with a3 and every lambda/height factor substituted. -/
theorem termII_actual_slice {p : ℕ} {u0 u z L A S Q lam : ℝ}
    {b gamma x q dR phiU : ℝ → ℝ}
    (hu : u ∈ Ico u0 0) (hz : 0 ≤ z) (hL : 0 < L) (hA : 0 ≤ A) (hQ : 0 ≤ Q)
    (hbc : ContinuousOn b (Icc u0 u)) (hgc : ContinuousOn gamma (Icc u0 u))
    (hxc : ContinuousOn x (Icc u0 u)) (hdc : ContinuousOn dR (Icc u0 u))
    (hpc : ContinuousOn phiU (Icc u0 u))
    (hg : ∀ t ∈ Icc u0 u, 0 < gamma t)
    (hq : ∀ t ∈ Icc u0 u, 0 ≤ q t ∧ q t ≤ Q)
    (hF1 : ∀ t ∈ Icc u0 u, Real.exp (-b t)*gamma t ≤ 2*A)
    (hF3 : ∀ t ∈ Icc u0 u, Real.exp (-b t) ≤ t^2/|u0|^2)
    (hF7 : ∀ t ∈ Icc u0 u, Real.exp (-b t)*(x t)^2 ≤ (512*A/L^2)*|t|⁻¹*S^2)
    (hP2 : ∀ t ∈ Icc u0 u, lam^2*z^(2*p+1/2 : ℝ) ≤
      Real.exp (-b t)^2*|t| *q t*gamma t)
    (ha3 : ∀ t ∈ Icc u0 u, |dR t| ≤
      M1 L*|lam| *z^(p+2)*Real.exp (-b t)*x t+200*lam^2*z^(2*p+2))
    (henergy : (∫ t in u0..u, |t| *(gamma t)⁻¹*(phiU t)^2) ≤ 50*L*|u0|^2) :
    (∫ t in u0..u, 2*|t|^(-3/2 : ℝ)*|dR t| *|phiU t| *Real.exp (-b t))^2 ≤
      1638400000000*L^2*A^2/|u0|^2*lam^2*z^(2*p+4)*S^2*Real.log (|u0|/|u|) +
      64000000*L*A^2*Q*lam^2*z^(2*p+7/2 : ℝ) := by
  let w := fun t => Real.exp (-b t)
  let m := M1 L*|lam| *z^(p+2)
  let N := lam^2*z^(2*p+1/2 : ℝ)
  let F := lam^2*z^(2*p+7/2 : ℝ)
  let f := fun t => 8*m^2*|t|⁻¹^4*gamma t*(w t)^4*(x t)^2
  let g := fun t => 320000*N*F*|t|⁻¹^4*gamma t*(w t)^2
  have hU : 0 < |u0| := abs_pos.mpr (hu.1.trans_lt hu.2).ne
  have hr : ∀ t ∈ Icc u0 u, 0 < |t| :=
    fun t ht => abs_pos.mpr (ht.2.trans_lt hu.2).ne
  have hic : ContinuousOn (fun t : ℝ => |t|⁻¹) (Icc u0 u) :=
    continuousOn_id.abs.inv₀ (fun t ht => (hr t ht).ne')
  have hwc : ContinuousOn w (Icc u0 u) := hbc.neg.rexp
  have hfc : ContinuousOn f (Icc u0 u) :=
    ((((hic.pow 4).const_mul (8*m^2)).mul hgc).mul (hwc.pow 4)).mul (hxc.pow 2)
  have hgc' : ContinuousOn g (Icc u0 u) :=
    (((hic.pow 4).const_mul (320000*N*F)).mul hgc).mul (hwc.pow 2)
  have hden : ContinuousOn (fun t => 4*|t|^(-4 : ℝ)*gamma t*
      Real.exp (-2*b t)*(dR t)^2) (Icc u0 u) :=
    (((continuousOn_id.abs.rpow_const (fun t ht => Or.inl (hr t ht).ne')).const_mul 4).mul hgc).mul
      (hbc.const_mul (-2)).rexp |>.mul (hdc.pow 2)
  have hsplit := intervalIntegral.integral_mono_on hu.1
    (hden.intervalIntegrable_of_Icc (μ := volume) hu.1)
    ((hfc.add hgc').intervalIntegrable_of_Icc (μ := volume) hu.1) (fun t ht => ?_)
  · simp only [Pi.add_apply] at hsplit
    rw [intervalIntegral.integral_add (hfc.intervalIntegrable_of_Icc (μ := volume) hu.1)
      (hgc'.intervalIntegrable_of_Icc (μ := volume) hu.1)] at hsplit
    have hAint := termIIA_incoming_density (m := m) hu hL hA hwc hgc hxc
      (fun t ht => (Real.exp_pos _).le) (fun t ht => (hg t ht).le) hF1 hF3 hF7
    have hBint := termIIB_incoming_density (N := N) (F := F) hu hA hQ (by dsimp [F]; positivity)
      hwc hgc (fun t ht => (Real.exp_pos _).le) (fun t ht => (hg t ht).le) hq hF1 hF3 hP2
    have hweighted := termII_weighted_slice hu hgc hbc hdc hpc hg henergy
    have hscale := mul_le_mul_of_nonneg_left (hsplit.trans (add_le_add hAint hBint))
      (show 0 ≤ 50*L*|u0|^2 by positivity)
    have hfinal := hweighted.trans hscale
    convert hfinal using 1
    dsimp only [m,F]
    rw [(source_linear_height_factors (p := p) (z := z) (lam := lam) hL.le).1]
    field_simp
    <;> ring
  · have hs := termII_radius_square (m := m) (w := w t) (x := x t)
      (n := lam^2*z^(2*p+2)) (by simpa only [m,mul_assoc] using ha3 t ht)
    have hsq : (lam^2*z^(2*p+2))^2 = N*F := by
      dsimp [N,F]
      rw [(source_quadratic_height_factors (p := p) (lam := lam) hz).1]
      rw [mul_pow, ← pow_mul, ← pow_mul]
      congr 2 <;> omega
    rw [hsq] at hs
    have he : Real.exp (-2*b t) = (w t)^2 := by
      dsimp [w]
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    have hpow : |t|^(-4 : ℝ) = |t|⁻¹^4 := by
      rw [Real.rpow_neg (abs_nonneg _)]
      norm_num [inv_pow]
    have hh := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 4*|t|^(-4 : ℝ)*gamma t*Real.exp (-2*b t) by have := (hg t ht).le; positivity)
    rw [he,hpow] at hh
    dsimp only [f,g,Pi.add_apply]
    rw [he,hpow]
    nlinarith only [hh]

end CriticalCollapse.BpChainB
