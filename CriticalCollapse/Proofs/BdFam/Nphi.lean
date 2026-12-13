module

public import CriticalCollapse.Proofs.BdFam.NphiCalculus

@[expose] public section

namespace CriticalCollapse.BdFam

open Set Gt36 MeasureTheory intervalIntegral

/-- Graph node BD-NPHI (P65-BONDI-DIFFS section 2.6): the whole-strip
null scalar difference, including its C0-minus endpoint. The two outgoing
coordinates label the same physical point for the P_5 application. The
proof retains the n-th and 2n-th powers of the strip width. -/
theorem bdNphi_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {D De : Set (ℝ × ℝ)} {Omega2 r phi Omega2e re phie : ℝ × ℝ → ℝ}
    {Lambda u V Ve v w KV kappa A Cr C4 eps eta : ℝ}
    (hu : u < 0) (hu1 : |u| ≤ 1) (hTU : |Elem.uEps eps| ≤ |u|)
    (hv : v ∈ Icc V 0) (hw : w ∈ Icc Ve 0)
    (heps : 0 < eps) (heps1 : eps ≤ 1) (heta : 0 ≤ eta)
    (hKV : 1 ≤ KV) (hkappa : 0 ≤ kappa) (hA : 1 ≤ A) (hCr : 1 ≤ Cr)
    (hsole : IsDoubleNullSolution 3 Lambda De Omega2e re phie)
    (hDomaine : ∀ x ∈ Icc Ve w, (u, x) ∈ De ∧ (u, x) ∈ closure (interior De))
    (hBDR : ∀ x ∈ Icc Ve w, |u| / Cr ≤ re (u, x))
    (hS2C0 : ∀ x ∈ Icc Ve w, |partialU De re (u, x)| ≤ A ∧
      |partialU De phie (u, x)| ≤ A * |u| ^ (-1 : ℝ))
    (hRR654G0 : ∀ x ∈ Icc Ve w,
      |partialV De re (u, x)| ≤ A *
        (|u| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |x| ^ (2 * n - 1)))
    (hRR654G1 : ∀ x ∈ Icc Ve w,
      |partialV De phie (u, x)| ≤ A *
        (|u| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |x| ^ (n - 1) * |u| ^ (-1 / 2 : ℝ)))
    (hBackgroundFirstDerivative : ∀ x ∈ Icc V v,
      |partialV D (partialU D phi) (u, x)| ≤ A *
        (|u| ^ (1 - 1 / (2 * (n : ℝ))) + |x| ^ (n - 1) * |u| ^ (-3 / 2 : ℝ)))
    (hRR654REG : ContinuousOn (fun x => partialU De phie (u, x)) (Icc Ve w) ∧
      (∀ x ∈ Ioo Ve w, HasDerivWithinAt (fun y => partialU De phie (u, y))
        (partialV De (partialU De phie) (u, x)) (Ioi x) x) ∧
      IntervalIntegrable (fun x => partialV De (partialU De phie) (u, x)) volume Ve w)
    (hBackgroundExtension : ContinuousOn (fun x => partialU D phi (u, x)) (Icc V v) ∧
      (∀ x ∈ Ioo V v, HasDerivWithinAt (fun y => partialU D phi (u, y))
        (partialV D (partialU D phi) (u, x)) (Ioi x) x) ∧
      IntervalIntegrable (fun x => partialV D (partialU D phi) (u, x)) volume V v)
    (hRIIE1BD : |partialU De phie (u, Ve) - (1 - eps) * partialU D phi (u, V)| ≤
      C4 * eps * |u| ^ (1 - (1 - 1 / (2 * (n : ℝ))) * ((1 - 1 / (2 * (n : ℝ))) + 1) - eta))
    (hBDV1 : |V| ≤ KV * |Elem.uEps eps| ^ (1 / (n : ℝ)))
    (hBDV2 : |V| ^ n ≤ 2 * KV ^ n * |Elem.uEps eps| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / 2))
    (hBDV3 : |V| ^ (2 * n) ≤ 4 * KV ^ (2 * n) * |Elem.uEps eps| ^ ((1 - 1 / (2 * (n : ℝ))) + 2))
    (hBDV4 : |Ve| ≤ kappa * |V|)
    (hcut : eps ≤ BdSmall2.epsBarSup (1 / (n : ℝ))
      ((2 * (A ^ 2 * Cr) * (1 + kappa) ^ (2 * n)) *
        (KV + 2 * KV ^ n + 4 * KV ^ (2 * n)))) :
    |partialU De phie (u, w) - (1 - eps) * partialU D phi (u, v)| ≤
      (C4 + 1) * eps * |u| ^
        (1 - (1 - 1 / (2 * (n : ℝ))) * ((1 - 1 / (2 * (n : ℝ))) + 1) - eta) := by
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hCr0 : 0 < Cr := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hn1 : 1 ≤ n := by omega
  let a : ℝ := 1 - 1 / (2 * (n : ℝ))
  let C10 := A ^ 2 * Cr
  let C11 := 2 * C10 * (1 + kappa) ^ (2 * n)
  have hC10 : 1 ≤ C10 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) hCr
  have hC10A : A ≤ C10 := by
    calc
      A ≤ A ^ 2 := by nlinarith
      _ ≤ A ^ 2 * Cr := le_mul_of_one_le_right (sq_nonneg A) hCr
  have hC11 : 1 ≤ C11 :=
    one_le_mul_of_one_le_of_one_le (by nlinarith : 1 ≤ 2 * C10)
      (one_le_pow₀ (by linarith : 1 ≤ 1 + kappa))
  have heSlope : ∀ x ∈ Icc Ve w, |partialV De (partialU De phie) (u, x)| ≤
      C10 * (|u| ^ a + |x| ^ (n - 1) * |u| ^ (-3 / 2 : ℝ) +
        |x| ^ (2 * n - 1) * |u| ^ (-2 : ℝ)) := by
    intro x hx
    have hr0 : 0 < re (u, x) := (div_pos hU hCr0).trans_le (hBDR x hx)
    exact nphi_wave_bound hU (abs_nonneg x) hA0 hCr0 (hBDR x hx)
      (hS2C0 x hx).1 (hRR654G0 x hx) (hS2C0 x hx).2 (hRR654G1 x hx)
      (BdBondi.bdBondi_nullPhi_w hsole (hDomaine x hx).1 (hDomaine x hx).2 hr0.ne')
  have hbSlope : ∀ x ∈ Icc V v, |partialV D (partialU D phi) (u, x)| ≤
      C10 * (|u| ^ a + |x| ^ (n - 1) * |u| ^ (-3 / 2 : ℝ) +
        |x| ^ (2 * n - 1) * |u| ^ (-2 : ℝ)) := by
    intro x hx
    apply (hBackgroundFirstDerivative x hx).trans
    apply mul_le_mul hC10A _ (by positivity) (by linarith)
    have : 0 ≤ |x| ^ (2 * n - 1) * |u| ^ (-2 : ℝ) := by positivity
    linarith
  have heInt := weighted_slope_integral hn1 hw.1 hw.2 hU (by linarith : 0 ≤ C10) heSlope
  have hbInt := weighted_slope_integral hn1 hv.1 hv.2 hU (by linarith : 0 ≤ C10) hbSlope
  have hsum := weighted_variations_combine hn1 (abs_nonneg V) (abs_nonneg Ve)
    hkappa hU (by linarith : 0 ≤ C10) hBDV4 heInt hbInt
  have habsorb := nphi_variation_absorb hn hU hu1 hTU hKV hC11 heps heta
    hBDV1 hBDV2 hBDV3 hcut
  have hvariations := hsum.trans habsorb
  have hl : |1 - eps| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd := bdDec_of_inputs hw.1 hv.1 hl hRR654REG hBackgroundExtension
  change |partialU De phie (u, w) - (1 - eps) * partialU D phi (u, v)| ≤ _ at hd
  change (∫ x in Ve..w, |partialV De (partialU De phie) (u, x)|) +
    (∫ x in V..v, |partialV D (partialU D phi) (u, x)|) ≤
    eps * |u| ^ (1 - a * (a + 1) - eta) at hvariations
  change |partialU De phie (u, w) - (1 - eps) * partialU D phi (u, v)| ≤
    (C4 + 1) * eps * |u| ^ (1 - a * (a + 1) - eta)
  change |partialU De phie (u, Ve) - (1 - eps) * partialU D phi (u, V)| ≤
    C4 * eps * |u| ^ (1 - a * (a + 1) - eta) at hRIIE1BD
  nlinarith

end CriticalCollapse.BdFam
