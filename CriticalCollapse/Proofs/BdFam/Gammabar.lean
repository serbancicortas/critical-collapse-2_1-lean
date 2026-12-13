module

public import CriticalCollapse.Proofs.BdFam.Weighted
public import CriticalCollapse.Proofs.BdFam.Calculus
public import CriticalCollapse.Proofs.BdFam.Families

@[expose] public section

namespace CriticalCollapse.BdFam

open Set Gt36 MeasureTheory intervalIntegral

/-- Graph node BD-GBAR, slope step (P65-BONDI-DIFFS L.158–160): the
landed Bondi identity, lapse bound and radius bound give the weighted
gammabar slope. All derivatives are the frozen within-domain derivatives. -/
theorem gbar_slope_bound {D : Set (ℝ × ℝ)} {Omega2 r phi : ℝ × ℝ → ℝ}
    {Lambda U a CO Cr : ℝ} {p : ℝ × ℝ}
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hp : p ∈ D) (hi : p ∈ closure (interior D))
    (hU : 0 < U) (hCO : 0 ≤ CO) (hCr : 0 ≤ Cr)
    (hOmega : |Omega2 p| ≤ CO * U ^ a)
    (hr : 0 ≤ r p ∧ r p ≤ Cr * U) :
    |partialV D (bondiGammabar D r) p| ≤ |Lambda| * CO * Cr * U ^ (a + 1) := by
  rw [BdBondi.bdBondi_gammabar_w hsol hp hi, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg hr.1]
  calc
    _ ≤ |Lambda| * (CO * U ^ a) * (Cr * U) := by gcongr <;> linarith [hr.1, hr.2]
    _ = |Lambda| * CO * Cr * (U ^ a * U ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hU]

/-- Graph node BD-GBAR (P65-BONDI-DIFFS section 2.5): the endpoint and
whole-strip gammabar difference estimate. `v` and `w` are the coordinates
of the same physical outgoing point in the two charts. The estimate in
fact holds for any points in their respective strip intervals. The REG
and background-extension hypotheses are the consumed slice clauses. -/
theorem bdGbar_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {D De : Set (ℝ × ℝ)} {Omega2 r phi Omega2e re phie : ℝ × ℝ → ℝ}
    {Lambda u V Ve v w KV kappa CO Cr C4 eps eta : ℝ}
    (hu : u < 0) (hu1 : |u| ≤ 1) (hTU : |Elem.uEps eps| ≤ |u|)
    (hv : v ∈ Icc V 0) (hw : w ∈ Icc Ve 0)
    (heps : 0 < eps) (heta : 0 ≤ eta) (hKV : 1 ≤ KV) (hkappa : 0 ≤ kappa)
    (hCO : 0 ≤ CO) (hCr : 0 ≤ Cr)
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hsole : IsDoubleNullSolution 3 Lambda De Omega2e re phie)
    (hDomain : ∀ x ∈ Icc V v, (u, x) ∈ D ∧ (u, x) ∈ closure (interior D))
    (hDomaine : ∀ x ∈ Icc Ve w, (u, x) ∈ De ∧ (u, x) ∈ closure (interior De))
    (hRR654G0 : ∀ x ∈ Icc Ve w, |Omega2e (u, x)| ≤ CO * |u| ^ (1 - 1 / (2 * (n : ℝ))))
    (hBDR : ∀ x ∈ Icc Ve w, 0 ≤ re (u, x) ∧ re (u, x) ≤ Cr * |u|)
    (hBackgroundC0 : ∀ x ∈ Icc V v,
      |Omega2 (u, x)| ≤ CO * |u| ^ (1 - 1 / (2 * (n : ℝ))) ∧
      0 ≤ r (u, x) ∧ r (u, x) ≤ Cr * |u|)
    (hRR654REG : ContinuousOn (fun x => bondiGammabar De re (u, x)) (Icc Ve w) ∧
      (∀ x ∈ Ioo Ve w, HasDerivWithinAt (fun y => bondiGammabar De re (u, y))
        (partialV De (bondiGammabar De re) (u, x)) (Ioi x) x) ∧
      IntervalIntegrable (fun x => partialV De (bondiGammabar De re) (u, x)) volume Ve w)
    (hBackgroundExtension : ContinuousOn (fun x => bondiGammabar D r (u, x)) (Icc V v) ∧
      (∀ x ∈ Ioo V v, HasDerivWithinAt (fun y => bondiGammabar D r (u, y))
        (partialV D (bondiGammabar D r) (u, x)) (Ioi x) x) ∧
      IntervalIntegrable (fun x => partialV D (bondiGammabar D r) (u, x)) volume V v)
    (hRIIE1BD : |bondiGammabar De re (u, Ve) - bondiGammabar D r (u, V)| ≤
      C4 * eps * |u| ^ (2 - eta))
    (hBDV1 : |V| ≤ KV * |Elem.uEps eps| ^ (1 / (n : ℝ)))
    (hBDV4 : |Ve| ≤ kappa * |V|)
    (hcut : eps ≤ BdSmall2.epsBarSup (1 / (2 * (n : ℝ)))
      (((1 + |Lambda| * CO * Cr) * (kappa + 1)) * KV)) :
    |bondiGammabar De re (u, w) - bondiGammabar D r (u, v)| ≤
      (C4 + 1) * eps * |u| ^ (2 - eta) := by
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  let C9 := 1 + |Lambda| * CO * Cr
  have hC9 : 1 ≤ C9 := by
    dsimp [C9]
    have : 0 ≤ |Lambda| * CO * Cr := by positivity
    linarith
  have heSlope : ∀ x ∈ Icc Ve w, |partialV De (bondiGammabar De re) (u, x)| ≤
      C9 * |u| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) := by
    intro x hx
    exact (gbar_slope_bound hsole (hDomaine x hx).1 (hDomaine x hx).2 hU hCO hCr
      (hRR654G0 x hx) (hBDR x hx)).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C9]; linarith) (by positivity))
  have hbSlope : ∀ x ∈ Icc V v, |partialV D (bondiGammabar D r) (u, x)| ≤
      C9 * |u| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) := by
    intro x hx
    exact (gbar_slope_bound hsol (hDomain x hx).1 (hDomain x hx).2 hU hCO hCr
      (hBackgroundC0 x hx).1 (hBackgroundC0 x hx).2).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C9]; linarith) (by positivity))
  have hd := bdDec_of_inputs hw.1 hv.1 (by norm_num : |(1 : ℝ)| ≤ 1)
    hRR654REG hBackgroundExtension
  simp only [one_mul] at hd
  have he := integral_abs_le_length_of_bound hw.1 heSlope
  have hb := integral_abs_le_length_of_bound hv.1 hbSlope
  have hVe0 : Ve ≤ 0 := hw.1.trans hw.2
  have hV0 : V ≤ 0 := hv.1.trans hv.2
  have heLen : w - Ve ≤ kappa * |V| := by
    have h : w - Ve ≤ |Ve| := by rw [abs_of_nonpos hVe0]; linarith [hw.2]
    exact h.trans hBDV4
  have hbLen : v - V ≤ |V| := by rw [abs_of_nonpos hV0]; linarith [hv.2]
  have he' := he.trans (mul_le_mul_of_nonneg_right heLen (by positivity))
  have hb' := hb.trans (mul_le_mul_of_nonneg_right hbLen (by positivity))
  have hC : 1 ≤ C9 * (kappa + 1) := one_le_mul_of_one_le_of_one_le hC9 (by linarith)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ha := gbar_variation_absorb hnR hU hu1 hTU hKV hC heps heta hBDV1 hcut
  change C9 * (kappa + 1) * |V| * |u| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) ≤
    eps * |u| ^ (2 - eta) at ha
  have h := hd.trans (add_le_add (add_le_add hRIIE1BD he') hb')
  nlinarith

end CriticalCollapse.BdFam
