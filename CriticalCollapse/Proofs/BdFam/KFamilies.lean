module

public import CriticalCollapse.Proofs.BdFam.KCore
public import CriticalCollapse.Proofs.BdFam.Families
public import CriticalCollapse.Proofs.BdFam.Calculus

@[expose] public section

namespace CriticalCollapse.BdFam

open Set MeasureTheory intervalIntegral Gt36

/-- Graph node BD-B (P65-BONDI-DIFFS L.154): all eight actual Bondi
k-families satisfy the small-U difference estimate using only BD-AT0. -/
theorem bdB_of_inputs {D De : Set (ℝ × ℝ)}
    {Omega2 r phi Omega2e re phie : ℝ × ℝ → ℝ}
    {u eps eta C8 : ℝ} (hu : u < 0) (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hC8 : 0 < C8)
    (hBDAt0 : ∀ q : KFamily,
      |q.value De Omega2e re phie (u, 0)| + |q.value D Omega2 r phi (u, 0)| ≤
        C8 * |u| ^ (-q.weight))
    (hsmall : |u| ^ eta ≤ eps / C8) :
    ∀ q : KFamily,
      |q.value De Omega2e re phie (u, 0) - q.scale eps * q.value D Omega2 r phi (u, 0)| ≤
        eps * |u| ^ (-q.weight - eta) := by
  intro q
  exact bdB_scalar (abs_pos.mpr hu.ne) hC8 (scale_abs_le_one q heps heps1)
    (hBDAt0 q) hsmall

/-- Graph node BD-K (P65-BONDI-DIFFS L.133–152): all k-family
differences, with the exact C4+C7+1 coefficient. Every analytic premise
is a consumed conclusion of a named graph predecessor; the rough
estimate is proved here by integrating the two independent slopes. -/
theorem bdK_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {D De : Set (ℝ × ℝ)}
    {Omega2 r phi Omega2e re phie : ℝ × ℝ → ℝ}
    {u V Ve KV kappa C4 C6 C8 eps eta : ℝ}
    (hu : u < 0) (hu1 : |u| ≤ 1) (hV : V ≤ 0) (hVe : Ve ≤ 0)
    (heps : 0 < eps) (heps1 : eps ≤ 1) (heta : 0 < eta) (heta1 : eta ≤ 1)
    (hKV : 1 ≤ KV) (hkappa : 0 ≤ kappa) (hC4 : 0 ≤ C4) (hC6 : 0 ≤ C6) (hC8 : 1 ≤ C8)
    (hBDV1 : |V| ≤ KV * |Elem.uEps eps| ^ (1 / (n : ℝ)))
    (hBDV4 : |Ve| ≤ kappa * |V|)
    (hBDDec : ∀ q : KFamily,
      |q.value De Omega2e re phie (u, 0) - q.scale eps * q.value D Omega2 r phi (u, 0)| ≤
      |q.value De Omega2e re phie (u, Ve) - q.scale eps * q.value D Omega2 r phi (u, V)| +
      (∫ w in Ve..0, |partialV De (q.value De Omega2e re phie) (u, w)|) +
      (∫ v in V..0, |partialV D (q.value D Omega2 r phi) (u, v)|))
    (hBDSlope : ∀ q : KFamily,
      (∀ w ∈ Icc Ve 0, |partialV De (q.value De Omega2e re phie) (u, w)| ≤
        C6 * |u| ^ (-100 : ℝ)) ∧
      (∀ v ∈ Icc V 0, |partialV D (q.value D Omega2 r phi) (u, v)| ≤
        C6 * |u| ^ (-100 : ℝ)))
    (hBDAt0 : ∀ q : KFamily,
      |q.value De Omega2e re phie (u, 0)| + |q.value D Omega2 r phi (u, 0)| ≤
        C8 * |u| ^ (-q.weight))
    (hRIIE1BD : ∀ q : KFamily,
      |q.value De Omega2e re phie (u, Ve) - q.scale eps * q.value D Omega2 r phi (u, V)| ≤
      C4 * eps * |u| ^ (-q.weight - eta) + C4 * eps * |V| * |u| ^ (-10 : ℝ))
    (hcut1 : eps ≤ BdSmall2.epsBarSup (1 / (2 * (n : ℝ))) (KV ^ (1 / 2 : ℝ)))
    (hcut2 : eps ≤ BdSmall2.epsBarSup (eta / (200 * (n : ℝ))) (C8 * KV)) :
    ∀ q : KFamily,
      |q.value De Omega2e re phie (u, 0) - q.scale eps * q.value D Omega2 r phi (u, 0)| ≤
      (C4 + (C4 + C6 * (kappa + 1)) + 1) * eps * |u| ^ (-q.weight - eta) := by
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  intro q
  have he := integral_abs_le_length_of_bound hVe (hBDSlope q).1
  have hb := integral_abs_le_length_of_bound hV (hBDSlope q).2
  simp only [zero_sub, ← abs_of_nonpos hVe] at he
  simp only [zero_sub, ← abs_of_nonpos hV] at hb
  have hpow : |u| ^ (-10 : ℝ) ≤ |u| ^ (-100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hU hu1 (by norm_num)
  have herr : C4 * eps * |V| * |u| ^ (-10 : ℝ) ≤ C4 * |V| * |u| ^ (-100 : ℝ) := by
    calc
      _ ≤ C4 * eps * |V| * |u| ^ (-100 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := by gcongr; nlinarith
  have he' : (∫ w in Ve..0, |partialV De (q.value De Omega2e re phie) (u, w)|) ≤
      (kappa * |V|) * (C6 * |u| ^ (-100 : ℝ)) :=
    he.trans (mul_le_mul_of_nonneg_right hBDV4 (by positivity))
  have hrough :
      |q.value De Omega2e re phie (u, 0) - q.scale eps * q.value D Omega2 r phi (u, 0)| ≤
      C4 * eps * |u| ^ (-q.weight - eta) +
        (C4 + C6 * (kappa + 1)) * |V| * |u| ^ (-100 : ℝ) := by
    have h := (hBDDec q).trans (add_le_add (add_le_add (hRIIE1BD q) he') hb)
    nlinarith
  exact bdK_scalar hnR hU hu1 (abs_nonneg V) hKV hC4 (by positivity) hC8
    heps heta heta1 (weight_bounds q).1 (weight_bounds q).2
    (scale_abs_le_one q heps.le heps1) hBDV1 hrough (hBDAt0 q) hcut1 hcut2

end CriticalCollapse.BdFam
