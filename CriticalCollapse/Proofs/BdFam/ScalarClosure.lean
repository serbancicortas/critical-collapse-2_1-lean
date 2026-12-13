module

public import CriticalCollapse.Proofs.BdFam.ScalarTransport
public import CriticalCollapse.Proofs.BdFam.Powers

@[expose] public section

namespace CriticalCollapse.BdFam.Source

open Set Gt36

/-- Graph nodes BD-NPHI and BD-AT0, S2-C0 section 2.1(iv):
BD-V's n-th width power has the half-power needed by scalar transport. -/
theorem scalar_width_power {n : ℕ} (hn : 4 ≤ n) {eps u V Ve KV kappa : ℝ}
    (heps : 0 < eps) (hTU : |Elem.uEps eps| ≤ |u|)
    (hKV : 0 ≤ KV) (hkappa : 0 ≤ kappa)
    (hBDV :
      |V| ≤ KV * |Elem.uEps eps| ^ (1 / (n : ℝ)) ∧
      |V| ^ n ≤ 2 * KV ^ n * |Elem.uEps eps| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / 2) ∧
      |V| ^ (2 * n) ≤ 4 * KV ^ (2 * n) * |Elem.uEps eps| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) ∧
      |Ve| ≤ kappa * |V|) :
    |Ve| ^ n ≤ (2 * kappa ^ n * KV ^ n) * |u| ^ (1 / 2 : ℝ) := by
  have hT := cutoff_bounds heps
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hfrac : 1 / (2 * (n : ℝ)) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith)
  have hExp : (1 / 2 : ℝ) ≤ ((1 - 1 / (2 * (n : ℝ))) + 2) / 2 := by linarith
  have hpow : |Elem.uEps eps| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / 2) ≤ |u| ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ |Elem.uEps eps| ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hT.1 hT.2.le hExp
      _ ≤ _ := Real.rpow_le_rpow hT.1.le hTU (by norm_num)
  calc
    _ ≤ (kappa * |V|) ^ n := pow_le_pow_left₀ (abs_nonneg _) hBDV.2.2.2 n
    _ = kappa ^ n * |V| ^ n := mul_pow _ _ _
    _ ≤ kappa ^ n * (2 * KV ^ n * |Elem.uEps eps| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / 2)) := by
      gcongr; exact hBDV.2.1
    _ ≤ kappa ^ n * (2 * KV ^ n * |u| ^ (1 / 2 : ℝ)) := by gcongr
    _ = _ := by ring

/-- Graph nodes BD-NPHI and BD-AT0, S2-C0 section 2.1(iv):
the scalar C0 constant and its positive threshold are chosen before the
index containing epsilon and the initial cone. Only incoming scalar data,
G1, the radius and radius-u bounds, and full BD-V are consumed. -/
theorem scalar_uniform_of_inputs {J : Type*} {n : ℕ} (hn : 4 ≤ n)
    {D : J → Set (ℝ × ℝ)} {Omega2 r phi : J → ℝ × ℝ → ℝ}
    {Lambda Cr A Cp C1 KV kappa : ℝ} {eps uIn uEnd V Ve : J → ℝ}
    (hCr : 1 ≤ Cr) (hA : 0 ≤ A) (hCp : 0 ≤ Cp) (hC1 : 0 ≤ C1)
    (hKV : 0 ≤ KV) (hkappa : 0 ≤ kappa)
    (hsol : ∀ j, IsDoubleNullSolution 3 Lambda (D j) (Omega2 j) (r j) (phi j))
    (hDomain : ∀ j p, p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0 →
      p ∈ D j ∧ p ∈ closure (interior (D j)))
    (hU : ∀ j u, u ∈ Icc (uIn j) (uEnd j) →
      0 < |u| ∧ |u| ≤ 1 ∧ |Elem.uEps (eps j)| ≤ |u|)
    (hR : ∀ j p, p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0 →
      |p.1| / Cr ≤ r j p ∧ r j p ≤ Cr * |p.1|)
    (hru : ∀ j p, p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0 →
      |partialU (D j) (r j) p| ≤ A)
    (hG1 : ∀ j p, p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0 →
      |partialV (D j) (phi j) p| ≤ Cp *
        (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)))
    (hIncomingScalar : ∀ j u, u ∈ Icc (uIn j) (uEnd j) →
      |partialU (D j) (phi j) (u, Ve j)| ≤ C1 * |u| ^ (-1 : ℝ))
    (hBDV : ∀ j,
      |V j| ≤ KV * |Elem.uEps (eps j)| ^ (1 / (n : ℝ)) ∧
      |V j| ^ n ≤ 2 * KV ^ n * |Elem.uEps (eps j)| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / 2) ∧
      |V j| ^ (2 * n) ≤ 4 * KV ^ (2 * n) * |Elem.uEps (eps j)| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) ∧
      |Ve j| ≤ kappa * |V j|) :
    ∃ Cn epsS : ℝ, 0 < Cn ∧ 0 < epsS ∧ ∀ j,
      0 < eps j → eps j ≤ epsS →
      ∀ p ∈ Icc (uIn j) (uEnd j) ×ˢ Icc (Ve j) 0,
        |partialU (D j) (phi j) p| ≤ Cn * |p.1| ^ (-1 : ℝ) := by
  let M := max 1 (kappa * KV)
  let B := Cr ^ 2 * (C1 + A * Cp / 2 * (1 + 2 * kappa ^ n * KV ^ n))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsmall := BdSmall2.bdSmall_supremum (by positivity : 0 < 1 / (n : ℝ))
    (show 1 ≤ M from le_max_left _ _)
  refine ⟨1 + B, min 1 (BdSmall2.epsBarSup (1 / (n : ℝ)) M),
    by positivity, lt_min (by norm_num) hsmall.1, ?_⟩
  intro j heps hcut p hp
  have heps1 : eps j ≤ 1 := hcut.trans (min_le_left _ _)
  have hsmallj := hsmall.2.2 (eps j) heps (hcut.trans (min_le_right _ _))
  have hwidth : |Ve j| ≤ 1 := by
    calc
      _ ≤ kappa * |V j| := (hBDV j).2.2.2
      _ ≤ kappa * (KV * |Elem.uEps (eps j)| ^ (1 / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (hBDV j).1 hkappa
      _ = (kappa * KV) * |Elem.uEps (eps j)| ^ (1 / (n : ℝ)) := by ring
      _ ≤ M * |Elem.uEps (eps j)| ^ (1 / (n : ℝ)) := by
        gcongr; exact le_max_right _ _
      _ ≤ eps j := hsmallj
      _ ≤ 1 := heps1
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfrac : 1 / (2 * (n : ℝ)) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith)
  have hresult := scalar_transport_bound (by omega : 1 ≤ n) (hsol j) hp.2.1 hp.2.2
    (fun x hx => hDomain j (p.1, x) ⟨hp.1, hx.1, hx.2.trans hp.2.2⟩)
    (hU j p.1 hp.1).1 (hU j p.1 hp.1).2.1
    (by linarith : 0 ≤ (1 - 1 / (2 * (n : ℝ))) + 1)
    hCr hA hCp hC1 hwidth
    (scalar_width_power hn heps (hU j p.1 hp.1).2.2 hKV hkappa (hBDV j))
    (fun x hx => hR j (p.1, x) ⟨hp.1, hx.1, hx.2.trans hp.2.2⟩)
    (fun x hx => hru j (p.1, x) ⟨hp.1, hx.1, hx.2.trans hp.2.2⟩)
    (fun x hx => hG1 j (p.1, x) ⟨hp.1, hx.1, hx.2.trans hp.2.2⟩)
    (hIncomingScalar j p.1 hp.1)
  exact hresult.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity))

end CriticalCollapse.BdFam.Source
