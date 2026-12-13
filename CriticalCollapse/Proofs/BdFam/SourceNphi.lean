module

public import CriticalCollapse.Proofs.BdFam.SourceRegularity
public import CriticalCollapse.Proofs.BdFam.Nphi

@[expose] public section

namespace CriticalCollapse.BdFam.Source

open Set Gt36 MeasureTheory intervalIntegral

/-- Graph node BD-NPHI (P65-BONDI-DIFFS section 2.6),
with complete RR-65-4 G0–G4/REG and both lapse rows, all four BD-V
clauses, the two-sided radius comparison and all six RIIE1-BD families.
Closed-chart solution regularity proves both FTC slice premises. -/
theorem bdNphi_of_inputs {n : ℕ} (hn : 4 ≤ n)
    {D De : Set (ℝ × ℝ)} {Omega2 r phi Omega2e re phie : ℝ × ℝ → ℝ}
    {Lambda u V Ve v w KV kappa A Cr C4 eps eta : ℝ}
    {S1 : Set (ℝ × ℝ)} {chart inverseChart : ℝ → ℝ}
    (hPair : (u, V) ∈ S1) (hChart : chart V = Ve)
    (hu : u < 0) (hu1 : |u| ≤ 1) (hTU : |Elem.uEps eps| ≤ |u|)
    (hv : v ∈ Icc V 0) (hw : w ∈ Icc Ve 0)
    (heps : 0 < eps) (heps1 : eps ≤ 1) (heta : 0 ≤ eta)
    (hKV : 1 ≤ KV) (hkappa : 0 ≤ kappa) (hA : 1 ≤ A) (hCr : 1 ≤ Cr)
    (hsol : IsDoubleNullSolution 3 Lambda D Omega2 r phi)
    (hDomain : ∀ x ∈ Icc V v, (u, x) ∈ D)
    (hsole : IsDoubleNullSolution 3 Lambda De Omega2e re phie)
    (hDomaine : ∀ x ∈ Icc Ve w, (u, x) ∈ De ∧ (u, x) ∈ closure (interior De))
    (hBDR : ∀ p ∈ De, Cr⁻¹ * |p.1| ≤ re p ∧ re p ≤ Cr * |p.1|)
    (hS2C0 : ∀ p ∈ De,
      Cr⁻¹ * |p.1| ≤ re p ∧ re p ≤ Cr * |p.1| ∧
      |partialU De re p| ≤ A ∧ |bondiGammabar De re p| ≤ 2 * A ∧
      |partialU De phie p| ≤ A * |p.1| ^ (-1 : ℝ) ∧
      |partialV De phie p| ≤ A *
        (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)))
    (hRR654 : ContDiffOn ℝ 3 phie De ∧
      ContDiffOn ℝ 3 (fun q => Real.log (Omega2e q)) De ∧
      ContDiffOn ℝ 4 re De ∧ ∀ p ∈ De,
      A⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV De re p ∧
      partialV De re p ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
      A⁻¹ * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ bondiGamma De Omega2e re p ∧
      bondiGamma De Omega2e re p ≤ A * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
      A⁻¹ * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ≤ Omega2e p ∧
      Omega2e p ≤ A * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ∧
      |partialV De phie p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV De (fun q => Real.log (Omega2e q)) p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV De (partialV De re) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 3) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
      |partialV De (partialV De phie) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |inverseChart p.2| ^ (n - 2) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV De (partialV De (fun q => Real.log (Omega2e q))) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |inverseChart p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV De (partialV De (partialV De re)) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 4) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |inverseChart p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |inverseChart p.2| ^ (2 * (n : ℝ) - 3)) ∧
      |partialV De (partialV De (partialV De phie)) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 3) + |inverseChart p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ) + |inverseChart p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) * |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1)))
    (hBackgroundFirstDerivative : ∀ p ∈ D,
      |partialV D phi p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV D (partialU D phi) p| ≤ A * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) + |p.2| ^ (n - 1) * |p.1| ^ (-3 / 2 : ℝ)))
    (hRIIE1BD : ∀ u z, (u, z) ∈ S1 →
      (∀ q : KFamily,
        |q.value De Omega2e re phie (u, chart z) - q.scale eps * q.value D Omega2 r phi (u, z)| ≤
        C4 * eps * |u| ^ (-q.weight - eta) + C4 * eps * |z| * |u| ^ (-10 : ℝ)) ∧
      |bondiGammabar De re (u, chart z) - bondiGammabar D r (u, z)| ≤
        C4 * eps * |u| ^ (2 - eta) ∧
      |partialU De phie (u, chart z) - (1 - eps) * partialU D phi (u, z)| ≤
        C4 * eps * |u| ^ (1 - (1 - 1 / (2 * (n : ℝ))) * ((1 - 1 / (2 * (n : ℝ))) + 1) - eta))
    (hBDV :
      |V| ≤ KV * |Elem.uEps eps| ^ (1 / (n : ℝ)) ∧
      |V| ^ n ≤ 2 * KV ^ n * |Elem.uEps eps| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / 2) ∧
      |V| ^ (2 * n) ≤ 4 * KV ^ (2 * n) * |Elem.uEps eps| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) ∧
      |Ve| ≤ kappa * |V|)
    (hcut : eps ≤ BdSmall2.epsBarSup (1 / (n : ℝ))
      ((2 * (A ^ 2 * Cr) * (1 + kappa) ^ (2 * n)) *
        (KV + 2 * KV ^ n + 4 * KV ^ (2 * n)))) :
    |partialU De phie (u, w) - (1 - eps) * partialU D phi (u, v)| ≤
      (C4 + 1) * eps * |u| ^
        (1 - (1 - 1 / (2 * (n : ℝ))) * ((1 - 1 / (2 * (n : ℝ))) + 1) - eta) := by
  have hData := (hRIIE1BD u V hPair).2.2
  rw [hChart] at hData
  have hREG := chart_slice_REG hw.1 hsole.2.1 (fun x hx => (hDomaine x hx).1)
    (show ContDiffOn ℝ 1 (partialU De phie) De from
      (Calc.contDiffOn_partialU hsole.2.1 hsole.2.2.2.2.1).of_le (by norm_num))
  have hBG := chart_slice_REG hv.1 hsol.2.1 hDomain
    (show ContDiffOn ℝ 1 (partialU D phi) D from
      (Calc.contDiffOn_partialU hsol.2.1 hsol.2.2.2.2.1).of_le (by norm_num))
  apply BdFam.bdNphi_of_inputs (Omega2 := Omega2) (r := r) hn hu hu1 hTU hv hw heps heps1 heta hKV hkappa hA hCr
    hsole hDomaine
  · intro x hx
    simpa only [div_eq_mul_inv, mul_comm] using (hBDR (u, x) (hDomaine x hx).1).1
  · intro x hx
    have h := hS2C0 (u, x) (hDomaine x hx).1
    exact ⟨h.2.2.1, h.2.2.2.2.1⟩
  · intro x hx
    have h := hRR654.2.2.2 (u, x) (hDomaine x hx).1
    have hnon : 0 ≤ partialV De re (u, x) :=
      (by positivity : 0 ≤ A⁻¹ * (|u| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) +
        |x| ^ (2 * (n : ℝ) - 1))).trans h.1
    rw [abs_of_nonneg hnon]
    have hexp : 2 * (n : ℝ) - 1 = ((2 * n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
      push_cast
      rfl
    have hrv := h.2.1
    rw [hexp, Real.rpow_natCast] at hrv
    exact hrv
  · intro x hx
    exact (hRR654.2.2.2 (u, x) (hDomaine x hx).1).2.2.2.2.2.2.1
  · intro x hx
    exact (hBackgroundFirstDerivative (u, x) (hDomain x hx)).2
  · exact hREG
  · exact hBG
  · exact hData
  · exact hBDV.1
  · exact hBDV.2.1
  · exact hBDV.2.2.1
  · exact hBDV.2.2.2
  · exact hcut

end CriticalCollapse.BdFam.Source
