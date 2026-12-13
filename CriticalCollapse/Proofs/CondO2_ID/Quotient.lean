module

public import CriticalCollapse.Proofs.CondO2_ID.Chart
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.O2Chain.PrintedSources
import CriticalCollapse.Proofs.Riixi300.RiiXi

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory DoubleNull NCData O2Chain

set_option autoImplicit false

/-- The printed characteristic integral is strictly positive on a nondegenerate
horizontal interval with positive outgoing radius derivative. -/
theorem o2Id_printedIntegral_pos {D : Set (ℝ × ℝ)} {O R Φ : ℝ × ℝ → ℝ}
    {c d Λ a v : ℝ} (hSol : IsDoubleNullSolution 2 Λ D O R Φ)
    (hc : 0 < c ^ 2) (hΛ : Λ < 0) (hv : v < 0)
    (hab : a < uCurve c Λ v) (hsub : characteristicRegion c Λ a v ⊆ D)
    (hR : ∀ p ∈ characteristicRegion c Λ a v, 0 < partialV D R p) :
    let b := uCurve c Λ v
    let q := fun s => (|Λ| / 4) * |s| * Model2.renormLapse D O R (s, vCurve c Λ s)
    let E := fun s => Real.exp (printedJ D O R Φ d c Λ s v - ∫ t in s..b, q t)
    0 < ∫ s in a..b, q s * |s| ^ (d ^ 2 * (c ^ 2 + 2)) / E s := by
  intro b q E
  have hc' : c ≠ 0 := fun h => by simp [h] at hc
  have hb : b < 0 := Riixi300.xi_uCurve_neg_of_neg hc' hΛ hv
  have ha : a < 0 := hab.trans hb
  have hstart := (o2Mj_curveOrder hc hΛ ha hv).mpr hab.le
  have hcurve (s : ℝ) (hs : s ∈ Icc a b) :
      (s, vCurve c Λ s) ∈ characteristicRegion c Λ a v :=
    ⟨hs.1, hs.2, le_rfl, (o2Mj_curveOrder hc hΛ (hs.2.trans_lt hb) hv).mpr hs.2⟩
  have hγ : ContinuousOn (Model2.renormLapse D O R) (characteristicRegion c Λ a v) :=
    (hSol.2.2.1.continuousOn.mono hsub).div
      ((contDiffOn_partialV (n := 2) hSol.2.2.2.1 hSol.2.1).continuousOn.mono hsub)
      (fun p hp => (hR p hp).ne')
  have hq : ContinuousOn q (Icc a b) :=
    (continuousOn_const.mul continuousOn_id.abs).mul
      (hγ.comp (continuousOn_id.prodMk ((Riixi300.vCurve_contDiffOn hc').continuousOn.mono
        (fun _ hs => hs.2.trans_lt hb))) hcurve)
  obtain ⟨h₁, h₂, h₃⟩ := o2Mj_printedIntegrable (cSharp := d) hSol hc hΛ ha hv hstart
    hsub (fun p hp => (hR p hp).ne')
  have hI : IntervalIntegrable (fun t => printedIPrime D O R Φ d c Λ (t, v)) volume a b :=
    (h₁.add h₂).add h₃
  have hprimitive {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) :
      ContinuousOn (fun s => ∫ t in s..b, f t) (Icc a b) := by
    rw [← uIcc_of_le hab.le]
    refine (intervalIntegral.continuousOn_primitive_interval' hf right_mem_uIcc).neg.congr
      (fun s _ => ?_)
    change (∫ t in s..b, f t) = -(∫ t in b..s, f t)
    exact intervalIntegral.integral_symm b s
  have hE : ContinuousOn E (Icc a b) :=
    Real.continuous_exp.comp_continuousOn
      ((hprimitive hI).sub (hprimitive (hq.intervalIntegrable_of_Icc hab.le)))
  have hAbs (s : ℝ) (hs : s ∈ Icc a b) : 0 < |s| := abs_pos.mpr (hs.2.trans_lt hb).ne
  have hpow : ContinuousOn (fun s : ℝ => |s| ^ (d ^ 2 * (c ^ 2 + 2))) (Icc a b) :=
    continuousOn_id.abs.rpow_const (fun s hs => Or.inl (hAbs s hs).ne')
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (((hq.mul hpow).div hE (fun _ _ => (Real.exp_pos _).ne')).intervalIntegrable_of_Icc hab.le)
    ?_ hab
  intro s hs
  have hs' := Ioo_subset_Icc_self hs
  have hcD := hsub (hcurve s hs')
  have hqpos : 0 < q s :=
    mul_pos (mul_pos (div_pos (abs_pos.mpr hΛ.ne) (by norm_num)) (hAbs s hs'))
      (div_pos (hSol.2.2.2.2.2.1 _ hcD) (hR _ (hcurve s hs')))
  exact div_pos (mul_pos hqpos (Real.rpow_pos_of_pos (hAbs s hs') _)) (Real.exp_pos _)

/-- The guarded quotient in RR-O2 §2 for the two solutions, with positivity of
both printed integrals derived from the solution on the common characteristic. -/
theorem o2Id_printedCharacteristicQuotient {D Db : Set (ℝ × ℝ)}
    {O R Φ Ob Rb Φb : ℝ × ℝ → ℝ} {c Λ ε a v : ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D O R Φ) (hSolb : IsDoubleNullSolution 2 Λ Db Ob Rb Φb)
    (hc : 0 < (cEps c ε) ^ 2) (hΛ : Λ < 0) (hv : v < 0)
    (hsub : characteristicRegion (cEps c ε) Λ a v ⊆ D)
    (hsubb : characteristicRegion (cEps c ε) Λ a v ⊆ Db)
    (hR : ∀ p ∈ characteristicRegion (cEps c ε) Λ a v, 0 < partialV D R p)
    (hRb : ∀ p ∈ characteristicRegion (cEps c ε) Λ a v, 0 < partialV Db Rb p) :
    let ce := cEps c ε
    let b := uCurve ce Λ v
    let K := curveCoeffEps c Λ ε
    let q := fun D' O' R' s =>
      (|Λ| / 4) * |s| * Model2.renormLapse D' O' R' (s, vCurve ce Λ s)
    let E := fun D' O' R' Φ' d s =>
      Real.exp (printedJ D' O' R' Φ' d ce Λ s v - ∫ t in s..b, q D' O' R' t)
    let integral := fun D' O' R' Φ' d =>
      ∫ s in a..b, q D' O' R' s * |s| ^ (d ^ 2 * (ce ^ 2 + 2)) / E D' O' R' Φ' d s
    let x := fun D' O' R' Φ' d => |b| ^ (-(d ^ 2 * (ce ^ 2 + 2))) * integral D' O' R' Φ' d
    a < b →
      x D O R Φ ce / x Db Ob Rb Φb c =
        Real.exp (-(ε * (2 - ε) * c ^ 2 * Real.log (1 / |v|)) +
          Real.log (K ^ (ce ^ 2 - c ^ 2) * (integral D O R Φ ce / integral Db Ob Rb Φb c))) := by
  intro ce b K q E integral x hab
  have hK : 0 < K := Riid288.curveK_pos ce hΛ
  have hce : ce ≠ 0 := by
    change 0 < ce ^ 2 at hc
    exact fun h => by simp [h] at hc
  have hb : b < 0 := Riixi300.xi_uCurve_neg_of_neg hce hΛ hv
  have hcurve : |v| = K * |b| ^ (ce ^ 2 + 2) := by
    have heq := Riid288.vCurve_uCurve hc hΛ hv
    change vCurve ce Λ b = v at heq
    rw [Riid288.vCurve_eq hc] at heq
    change -(K * |b| ^ (ce ^ 2 + 2)) = v at heq
    rw [← heq, abs_neg, abs_of_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (abs_nonneg _) _))]
  exact o2Id_interiorQuotient hK (abs_pos.mpr hb.ne) hcurve
    (o2Id_printedIntegral_pos hSol hc hΛ hv hab hsub hR)
    (o2Id_printedIntegral_pos hSolb hc hΛ hv hab hsubb hRb)

end CriticalCollapse.Cond
