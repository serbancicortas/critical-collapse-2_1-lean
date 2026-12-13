module

public import CriticalCollapse.Proofs.BnChainA.AssemblyChartBounds

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set BnChainB DoubleNull

/-- Graph node BNASM-B2, compact native-chart size transfer
. For one fixed source interval, the actual common
chart and a native C4 coordinate determine a finite positive lapse factor
before every field, subset and native size coefficient. The native lapse
is the explicit pullback of the same common-coordinate field. This is an
analytic application lemma, not a complete regional bootstrap export. -/
theorem bnasmB2_compact_native_size_transfer {n : ℕ} (hn : 1 ≤ n)
    {vStar a b : ℝ} (hvStar : vStar < 0) (hab : a < b)
    {W : ℝ → ℝ}
    (hW : IsIncrDiffeoOn 4 W (Function.invFunOn W (Icc a b))
      (Icc a b) (Icc (W a) (W b))) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc a b
    let Jw := Icc (W a) (W b)
    let G := Function.invFunOn W J
    ∃ K > 0,
    (∀ V ∈ J, 0 < derivWithin W J V/derivWithin H J V ∧
      derivWithin W J V/derivWithin H J V ≤ K) ∧
    ∀ (Ωξ : ℝ × ℝ → ℝ) (E : Set (ℝ × ℝ)) (M : ℝ),
    (∀ p ∈ E, p.2 ∈ J) →
    let Ωw := paperChartLapse Jw (H ∘ G) Ωξ
    (∀ p ∈ E, Ωw (p.1,W p.2) ≤ M) →
    ∀ p ∈ E, Ωξ (p.1,H p.2) ≤ K*max 0 M := by
  intro H J Jw G
  have hH := (bnc01_common_compact_charts hn hvStar hab).1
  have hWp (V : ℝ) (hV : V ∈ J) : 0 < derivWithin W J V :=
    hW.derivWithin_pos (by norm_num) hV
  have hHp (V : ℝ) (hV : V ∈ J) : 0 < derivWithin H J V :=
    hH.derivWithin_pos (by norm_num) hV
  have hcont : ContinuousOn (fun V => derivWithin W J V/derivWithin H J V) J :=
    (hW.contDiffOn.derivWithin hW.uniqueDiffOn (m := 0) (by norm_num)).continuousOn.div
      (hH.contDiffOn.derivWithin hH.uniqueDiffOn (m := 0) (by norm_num)).continuousOn
      (fun V hV => (hHp V hV).ne')
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let K := max 1 B
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hfactor (V : ℝ) (hV : V ∈ J) :
      0 < derivWithin W J V/derivWithin H J V ∧
      derivWithin W J V/derivWithin H J V ≤ K := by
    refine ⟨div_pos (hWp V hV) (hHp V hV),?_⟩
    have hb : |derivWithin W J V/derivWithin H J V| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB V hV
    exact (le_abs_self _).trans (hb.trans (le_max_right _ _))
  refine ⟨K,hK,hfactor,?_⟩
  intro Ωξ E M hE Ωw hNative p hp
  have hV := hE p hp
  have hG : G (W p.2)=p.2 := hW.leftInvOn hV
  have hGi := hW.derivWithin_inv_eq (by norm_num) (hW.mapsTo hV)
  change derivWithin G Jw (W p.2) = (derivWithin W J (G (W p.2)))⁻¹ at hGi
  rw [hG] at hGi
  have hOuter := hH.hasDerivWithinAt (by norm_num) (hW.mapsTo_inv (hW.mapsTo hV))
  have hcomp : HasDerivWithinAt (H ∘ G)
      (derivWithin H J (G (W p.2))*derivWithin G Jw (W p.2)) Jw (W p.2) :=
    hOuter.comp (W p.2) (hW.symm.hasDerivWithinAt (by norm_num) (hW.mapsTo hV))
      hW.mapsTo_inv
  rw [hG] at hcomp
  have hder : derivWithin (H ∘ G) Jw (W p.2) =
      derivWithin H J p.2*(derivWithin W J p.2)⁻¹ := by
    rw [hcomp.derivWithin (hW.uniqueDiffOn' _ (hW.mapsTo hV)),hGi]
  have hcov : Ωξ (p.1,H p.2) =
      Ωw (p.1,W p.2)*(derivWithin W J p.2/derivWithin H J p.2) := by
    change Ωξ (p.1,H p.2) =
      (Ωξ (p.1,H (G (W p.2)))*derivWithin (H ∘ G) Jw (W p.2))*_
    rw [hG,hder]
    field_simp [(hWp p.2 hV).ne',(hHp p.2 hV).ne']
  rw [hcov]
  calc
    _ ≤ max 0 M*(derivWithin W J p.2/derivWithin H J p.2) :=
      mul_le_mul_of_nonneg_right ((hNative p hp).trans (le_max_right _ _))
        (hfactor p.2 hV).1.le
    _ ≤ max 0 M*K := mul_le_mul_of_nonneg_left (hfactor p.2 hV).2 (le_max_left _ _)
    _ = K*max 0 M := mul_comm _ _

end CriticalCollapse.BnChainA
