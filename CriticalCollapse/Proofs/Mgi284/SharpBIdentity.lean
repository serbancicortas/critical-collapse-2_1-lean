module

public import CriticalCollapse.Proofs.Mgi284.H2GammaBar
public import CriticalCollapse.Proofs.Mgh1b296.Bootstrap
public import CriticalCollapse.Proofs.Mgp282.Calculus

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-PSI-SOURCE#sharp`, H4MG-CLOSE L178–183: the first
and second radial derivatives of B=r∂uγ̄ on the full Bondi domain have the
source formulas, derived from B2/B3 and the within-domain mixed derivatives. -/
theorem mgPsiSource_B_radial_identities {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) :
    let U := bondiImage D r a
    let gam := bondiGam D Ω r a
    let gb := bondiGamBar D r a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let B := sourceB U gb
    ∀ q ∈ U,
      partialV U B q = partialU U gb q + |Λ| * q.2 ^ 2 * partialU U gam q ∧
      partialV U (partialV U B) q =
        3 * |Λ| * q.2 * partialU U gam q +
        |Λ| * q.2 ^ 3 * X q ^ 2 * partialU U gam q +
        2 * |Λ| * gam q * q.2 ^ 3 * X q * partialV U w q := by
  dsimp only
  let U := bondiImage D r a
  let gam := bondiGam D Ω r a
  let gb := bondiGamBar D r a
  let X := bondiX D r φ a
  let w := bondiW D r φ a
  have hU := Mgh2292.bondiImage_uniqueDiffOn_full hΛ hd ha hDp hv
  have hg2 := mgH2_full_gamma_C2 hΛ hd ha hDp hv
  have hgu := (DoubleNull.contDiffOn_partialU (n := 1) hg2 hU).differentiableOn (by norm_num)
  have hgb2 := Mgh2292.fullBondi_gb_C2 hΛ hd ha hDp hv
  have hgbu := (DoubleNull.contDiffOn_partialU (n := 1) hgb2 hU).differentiableOn (by norm_num)
  have hgd := hg2.differentiableOn (by norm_num)
  have hX := (Mgh2292.fullBondi_w_X_C1 hΛ hd ha hDp hv).2.differentiableOn (by norm_num)
  have hφsource : ContDiffOn ℝ 2 φ (deltaP a) :=
    (hd.2.2.2.2.2.1.2.2.2.2.1.of_le (by exact_mod_cast hd.2.2.2.2.2.1.1)).mono hDp
  have hXu : ∀ q ∈ U, partialU U X q = partialV U w q :=
    mgH2_fullBondi_commute hΛ hd ha hDp hv hφsource
  have hcomm : ∀ q ∈ U, partialU U (partialV U gam) q = partialV U (partialU U gam) q :=
    mgH2_fullBondi_commute hΛ hd ha hDp hv (mgH2_gamma_source_C2 hΛ hd ha hDp hv)
  have hgr : EqOn (partialV U gam) (fun q => gam q * q.2 * X q ^ 2) U :=
    fun q hq => Mgh1b296.bondiGam_partialV_eq hΛ hd ha hDp hv hq
  have hgur : ∀ q ∈ U, partialV U (partialU U gam) q =
      partialU U gam q * q.2 * X q ^ 2 + 2 * gam q * q.2 * X q * partialV U w q := by
    intro q hq
    have hp := partialU_comp_real (hU q hq) (hasDerivAt_pow 2 (X q)) (hX q hq)
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at hp
    rw [← hcomm q hq,Calc.partialU_congr hgr hq,
      DoubleNull.partialU_mul (f := fun z => gam z * z.2) (g := fun z => X z ^ 2)
        (hU q hq) ((hgd q hq).mul differentiableWithinAt_snd) ((hX q hq).pow 2),
      DoubleNull.partialU_mul (f := gam) (g := fun z : ℝ × ℝ => z.2)
        (hU q hq) (hgd q hq) differentiableWithinAt_snd,
      radial_partialU (hU q hq),hp,hXu q hq]
    ring
  have hmixed := mgH2_gammaBar_mixed hΛ hd ha hDp hv
  have hbr : DifferentiableOn ℝ (partialV U (partialU U gb)) U := by
    intro q hq
    exact ((differentiableWithinAt_snd.const_mul |Λ|).mul (hgu q hq)).congr
      (fun p hp => (hmixed p hp).2) ((hmixed q hq).2)
  intro q hq
  constructor
  · rw [sourceB_partialV (hU q hq) (hgbu q hq),(hmixed q hq).2]
    ring
  · rw [sourceB_partialV_two hU hgbu hbr hq,
      Calc.partialV_congr (fun p hp => (hmixed p hp).2) hq,
      DoubleNull.partialV_mul (f := fun z : ℝ × ℝ => |Λ| * z.2) (g := partialU U gam)
        (hU q hq) (differentiableWithinAt_snd.const_mul |Λ|) (hgu q hq),
      GT03.partialV_const_mul |Λ| (hU q hq) differentiableWithinAt_snd,
      radial_partialV (hU q hq),(hmixed q hq).2,hgur q hq]
    ring

end CriticalCollapse.Mgi284
