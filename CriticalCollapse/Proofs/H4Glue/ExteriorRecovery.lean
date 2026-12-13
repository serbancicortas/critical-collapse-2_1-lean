module

public import CriticalCollapse.Proofs.H4Glue.FourthExtraction

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set

/-- Graph node H4-EXT (H4-CHECK L240–246): the dominated transport
integral supplies one derivative of the second jet of sqrt(r)*phi_V.
This recovers C4 scalar regularity from C3 scalar regularity, including
the one-sided endpoints, without assuming the conclusion. -/
theorem h4Ext_recover_fourth {a b : ℝ} {s f H : ℝ → ℝ}
    (hab : a < b) (hs : ContDiffOn ℝ 3 s (Icc a b))
    (hf : ContDiffOn ℝ 3 f (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < s x)
    (hH : ContinuousOn H (Icc a b))
    (hD : ∀ x ∈ Icc a b,
      HasDerivWithinAt
        (iteratedDerivWithin 2 (fun v => s v*derivWithin f (Icc a b) v) (Icc a b))
        (H x) (Icc a b) x) :
    ContDiffOn ℝ 4 f (Icc a b) ∧
    ContinuousOn (iteratedDerivWithin 4 f (Icc a b)) (Icc a b) ∧
    (∀ x ∈ Icc a b,
      iteratedDerivWithin 4 f (Icc a b) x = (s x)⁻¹*
        (H x-3*iteratedDerivWithin 1 s (Icc a b) x*iteratedDerivWithin 3 f (Icc a b) x-
          3*iteratedDerivWithin 2 s (Icc a b) x*iteratedDerivWithin 2 f (Icc a b) x-
          iteratedDerivWithin 3 s (Icc a b) x*derivWithin f (Icc a b) x)) := by
  let J := Icc a b
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hab
  let G := iteratedDerivWithin 2 (fun v => s v*derivWithin f J v) J
  have hG : ContDiffOn ℝ 1 G J := by
    apply (contDiffOn_one_iff_derivWithin hJ).2
    refine ⟨fun x hx => (hD x hx).differentiableWithinAt,?_⟩
    exact hH.congr (fun x hx => (hD x hx).derivWithin (hJ x hx))
  have hsD : ContDiffOn ℝ 2 (derivWithin s J) J := hs.derivWithin hJ (by norm_num)
  have hfD : ContDiffOn ℝ 2 (derivWithin f J) J := hf.derivWithin hJ (by norm_num)
  have hs1 : ContDiffOn ℝ 1 (iteratedDerivWithin 1 s J) J := by
    simpa only [iteratedDerivWithin_one] using hsD.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hs2 : ContDiffOn ℝ 1 (iteratedDerivWithin 2 s J) J := by
    simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_one,iteratedDerivWithin_zero] using
      hsD.derivWithin hJ (show (1 : WithTop ℕ∞)+1 ≤ 2 by norm_num)
  have hf1 : ContDiffOn ℝ 1 (derivWithin f J) J := hfD.of_le (by norm_num)
  have hf2 : ContDiffOn ℝ 1 (iteratedDerivWithin 2 f J) J := by
    simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_one,iteratedDerivWithin_zero] using
      hfD.derivWithin hJ (show (1 : WithTop ℕ∞)+1 ≤ 2 by norm_num)
  have hL : ContDiffOn ℝ 1
      (fun x => (s x)⁻¹*(G x-
        2*iteratedDerivWithin 1 s J x*iteratedDerivWithin 2 f J x-
        iteratedDerivWithin 2 s J x*derivWithin f J x)) J :=
    ((hs.of_le (by norm_num)).inv (fun x hx => (hpos x hx).ne')).mul
      ((hG.sub ((contDiffOn_const.mul hs1).mul hf2)).sub (hs2.mul hf1))
  have hEq : EqOn (iteratedDerivWithin 3 f J)
      (fun x => (s x)⁻¹*(G x-
        2*iteratedDerivWithin 1 s J x*iteratedDerivWithin 2 f J x-
        iteratedDerivWithin 2 s J x*derivWithin f J x)) J := by
    intro x hx
    have hfD : ContDiffOn ℝ 2 (derivWithin f J) J := hf.derivWithin hJ (by norm_num)
    have hprod := iteratedDerivWithin_mul (n := 2) hx hJ
      ((hs.of_le (by norm_num)) x hx)
      (hfD x hx)
    change G x = _ at hprod
    norm_num [Finset.sum_range_succ,← iteratedDerivWithin_succ',
      iteratedDerivWithin_one] at hprod
    dsimp only [G] at hprod
    change iteratedDerivWithin 3 f J x = _
    field_simp [(hpos x hx).ne']
    dsimp only [G]
    simp only [iteratedDerivWithin_one]
    nlinarith only [hprod]
  have hf4 : ContDiffOn ℝ 4 f J :=
    (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hJ).2
      ⟨hf,hL.congr hEq⟩
  refine ⟨hf4,hf4.continuousOn_iteratedDerivWithin (by norm_num) hJ,?_⟩
  intro x hx
  have htop := h4Rii_fourth_identity hab hx (hs x hx) (hf4 x hx)
  have htopD := (hD x hx).derivWithin (hJ x hx)
  rw [show (3:ℕ) = 2+1 from rfl,iteratedDerivWithin_succ] at htop
  change derivWithin G J x = H x at htopD
  change derivWithin G J x = _ at htop
  rw [htopD] at htop
  field_simp [(hpos x hx).ne']
  nlinarith only [htop]

end CriticalCollapse.H4Glue
