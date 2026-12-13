module

public import CriticalCollapse.Proofs.RiiOwnerA.RadiusProduct

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull Riixi300

/-- Graph node P:main-proposition-region-ii#improve-A4-dvr (arXiv v1 L.1675–1688):
actual source fields satisfy the relative outgoing-radius estimate on a closed
horizontal slice once the A3 and preliminary source bounds have been supplied.
The constants and smallness conditions are explicit for the uniform wrapper. -/
theorem outgoing_radius_relative_on_slice {c Λ uIn uTilde vTilde A Cr Cg : ℝ}
    (hc : c ≠ 0) (hc0 : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hA : 0 ≤ A) (hCr : 0 ≤ Cr) (hCg : 0 ≤ Cg)
    (hTilde : (uTilde, vTilde) ∈ regionII c Λ uIn)
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsub : regionIIBootXi c Λ uIn uTilde vTilde ⊆ D)
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hData : HasCurveCData c Λ uIn D A Ω2 r φ)
    (hpos : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde, 0 < partialV D r p)
    (hrad : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
      |r p + p.1 / 2| ≤ Cr * |p.1| ^ (c ^ 2 + 2))
    (hgam : ∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
      ∃ e : ℝ, |e| ≤ Cg * |p.1| ^ (2 - alphaC c) ∧
        Model2.renormLapse D Ω2 r p =
          ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) +
            |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ * (1 + e))
    {p : ℝ × ℝ} (hp : p ∈ regionIIBootXi c Λ uIn uTilde vTilde)
    (hX1 : |p.1| ≤ 1) (hAsmall : A * |p.1| ^ (2 - alphaC c) ≤ 1 / 4)
    (hsmall : (4 * (A + 1 / (2 * (c ^ 2 + 2))) +
      2 * (c ^ 2 + 2) * (Cg * (1 / 2 + Cr) + Cr) / (2 - alphaC c)) *
      |p.1| ^ (2 - alphaC c) ≤ 1) :
    ∃ e : ℝ,
      |e| ≤ (2 * (4 * (A + 1 / (2 * (c ^ 2 + 2))) +
        2 * (c ^ 2 + 2) * (Cg * (1 / 2 + Cr) + Cr) / (2 - alphaC c))) *
        |p.1| ^ (2 - alphaC c) ∧
      partialV D r p = dvRA c Λ p * (1 + e) := by
  let E := regionIIBootXi c Λ uIn uTilde vTilde
  let R := regionII c Λ uIn
  let s := uCurve c Λ p.2
  let β := 2 - alphaC c
  let γ := Model2.renormLapse D Ω2 r
  let g : ℝ × ℝ → ℝ := fun z =>
    ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |z.2| ^ (c ^ 2) * |z.1| ^ (-c ^ 2) +
      |Λ| / (4 * (c ^ 2 + 2)) * |z.1| ^ 2)⁻¹
  let G := 4 * (c ^ 2 + 2) / |Λ|
  let B := 2 * (c ^ 2 + 2) * (Cg * (1 / 2 + Cr) + Cr)
  let A₀ := 4 * (A + 1 / (2 * (c ^ 2 + 2)))
  have hβ : 0 < β := sub_pos.mpr (RiiX2.regionAlpha_lt_two (sq_pos_of_ne_zero hc) hc1)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hG : 0 < G := by dsimp [G]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hs : s < 0 := xi_uCurve_neg_of_neg hc hΛ hp.1.2.2.2
  have has : p.1 ≤ s :=
    (xi_vCurve_le_iff_le_uCurve hc hΛ hp.1.2.1 hp.1.2.2.2).1 hp.1.2.2.1
  have hmapE : MapsTo (fun t => (t, p.2)) (Icc p.1 s) E := fun t ht =>
    A3g306.mem_regionIIBootXi_slice hc hΛ hTilde hp ⟨hp.2.1.trans ht.1, ht.2⟩
  have hmapD : MapsTo (fun t => (t, p.2)) (Icc p.1 s) D := fun _ ht => hsub (hmapE ht)
  have hmapR : MapsTo (fun t => (t, p.2)) (Icc p.1 s) R := fun _ ht => (hmapE ht).1
  have hsE := hmapE ⟨has, le_rfl⟩
  have hvc : vCurve c Λ s = p.2 := Riid288.vCurve_uCurve (sq_pos_of_ne_zero hc) hΛ hp.1.2.2.2
  have hsC : (s, p.2) ∈ curveC c Λ uIn :=
    Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hsE.1.1, hs⟩, hvc.symm⟩
  have hspow : |s| ^ β ≤ |p.1| ^ β := by
    apply Real.rpow_le_rpow (abs_nonneg s) _ hβ.le
    rw [abs_of_neg hs, abs_of_neg hp.1.2.1]
    linarith
  have hCdata := (hData (s, p.2) hsC).2.2.2.2.2.2.1
  have hClo : 1 / 4 ≤ partialV D r (s, p.2) := by
    have H := (abs_le.mp hCdata).1
    have H' := mul_le_mul_of_nonneg_left hspow hA
    change A * |s| ^ β ≤ A * |p.1| ^ β at H'
    linarith
  have hdaC : dvRA c Λ (s, p.2) = 1 / 2 + 1 / (2 * (c ^ 2 + 2)) * |s| ^ β := by
    rw [← hvc]
    exact Rii295.dvRA_on_curveC hc hΛ.ne hs
  have hdaClo : 1 / 4 ≤ dvRA c Λ (s, p.2) := by
    rw [hdaC]
    have H : 0 ≤ 1 / (2 * (c ^ 2 + 2)) * |s| ^ β := by positivity
    linarith
  have hCdiff : |partialV D r (s, p.2) - dvRA c Λ (s, p.2)| ≤
      (A + 1 / (2 * (c ^ 2 + 2))) * |s| ^ β := by
    calc
      _ = |(partialV D r (s, p.2) - 1 / 2) - (dvRA c Λ (s, p.2) - 1 / 2)| := by congr 1; ring
      _ ≤ |partialV D r (s, p.2) - 1 / 2| + |dvRA c Λ (s, p.2) - 1 / 2| := abs_sub ..
      _ ≤ A * |s| ^ β + (1 / (2 * (c ^ 2 + 2))) * |s| ^ β := by
        rw [hdaC, add_sub_cancel_left,
          abs_of_nonneg (show 0 ≤ 1 / (2 * (c ^ 2 + 2)) * |s| ^ β by positivity)]
        exact add_le_add hCdata le_rfl
      _ = _ := by ring
  have hboundary : |Real.log (partialV D r (s, p.2) / dvRA c Λ (s, p.2))| ≤ A₀ * |s| ^ β := by
    have H := (abs_log_ratio_le (by norm_num : (0 : ℝ) < 1 / 4) hClo hdaClo).trans
      (mul_le_mul_of_nonneg_left hCdiff (by norm_num : (0 : ℝ) ≤ (1 / 4)⁻¹))
    norm_num only [one_div, inv_inv] at H
    simpa only [A₀, mul_assoc, one_div] using H
  have hr3 : ContDiffOn ℝ 3 r D := hSol.2.2.2.1
  have hv1 : ContDiffOn ℝ 1 (partialV D r) D :=
    contDiffOn_partialV (hr3.of_le (by norm_num)) hSol.2.1
  have hpair : ContinuousOn (fun t : ℝ => (t, p.2)) (Icc p.1 s) :=
    continuous_id.prodMk continuous_const |>.continuousOn
  have hvC := hv1.continuousOn.comp hpair hmapD
  have hrC := hr3.continuousOn.comp hpair hmapD
  have hΩC := hSol.2.2.1.continuousOn.comp hpair hmapD
  have hγC : ContinuousOn (fun t => γ (t, p.2)) (Icc p.1 s) :=
    hΩC.div hvC (fun t ht => (hpos _ (hmapE ht)).ne')
  have hda : ContDiffOn ℝ 1 (dvRA c Λ) R := Rii283.dvRA_contDiffOn
  have hdaCont := hda.continuousOn.comp hpair hmapR
  have hfCont : ContinuousOn (fun t => Real.log (partialV D r (t, p.2) / dvRA c Λ (t, p.2)))
      (Icc p.1 s) :=
    (hvC.div hdaCont (fun _ _ => Phias301.dvRA_pos.ne')).log
      (fun t ht => (div_pos (hpos _ (hmapE ht)) Phias301.dvRA_pos).ne')
  have hdenpos : ∀ t ∈ Icc p.1 s,
      0 < (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |t| ^ (-c ^ 2) +
        |Λ| / (4 * (c ^ 2 + 2)) * |t| ^ 2 := by
    intro t ht
    have ht0 : t < 0 := ht.2.trans_lt hs
    have hv0 : 0 < |p.2| := abs_pos.mpr hp.1.2.2.2.ne
    have hx0 : 0 < |t| := abs_pos.mpr ht0.ne
    positivity
  have hgC : ContinuousOn (fun t => g (t, p.2)) (Icc p.1 s) := by
    have hcP : ContinuousOn (fun t : ℝ => |t| ^ (-c ^ 2)) (Icc p.1 s) :=
      continuous_abs.continuousOn.rpow_const (fun t ht => Or.inl (abs_ne_zero.mpr (ht.2.trans_lt hs).ne))
    exact ((continuousOn_const.mul hcP).add (continuousOn_const.mul (continuous_abs.pow 2).continuousOn)).inv₀
      (fun t ht => (hdenpos t ht).ne')
  let d : ℝ → ℝ := fun t => Λ / 2 * (γ (t, p.2) * r (t, p.2) - g (t, p.2) * (-t / 2))
  have hdC : ContinuousOn d (Icc p.1 s) :=
    continuousOn_const.mul ((hγC.mul hrC).sub (hgC.mul (continuous_id.neg.div_const 2).continuousOn))
  have hd : ∀ t ∈ Icc p.1 s,
      HasDerivWithinAt (fun t => Real.log (partialV D r (t, p.2) / dvRA c Λ (t, p.2)))
        (d t) (Icc p.1 s) t := by
    intro t ht
    have htD := hmapD ht
    have hdv := (hv1.differentiableOn one_ne_zero _ htD).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_id t (Icc p.1 s)).prodMk (hasDerivWithinAt_const t (Icc p.1 s) p.2)) hmapD
    have hdv' : HasDerivWithinAt (fun t => partialV D r (t, p.2))
        (partialU D (partialV D r) (t, p.2)) (Icc p.1 s) t := hdv
    have hlogv := hdv'.log (hpos _ (hmapE ht)).ne'
    have heq : partialU D (partialV D r) (t, p.2) / partialV D r (t, p.2) =
        Λ / 2 * γ (t, p.2) * r (t, p.2) := by
      have hw := (hSol.2.2.2.2.2.2 _ htD).2.1
      dsimp [γ, Model2.renormLapse]
      field_simp [(hpos _ (hmapE ht)).ne']
      nlinarith only [hw]
    rw [heq] at hlogv
    have hloga : DifferentiableOn ℝ (fun z => Real.log (dvRA c Λ z)) R :=
      (hda.log (fun _ _ => Phias301.dvRA_pos.ne')).differentiableOn one_ne_zero
    have hdaD := (hloga _ (hmapR ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_id t (Icc p.1 s)).prodMk (hasDerivWithinAt_const t (Icc p.1 s) p.2)) hmapR
    have hdaD' : HasDerivWithinAt (fun t => Real.log (dvRA c Λ (t, p.2)))
        (partialU R (fun z => Real.log (dvRA c Λ z)) (t, p.2)) (Icc p.1 s) t := hdaD
    rw [approximate_outgoing_log_derivative hc hΛ (hmapR ht)] at hdaD'
    convert (hlogv.sub hdaD').congr
      (fun z hz => Real.log_div (hpos _ (hmapE hz)).ne' Phias301.dvRA_pos.ne')
      (Real.log_div (hpos _ (hmapE ht)).ne' Phias301.dvRA_pos.ne') using 1
    dsimp [d, g]
    ring
  have hb : ∀ t ∈ Icc p.1 s, |d t| ≤ B * |t| ^ (β - 1) := by
    intro t ht
    have htE := hmapE ht
    have ht0 : t < 0 := ht.2.trans_lt hs
    have hx : 0 < |t| := abs_pos.mpr ht0.ne
    have hx1 : |t| ≤ 1 := by rw [abs_of_neg ht0]; rw [abs_of_neg hp.1.2.1] at hX1; linarith [ht.1]
    obtain ⟨e, he, hγe⟩ := hgam _ htE
    have hg0 : 0 ≤ g (t, p.2) := (inv_pos.mpr (hdenpos t ht)).le
    have hgG : g (t, p.2) ≤ G * |t| ^ (-2 : ℝ) := by
      have hx2 : 0 < |Λ| / (4 * (c ^ 2 + 2)) * |t| ^ 2 := by positivity
      have hle : |Λ| / (4 * (c ^ 2 + 2)) * |t| ^ 2 ≤
          (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |t| ^ (-c ^ 2) +
          |Λ| / (4 * (c ^ 2 + 2)) * |t| ^ 2 := le_add_of_nonneg_left (by positivity)
      have H := inv_anti₀ hx2 hle
      apply H.trans_eq
      rw [mul_inv_rev, inv_div, Real.rpow_neg (abs_nonneg t), Real.rpow_two]
      dsimp [G]
      ring
    have hβq : β ≤ c ^ 2 + 1 := by dsimp [β, alphaC]; nlinarith [sq_nonneg (c ^ 2)]
    have H := radius_lapse_product_error hx hx1 (sq_nonneg c) hβq hCr hCg hG.le hg0 hgG
      (by simpa only [abs_of_neg ht0, neg_div, sub_neg_eq_add] using hrad _ htE) he hγe
    dsimp [d]
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ |Λ| / 2 by positivity)
    convert H' using 1
    all_goals dsimp [B, G]
    all_goals rw [abs_of_neg ht0]
    all_goals field_simp
    all_goals ring
  exact (relative_error_of_log_derivative has hs hβ hB hA₀
    (fun t ht => hpos _ (hmapE ht)) (fun _ _ => Phias301.dvRA_pos)
    hfCont hdC hd hb hboundary hsmall).2

end CriticalCollapse.RiiOwnerA
