module

public import CriticalCollapse.Proofs.Bnc238.Root
public import CriticalCollapse.Proofs.SmallSet2.Loc4S

/-! # BNC09-00: transversal regularity, including the closed edges

Source: L.133–136. The scalar radial
recovery is applied to the landed representation `φ = A[F] + S[N]`.
-/

@[expose] public section

namespace CriticalCollapse.Bnc255

open Set Loc4 Loc4b GtCt14 Abel SmallSet2.Unique Bnc238

/-- Graph node BNC09-00: a regular time partial
and a regular second radial partial supply the two missing derivative levels. -/
theorem bnc0900_upgrade_from_radial {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f D) (n : ℕ)
    (ht : ContDiffOn ℝ (n + 1 : ℕ) (partialV D f) D)
    (hrr : ContDiffOn ℝ n (partialU D (partialU D f)) D) :
    ContDiffOn ℝ (n + 2 : ℕ) f D := by
  have hrt : ContDiffOn ℝ n (partialV D (partialU D f)) D :=
    (Calc.contDiffOn_partialU hu ht).congr
      (fun p hp => Calc.partialV_partialU_comm hu hcl hf hp)
  have hr : ContDiffOn ℝ (n + 1 : ℕ) (partialU D f) D :=
    SmallSet2.loc4S_contDiffOn_of_partials hu
      ((Calc.contDiffOn_partialU hu hf).differentiableOn one_ne_zero) n hrr hrt
  exact SmallSet2.loc4S_contDiffOn_of_partials hu (hf.differentiableOn two_ne_zero)
    (n + 1) hr ht

/-- Graph node BNC09-00: for the centre solution,
the classical regularity of its time derivative yields `φ,ω ∈ C³`, `r ∈ C⁴`
on the whole closed triangle. The time regularity is the output of steps 2–4. -/
theorem bnc0900_transversal {Λ M t₀ δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14' M) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hrt : ContDiffOn ℝ 3 (partialV (deltaJ t₀ δ) X.1) (deltaJ t₀ δ))
    (hwt : ContDiffOn ℝ 2 (partialV (deltaJ t₀ δ) X.2.1) (deltaJ t₀ δ))
    (hft : ContDiffOn ℝ 2 (partialV (deltaJ t₀ δ) X.2.2) (deltaJ t₀ δ)) :
    ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ) := by
  let D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hcl := subset_closure_interior_deltaJ t₀ hδ
  have hm : 0 ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F)]
  have hd := (delta14'_spec hm hδ14).1
  have fix := classUJ_fixedPoint hΛ hδ hd (hF.of_le (by norm_num)) hMF hX
  have cr := hX.1
  have cw := hX.2.1
  have cf := hX.2.2.1
  have cr2 : ContDiffOn ℝ 2 X.1 D := cr.of_le (by norm_num)
  have cN := (ctxRepr_scalarEquation hδ hX).1
  have ca : ContDiffOn ℝ 3 (centreA F) D := Flat.flACm3_contDiffOn hδ hF
  have cp : ContDiffOn ℝ 2 (sideS (scalarSource t₀ δ X)) D :=
    (SideS3.gtCtS0_epd_positiveWidth hδ cN).1
  have ep : EqOn (sideS (scalarSource t₀ δ X)) (fun p => X.2.2 p - centreA F p) D := by
    intro p hp
    have e := fix.2.2 hp
    change X.2.2 p = centreA F p + sideS (scalarSource t₀ δ X) p at e
    linarith
  have ept : EqOn (partialV D (sideS (scalarSource t₀ δ X)))
      (fun p => partialV D X.2.2 p - partialV D (centreA F) p) D := by
    intro p hp
    rw [Calc.partialV_congr ep hp]
    exact partialV_sub hu (cf.differentiableOn two_ne_zero)
      (ca.differentiableOn (by norm_num)) hp
  have cpt : ContDiffOn ℝ 2 (partialV D (sideS (scalarSource t₀ δ X))) D :=
    (hft.sub (Calc.contDiffOn_partialV hu ca)).congr ept
  have ch : ContDiffOn ℝ 1 (fun p => scalarSource t₀ δ X p +
      partialV D (partialV D (sideS (scalarSource t₀ δ X))) p) D :=
    cN.add (Calc.contDiffOn_partialV hu cpt)
  have cpp : ContDiffOn ℝ 1
      (partialU D (partialU D (sideS (scalarSource t₀ δ X)))) D :=
    (ch.sub (contDiffOn_avgI (isCompact_deltaJ t₀ δ) (convex_deltaJ t₀ δ)
      (rhoStar_deltaJ t₀ δ) hu 1 1 ch)).congr (SmallSet2.loc4S_radialRecovery hδ cN).2
  have cp3 := bnc0900_upgrade_from_radial hu hcl cp 1 cpt cpp
  have cf3 : ContDiffOn ℝ 3 X.2.2 D := (ca.add cp3).congr fix.2.2
  have cHr : ContDiffOn ℝ 2 (radiusSource Λ X) D :=
    (contDiffOn_const.mul cw.exp).mul cr2
  have cHw : ContDiffOn ℝ 1 (lapseSource Λ t₀ δ X) D :=
    (((Calc.contDiffOn_partialV hu cf).pow 2).sub
      ((Calc.contDiffOn_partialU hu cf).pow 2)).add
        (contDiffOn_const.mul (cw.of_le (by norm_num)).exp)
  have ew : EqOn (partialU D (partialU D X.2.1))
      (fun p => partialV D (partialV D X.2.1) p + lapseSource Λ t₀ δ X p) D := by
    intro p hp
    have e := hX.2.2.2.2.2.2.1 p hp
    change _ - _ = lapseSource Λ t₀ δ X p at e
    linarith
  have er : EqOn (partialU D (partialU D X.1))
      (fun p => partialV D (partialV D X.1) p + radiusSource Λ X p) D := by
    intro p hp
    have e := hX.2.2.2.2.2.1 p hp
    change _ - _ = radiusSource Λ X p at e
    linarith
  exact ⟨cf3, bnc0900_upgrade_from_radial hu hcl cw 1 hwt
      (((Calc.contDiffOn_partialV hu hwt).add cHw).congr ew),
    bnc0900_upgrade_from_radial hu hcl cr2 2 hrt
      (((Calc.contDiffOn_partialV hu hrt).add cHr).congr er)⟩

end CriticalCollapse.Bnc255
