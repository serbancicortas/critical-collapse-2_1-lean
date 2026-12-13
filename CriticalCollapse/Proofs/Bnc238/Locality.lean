module

public import CriticalCollapse.Proofs.Bnc238.Lipschitz

/-!
# BNC09-00#corrector: locality on sub-triangles; `X_h`, `X` are fixed points on `Δ_{I₁}`

: on `Δ_{I′}`, `X_h = Σ(F_h)` and `X = Σ(F)` are the GT-CT-14 fixed points
`X_h = Φ₀(X_h) + (0,0,A[F_h])`, `X = Φ₀(X) + (0,0,A[F])` of the map on the sub-triangle.
The GT-CT-14 operators `D`, `S`, the radial average `R` and the within-domain partials only read
their arguments on the triangle (`Π(ρ,t) ⊂ Δ_J`), which gives the locality lemmas below.
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14 Abel SmallSet2.Unique

/-- `R = loc4R` reads `r` only on `Δ_J`. -/
theorem loc4R_congr {t₀ δ : ℝ} {r r' : ℝ × ℝ → ℝ} (h : EqOn r r' (deltaJ t₀ δ)) :
    EqOn (loc4R t₀ δ r) (loc4R t₀ δ r') (deltaJ t₀ δ) := by
  intro p hp
  unfold loc4R
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  exact Calc.partialU_congr h (rhoStar_deltaJ t₀ δ p hp s hs)

/-- On a sub-triangle `Δ_{I₁} ⊆ Δ_I`, the radial average computed on `Δ_{I₁}` agrees with the one
computed on `Δ_I` (for `r` differentiable on `Δ_I`). -/
theorem loc4R_subset {t₀ δ t₁ δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hsub : deltaJ t₁ δ₁ ⊆ deltaJ t₀ δ)
    {r : ℝ × ℝ → ℝ} (hr : DifferentiableOn ℝ r (deltaJ t₀ δ)) :
    EqOn (loc4R t₁ δ₁ r) (loc4R t₀ δ r) (deltaJ t₁ δ₁) := by
  intro p hp
  unfold loc4R
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  exact pd_subset hsub (uniqueDiffOn_deltaJ t₁ hδ₁) hr true (rhoStar_deltaJ t₁ δ₁ p hp s hs)

/-- The GT-CT-14 map only reads `X` on `Δ_J`. -/
theorem gtCt14Map_congr {Λ t₀ δ : ℝ} {F : ℝ → ℝ} {X X' : Triple}
    (h : EqOn X.1 X'.1 (deltaJ t₀ δ) ∧ EqOn X.2.1 X'.2.1 (deltaJ t₀ δ) ∧
      EqOn X.2.2 X'.2.2 (deltaJ t₀ δ)) :
    EqOn (gtCt14Map Λ t₀ δ F X).1 (gtCt14Map Λ t₀ δ F X').1 (deltaJ t₀ δ) ∧
      EqOn (gtCt14Map Λ t₀ δ F X).2.1 (gtCt14Map Λ t₀ δ F X').2.1 (deltaJ t₀ δ) ∧
      EqOn (gtCt14Map Λ t₀ δ F X).2.2 (gtCt14Map Λ t₀ δ F X').2.2 (deltaJ t₀ δ) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hR := loc4R_congr (t₀ := t₀) (δ := δ) h1
  have eHr : EqOn (radiusSource Λ X') (radiusSource Λ X) (deltaJ t₀ δ) := fun q hq => by
    simp only [radiusSource, h1 hq, h2 hq]
  have eHw : EqOn (lapseSource Λ t₀ δ X') (lapseSource Λ t₀ δ X) (deltaJ t₀ δ) := fun q hq => by
    simp only [lapseSource]
    rw [h2 hq, Calc.partialU_congr h3 hq, Calc.partialV_congr h3 hq]
  have eN : EqOn (scalarSource t₀ δ X') (scalarSource t₀ δ X) (deltaJ t₀ δ) := fun q hq => by
    simp only [scalarSource]
    rw [hR hq, Calc.partialU_congr hR hq, Calc.partialV_congr hR hq,
      Calc.partialU_congr h3 hq, Calc.partialV_congr h3 hq]
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · change p.1 + sideD (radiusSource Λ X) p = p.1 + sideD (radiusSource Λ X') p
    rw [D1K0.sideD_congr_on eHr hp]
  · change sideD (lapseSource Λ t₀ δ X) p = sideD (lapseSource Λ t₀ δ X') p
    rw [D1K0.sideD_congr_on eHw hp]
  · change centreA F p + sideS (scalarSource t₀ δ X) p =
      centreA F p + sideS (scalarSource t₀ δ X') p
    rw [sideS_congr eN hp]

/-- (with GT-CT-14): a member of the GT-CT-14 solution class on `Δ_{J}` with
datum `G ∈ C²(J)`, `4(1+|Λ|+‖G‖²_{C²}) ≤ M`, `δ ≤ δ₁₄(M)`, is a fixed point `X = Φ(X)` of the
GT-CT-14 map on `Δ_J`. -/
theorem classUJ_fixedPoint {Λ : ℝ} (hΛ : Λ < 0) {M : ℝ} {t₀ δ : ℝ}
    (hδ : 0 < δ) (hδ14 : δ ≤ delta14 M) {G : ℝ → ℝ} (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀ + δ)))
    (hMG : 4 * (1 + |Λ| + fC2Norm t₀ δ G ^ 2) ≤ M) {X : Triple} (hX : X ∈ classUJ Λ G t₀ δ) :
    EqOn X.1 (gtCt14Map Λ t₀ δ G X).1 (deltaJ t₀ δ) ∧
      EqOn X.2.1 (gtCt14Map Λ t₀ δ G X).2.1 (deltaJ t₀ δ) ∧
      EqOn X.2.2 (gtCt14Map Λ t₀ δ G X).2.2 (deltaJ t₀ δ) := by
  have hM : 4 * (1 + |Λ|) ≤ M := by nlinarith [sq_nonneg (fC2Norm t₀ δ G)]
  obtain ⟨-, -, H⟩ := GtCt14e.gtCt14 Λ hΛ M hM
  obtain ⟨S, hS, -⟩ := H t₀ δ hδ hδ14
  obtain ⟨-, hfix, -, huniq, -⟩ := hS G hG hMG
  obtain ⟨u1, u2, u3⟩ := huniq X hX
  obtain ⟨c1, c2, c3⟩ := gtCt14Map_congr (F := G) (Λ := Λ) ⟨u1, u2, u3⟩
  exact ⟨fun p hp => (u1 hp).trans ((hfix.1 hp).trans (c1 hp).symm),
    fun p hp => (u2 hp).trans ((hfix.2.1 hp).trans (c2 hp).symm),
    fun p hp => (u3 hp).trans ((hfix.2.2 hp).trans (c3 hp).symm)⟩

/-- The linearised map `DΦ₀_X` computed on a sub-triangle `Δ_{I₁} ⊆ Δ_I` agrees there with the
one computed on `Δ_I` (for `X, Y ∈ C³ × C² × C²(Δ_I)`). -/
theorem linPhi0_subset {Λ t₀ δ t₁ δ₁ : ℝ} (hδ : 0 < δ) (hδ₁ : 0 < δ₁)
    (hsub : deltaJ t₁ δ₁ ⊆ deltaJ t₀ δ) {X Y : Triple}
    (hX : ContDiffOn ℝ 3 X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ))
    (hY : ContDiffOn ℝ 3 Y.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Y.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Y.2.2 (deltaJ t₀ δ)) :
    EqOn (linPhi0 Λ t₁ δ₁ X Y).1 (linPhi0 Λ t₀ δ X Y).1 (deltaJ t₁ δ₁) ∧
      EqOn (linPhi0 Λ t₁ δ₁ X Y).2.1 (linPhi0 Λ t₀ δ X Y).2.1 (deltaJ t₁ δ₁) ∧
      EqOn (linPhi0 Λ t₁ δ₁ X Y).2.2 (linPhi0 Λ t₀ δ X Y).2.2 (deltaJ t₁ δ₁) := by
  set D := deltaJ t₀ δ with hD
  set D' := deltaJ t₁ δ₁ with hD'
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hu' : UniqueDiffOn ℝ D' := uniqueDiffOn_deltaJ t₁ hδ₁
  have dφX : DifferentiableOn ℝ X.2.2 D := hX.2.2.differentiableOn (by norm_num)
  have dφY : DifferentiableOn ℝ Y.2.2 D := hY.2.2.differentiableOn (by norm_num)
  have hRX : ContDiffOn ℝ 2 (loc4R t₀ δ X.1) D := (loc4Prod_R t₀ hδ 2 hX.1).1
  have hRY : ContDiffOn ℝ 2 (loc4R t₀ δ Y.1) D := (loc4Prod_R t₀ hδ 2 hY.1).1
  have eRX := loc4R_subset hδ₁ hsub (hX.1.differentiableOn (by norm_num))
  have eRY := loc4R_subset hδ₁ hsub (hY.1.differentiableOn (by norm_num))
  have sub1 : ∀ {f : ℝ × ℝ → ℝ}, DifferentiableOn ℝ f D → ∀ q ∈ D',
      partialU D' f q = partialU D f q := fun hf q hq => pd_subset hsub hu' hf true hq
  have sub2 : ∀ {f : ℝ × ℝ → ℝ}, DifferentiableOn ℝ f D → ∀ q ∈ D',
      partialV D' f q = partialV D f q := fun hf q hq => pd_subset hsub hu' hf false hq
  have dRX : DifferentiableOn ℝ (loc4R t₀ δ X.1) D := hRX.differentiableOn (by norm_num)
  have dRY : DifferentiableOn ℝ (loc4R t₀ δ Y.1) D := hRY.differentiableOn (by norm_num)
  have eLap : EqOn (linLapseSource Λ t₁ δ₁ X Y) (linLapseSource Λ t₀ δ X Y) D' := fun q hq => by
    simp only [linLapseSource]
    rw [sub1 dφX q hq, sub2 dφX q hq, sub1 dφY q hq, sub2 dφY q hq]
  have eSc : EqOn (linScalarSource t₁ δ₁ X Y) (linScalarSource t₀ δ X Y) D' := fun q hq => by
    simp only [linScalarSource]
    rw [Calc.partialU_congr eRX hq, Calc.partialV_congr eRX hq, Calc.partialU_congr eRY hq,
      Calc.partialV_congr eRY hq, eRX hq, eRY hq, sub1 dRX q hq, sub2 dRX q hq,
      sub1 dRY q hq, sub2 dRY q hq, sub1 dφX q hq, sub2 dφX q hq, sub1 dφY q hq,
      sub2 dφY q hq]
  refine ⟨fun p _ => rfl, fun p hp => ?_, fun p hp => ?_⟩
  · exact D1K0.sideD_congr_on (t₀ := t₁) (δ := δ₁) eLap hp
  · exact sideS_congr (t₀ := t₁) (δ := δ₁) eSc hp

end CriticalCollapse.Bnc238
