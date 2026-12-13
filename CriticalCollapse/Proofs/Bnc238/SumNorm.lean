module

public import CriticalCollapse.Proofs.Bnc238.AsmCorrector

/-!
# BNC09-00#corrector: the source sum norm (fix after)

 uses the norm
`‖Z‖ = ‖∂³Z_r‖ + ‖∂²Z_ω‖ + ‖∂²Z_φ‖`, landed as `topTripleDistance D Z 0` (sum of the exact
top-order seminorms `fieldOrderNorm`). This file relates it to the max-jet norm `TripleDist`
on the class `𝒱` (where the lower jets are controlled by the top ones), proves its
subadditivity, and restates the linear contraction (R1) and the data term (R2) in it.
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14 Abel SmallSet2.Unique _root_.CriticalCollapse.Inv Loc4D3

/-- The coordinate letter of `pd D b` (`true = ∂_ρ`, `false = ∂_t`). -/
def bdir (b : Bool) : Fin 2 := if b then 0 else 1

theorem pd_eq_dirD_bdir (D : Set (ℝ × ℝ)) (b : Bool) (f : ℝ × ℝ → ℝ) :
    pd D b f = dirD D (coordDir (bdir b)) f := by
  cases b <;> rfl

theorem fieldPartial_snoc_pd {D : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ D) {n : ℕ}
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ (n + 1 : ℕ) g D) {p : ℝ × ℝ} (hp : p ∈ D)
    (w : Fin n → Fin 2) (b : Bool) :
    fieldPartial (n + 1) D g p (Fin.snoc w (bdir b) : Fin (n + 1) → Fin 2) =
      fieldPartial n D (pd D b g) p w := by
  rw [fieldPartial_succ_right hs hg hp, Fin.snoc_last, Fin.init_snoc, pd_eq_dirD_bdir]

/-- Every ordered third partial is bounded by the exact third-order seminorm. -/
theorem abs_pd3_le_fieldOrderNorm {D : Set (ℝ × ℝ)} (hD : IsCompact D) (hs : UniqueDiffOn ℝ D)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) {p : ℝ × ℝ} (hp : p ∈ D) (b₁ b₂ b₃ : Bool) :
    |pd D b₁ (pd D b₂ (pd D b₃ f)) p| ≤ fieldOrderNorm 3 D f := by
  have c2 : ContDiffOn ℝ (1 + 1 : ℕ) (pd D b₃ f) D :=
    pd_contDiffOn hs (n := 2) (by exact_mod_cast hf) b₃
  have c1 : ContDiffOn ℝ (0 + 1 : ℕ) (pd D b₂ (pd D b₃ f)) D :=
    pd_contDiffOn hs (n := 1) c2 b₂
  have e : pd D b₁ (pd D b₂ (pd D b₃ f)) p = fieldPartial 3 D f p
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Fin 2) (bdir b₁) : Fin 1 → Fin 2)
        (bdir b₂) : Fin 2 → Fin 2) (bdir b₃) : Fin 3 → Fin 2) := by
    rw [fieldPartial_snoc_pd hs (n := 2) (by exact_mod_cast hf) hp,
      fieldPartial_snoc_pd hs (n := 1) c2 hp, fieldPartial_snoc_pd hs (n := 0) c1 hp]
    simp [fieldPartial]
  rw [e]
  exact abs_fieldPartial_le_orderNorm hD hs hf hp _

/-- Every ordered second partial is bounded by the exact second-order seminorm. -/
theorem abs_pd2_le_fieldOrderNorm {D : Set (ℝ × ℝ)} (hD : IsCompact D) (hs : UniqueDiffOn ℝ D)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ D) (b₁ b₂ : Bool) :
    |pd D b₁ (pd D b₂ f) p| ≤ fieldOrderNorm 2 D f := by
  have c1 : ContDiffOn ℝ (0 + 1 : ℕ) (pd D b₂ f) D :=
    pd_contDiffOn hs (n := 1) (by exact_mod_cast hf) b₂
  have e : pd D b₁ (pd D b₂ f) p = fieldPartial 2 D f p
      (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Fin 2) (bdir b₁) : Fin 1 → Fin 2)
        (bdir b₂) : Fin 2 → Fin 2) := by
    rw [fieldPartial_snoc_pd hs (n := 1) (by exact_mod_cast hf) hp,
      fieldPartial_snoc_pd hs (n := 0) c1 hp]
    simp [fieldPartial]
  rw [e]
  exact abs_fieldPartial_le_orderNorm hD hs hf hp _

/-- The source sum norm of a triple, unfolded. -/
theorem topTripleDistance_zero (D : Set (ℝ × ℝ)) (Z : Triple) :
    topTripleDistance D Z zeroTriple =
      fieldOrderNorm 3 D Z.1 + fieldOrderNorm 2 D Z.2.1 + fieldOrderNorm 2 D Z.2.2 := by
  unfold topTripleDistance zeroTriple
  simp only [sub_zero]

theorem topTripleDistance_zero_nonneg (D : Set (ℝ × ℝ)) (Z : Triple) :
    0 ≤ topTripleDistance D Z zeroTriple := by
  rw [topTripleDistance_zero]
  have := fieldOrderNorm_nonneg 3 D Z.1
  have := fieldOrderNorm_nonneg 2 D Z.2.1
  have := fieldOrderNorm_nonneg 2 D Z.2.2
  linarith

/-- On `𝒱`, the max-jet norm is bounded by the source sum norm (the lower jets vanish on `Γ`
and are controlled by the top jets, `δ ≤ 2`). -/
theorem tripleDist_of_sumNorm_V {t₀ δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) {Z : Triple}
    (cZ : ContDiffOn ℝ 3 Z.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Z.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Z.2.2 (deltaJ t₀ δ))
    (hZV : Z ∈ LocBnc149.bnc0900ClassV (deltaJ t₀ δ)) :
    TripleDist (deltaJ t₀ δ) Z zeroTriple (topTripleDistance (deltaJ t₀ δ) Z zeroTriple) := by
  have hD := isCompact_deltaJ t₀ δ
  have hs := uniqueDiffOn_deltaJ t₀ hδ
  rw [topTripleDistance_zero]
  have n1 := fieldOrderNorm_nonneg 3 (deltaJ t₀ δ) Z.1
  have n2 := fieldOrderNorm_nonneg 2 (deltaJ t₀ δ) Z.2.1
  have n3 := fieldOrderNorm_nonneg 2 (deltaJ t₀ δ) Z.2.2
  refine ⟨?_, ?_, ?_⟩
  · refine jetDist3_of_top hδ hδ2 cZ.1 (fun t ht => ?_) (fun p hp d₁ d₂ d₃ => ?_)
    · obtain ⟨a, b, -, c, -⟩ := hZV.1 t ht
      exact ⟨a, b, c⟩
    · exact (abs_pd3_le_fieldOrderNorm hD hs cZ.1 hp d₁ d₂ d₃).trans (by linarith)
  · refine jetDist2_of_top hδ hδ2 cZ.2.1 (fun t ht => ?_) (fun p hp d₁ d₂ => ?_)
    · obtain ⟨a, b, -⟩ := hZV.2.1 t ht
      exact ⟨a, b⟩
    · exact (abs_pd2_le_fieldOrderNorm hD hs cZ.2.1 hp d₁ d₂).trans (by linarith)
  · refine jetDist2_of_top hδ hδ2 cZ.2.2 (fun t ht => hZV.2.2 t ht) (fun p hp d₁ d₂ => ?_)
    exact (abs_pd2_le_fieldOrderNorm hD hs cZ.2.2 hp d₁ d₂).trans (by linarith)

/-- The source sum norm is at most three times the max-jet norm (`GtCt14.topTripleDistance_le`). -/
theorem sumNorm_le_three {t₀ δ ε : ℝ} (hδ : 0 < δ) {Z : Triple}
    (cZ : ContDiffOn ℝ 3 Z.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Z.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Z.2.2 (deltaJ t₀ δ)) (hε : 0 ≤ ε)
    (h : TripleDist (deltaJ t₀ δ) Z zeroTriple ε) :
    topTripleDistance (deltaJ t₀ δ) Z zeroTriple ≤ 3 * ε :=
  topTripleDistance_le (uniqueDiffOn_deltaJ t₀ hδ) hε cZ
    ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const⟩ h

theorem fieldOrderNorm_add3_le {D : Set (ℝ × ℝ)} (hD : IsCompact D) (hs : UniqueDiffOn ℝ D)
    {k : ℕ} {f a b c : ℝ × ℝ → ℝ} (ca : ContDiffOn ℝ k a D) (cb : ContDiffOn ℝ k b D)
    (cc : ContDiffOn ℝ k c D) (h : EqOn f (fun q => a q + b q + c q) D) :
    fieldOrderNorm k D f ≤ fieldOrderNorm k D a + fieldOrderNorm k D b + fieldOrderNorm k D c := by
  rw [fieldOrderNorm_congr h]
  have na := fieldOrderNorm_nonneg k D a
  have nb := fieldOrderNorm_nonneg k D b
  have nc := fieldOrderNorm_nonneg k D c
  refine Loc4D2.fieldOrderNorm_le_of_pointwise _ _ _ _ (by linarith) fun d p hp => ?_
  rw [fieldPartial_add hs (ca.add cb) cc hp, fieldPartial_add hs ca cb hp]
  have ha := abs_fieldPartial_le_orderNorm hD hs ca hp d
  have hb := abs_fieldPartial_le_orderNorm hD hs cb hp d
  have hc := abs_fieldPartial_le_orderNorm hD hs cc hp d
  calc _ ≤ |fieldPartial k D a p d + fieldPartial k D b p d| + |fieldPartial k D c p d| :=
        abs_add_le _ _
    _ ≤ |fieldPartial k D a p d| + |fieldPartial k D b p d| + |fieldPartial k D c p d| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

/-- Subadditivity of the source sum norm. -/
theorem sumNorm_add3_le {t₀ δ : ℝ} (hδ : 0 < δ) {Z A B C : Triple}
    (cA : ContDiffOn ℝ 3 A.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 A.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 A.2.2 (deltaJ t₀ δ))
    (cB : ContDiffOn ℝ 3 B.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 B.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 B.2.2 (deltaJ t₀ δ))
    (cC : ContDiffOn ℝ 3 C.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 C.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 C.2.2 (deltaJ t₀ δ))
    (h : EqOn Z.1 (fun q => A.1 q + B.1 q + C.1 q) (deltaJ t₀ δ) ∧
      EqOn Z.2.1 (fun q => A.2.1 q + B.2.1 q + C.2.1 q) (deltaJ t₀ δ) ∧
      EqOn Z.2.2 (fun q => A.2.2 q + B.2.2 q + C.2.2 q) (deltaJ t₀ δ)) :
    topTripleDistance (deltaJ t₀ δ) Z zeroTriple ≤ topTripleDistance (deltaJ t₀ δ) A zeroTriple +
      topTripleDistance (deltaJ t₀ δ) B zeroTriple + topTripleDistance (deltaJ t₀ δ) C zeroTriple := by
  have hD := isCompact_deltaJ t₀ δ
  have hs := uniqueDiffOn_deltaJ t₀ hδ
  simp only [topTripleDistance_zero]
  have e1 := fieldOrderNorm_add3_le hD hs cA.1 cB.1 cC.1 h.1
  have e2 := fieldOrderNorm_add3_le hD hs cA.2.1 cB.2.1 cC.2.1 h.2.1
  have e3 := fieldOrderNorm_add3_le hD hs cA.2.2 cB.2.2 cC.2.2 h.2.2
  linarith

/-- Graph node BNC09-00#corrector (R1 in the source sum norm
`‖Z‖ = ‖∂³Z_r‖ + ‖∂²Z_ω‖ + ‖∂²Z_φ‖`): for `X ∈ 𝔅(M)` and `Z ∈ 𝒱 ∩ (C³ × C² × C²)(Δ_J)`,
`‖DΦ₀_X Z‖ ≤ C₁′(M) δ ‖Z‖` with `C₁′ = sumOpConstant M`. -/
theorem linPhi0_contraction_sum {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X Z : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M)
    (cZ : ContDiffOn ℝ 3 Z.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Z.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Z.2.2 (deltaJ t₀ δ))
    (hZV : Z ∈ LocBnc149.bnc0900ClassV (deltaJ t₀ δ)) :
    topTripleDistance (deltaJ t₀ δ) (linPhi0 Λ t₀ δ X Z) zeroTriple ≤
      sumOpConstant M * δ * topTripleDistance (deltaJ t₀ δ) Z zeroTriple := by
  obtain ⟨h4, hd16, -, hmd2⟩ := ball_small_parameters hδ hδM hM
  have hδ2 : δ ≤ 2 := by linarith
  have hm : 0 ≤ M := by linarith
  have hS0 := topTripleDistance_zero_nonneg (deltaJ t₀ δ) Z
  have T := tripleDist_of_sumNorm_V hδ hδ2 cZ hZV
  have L := linPhi0_contraction (Λ := Λ) hδ hδM hF hM hX hS0 cZ hZV T
  obtain ⟨⟨cr, cw, cφ⟩, -, -⟩ := id hX
  have rL := linPhi0_regular (Λ := Λ) hδ ⟨cr, cw, cφ⟩ (gtCt14Ball_Rpos hδ hmd2 hX) cZ
  have hC := (linOpConstant_pos M hm).le
  have := sumNorm_le_three hδ rL (by positivity) L
  unfold sumOpConstant
  linarith

/-- Graph node BNC09-00#corrector (R2 in the source sum norm): for `X ∈ 𝔅(M)`
and `a ∈ C²(Δ_J)` with `∂_ρ a = 0` on `Γ` and `‖a‖_{C²} ≤ α`:
`‖DΦ₀_X(0, 0, a)‖ ≤ C(M) α` with `C = sumOpConstant M`. -/
theorem linPhi0_dataBound_sum {Λ t₀ δ M α : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M)
    {a : ℝ × ℝ → ℝ} (hα : 0 ≤ α) (ca : ContDiffOn ℝ 2 a (deltaJ t₀ δ))
    (ha : JetDist 2 (deltaJ t₀ δ) a (fun _ => 0) α)
    (ha0 : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → partialU (deltaJ t₀ δ) a (0, t) = 0) :
    topTripleDistance (deltaJ t₀ δ) (linPhi0 Λ t₀ δ X (fun _ => 0, fun _ => 0, a)) zeroTriple ≤
      sumOpConstant M * α := by
  obtain ⟨h4, -, -, hmd2⟩ := ball_small_parameters hδ hδM hM
  have hm : 0 ≤ M := by linarith
  have L := linPhi0_dataBound (Λ := Λ) hδ hδM hF hM hX hα ca ha ha0
  obtain ⟨⟨cr, cw, cφ⟩, -, -⟩ := id hX
  have rL := linPhi0_regular (Λ := Λ) (Z := (fun _ => 0, fun _ => 0, a)) hδ ⟨cr, cw, cφ⟩
    (gtCt14Ball_Rpos hδ hmd2 hX) ⟨contDiffOn_const, contDiffOn_const, ca⟩
  have hC := (linOpConstant_pos M hm).le
  have := sumNorm_le_three hδ rL (by positivity) L
  unfold sumOpConstant
  linarith

end CriticalCollapse.Bnc238
