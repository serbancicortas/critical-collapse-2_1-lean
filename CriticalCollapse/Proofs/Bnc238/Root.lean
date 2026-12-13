module

public import CriticalCollapse.Proofs.Bnc238.SumAsm

/-!
# BNC09-00#corrector: root theorem

Node form: on `Δ_{I′}`, `I′ = I ∩ (I − h)`, the corrector `Z_h = D_h − Y − (0,0,A[G_h])` lies in
`𝒱` and satisfies `‖Z_h‖ ≤ 2(‖R_h‖ + C(M)‖A[G_h]‖_{C²}) ≤ 2(‖R_h‖ + C(M)‖G_h‖_{C²})` with
`‖R_h‖ ≤ C₃ C₂² ‖F‖²_{C³} |h|`; `‖G_h‖_{C²} → 0`; hence `D_h → Y` in norm and `∂_t X = Y` on
`Δ_I` (continuous extension at the apex). The quantitative clauses use the source sum norm
`‖Z‖ = ‖∂³Z_r‖ + ‖∂²Z_ω‖ + ‖∂²Z_φ‖ topTripleDistance · zeroTriple`);
the convergence `D_h → Y` is stated in the (stronger) max-jet `C³ × C² × C²` norm of L.343. The
constants `C(M) = C₁′(M) = sumOpConstant M`, `C₃(M) = sumRemConstant M`, `C₂(M) = lipConstant M`
depend only on `M`.
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Filter Loc4 Loc4b GtCt14 Abel SmallSet2.Unique

/-- A point of `Δ_I` whose `t`-translate by `h` stays in `Δ_I` lies in `Δ_{I′}`,
`I′ = I ∩ (I − h)`. -/
theorem mem_deltaJ_IPrime {t₀ δ h : ℝ} {p : ℝ × ℝ} (hp : p ∈ deltaJ t₀ δ)
    (hph : p + ((0 : ℝ), h) ∈ deltaJ t₀ δ) :
    p ∈ deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|) := by
  obtain ⟨ρ, t⟩ := p
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨-, -, h7, h8⟩ := hph
  simp only [Prod.mk_add_mk, add_zero] at h1 h2 h3 h4 h7 h8
  unfold bnc0900IPrimeStart
  rcases le_total 0 h with hh | hh
  · rw [abs_of_nonneg hh, max_eq_left (by linarith)]
    exact ⟨h1, by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
  · rw [abs_of_nonpos hh, max_eq_right (by linarith)]
    exact ⟨h1, by simp only; linarith, by simp only; linarith, by simp only; linarith⟩

theorem IPrime_subsets {t₀ δ h : ℝ} :
    Icc (bnc0900IPrimeStart t₀ h) (bnc0900IPrimeStart t₀ h + (δ - |h|)) ⊆ Icc t₀ (t₀ + δ) ∧
      ∀ x ∈ Icc (bnc0900IPrimeStart t₀ h) (bnc0900IPrimeStart t₀ h + (δ - |h|)),
        x + h ∈ Icc t₀ (t₀ + δ) := by
  rw [bnc0900IPrime_eq]
  exact ⟨fun x hx => hx.1, fun x hx => hx.2⟩

/-- Graph node BNC09-00#corrector (statement and proof L.119–132):
let `Λ < 0`, `F ∈ C³(I)`, `I = [t₀, t₀+δ]`, `4(1+|Λ|+‖F‖²_{C²}) ≤ M` and `0 < δ ≤ δ₁₄′(M)`;
let `X = (r, ω, φ) = Σ(F)` on `Δ_I` (the GT-CT-14 solution class `classUJ Λ F t₀ δ`) and `Y` the
fixed point of the linearised map `Ψ` in `𝔅′`. Then for `0 < |h| < δ`, on `Δ_{I′}`:
(1) `Z_h = D_h − Y − (0,0,A[G_h]) ∈ 𝒱`;
(2) `‖Z_h‖ ≤ 2(‖R_h‖ + C(M)‖A[G_h]‖_{C²}) ≤ 2(‖R_h‖ + C(M)‖G_h‖_{C²})` (for every bound `α`
    of `‖A[G_h]‖_{C²}`, and `α = ‖G_h‖_{C²}` is one by FL-A);
(3) `‖R_h‖ ≤ C₃(M) C₂(M)² ‖F‖²_{C³} |h|`;
here `‖·‖` is the source sum norm `‖∂³·_r‖ + ‖∂²·_ω‖ + ‖∂²·_φ‖` (`topTripleDistance · zeroTriple`), `C(M) = C₁′(M) = sumOpConstant M`, `C₃(M) = sumRemConstant M`,
`C₂(M) = lipConstant M`;
(4) `‖G_h‖_{C²(I′)} → 0` as `h → 0`;
(5) `D_h → Y` in norm on `Δ_{I′}`;
(6) `∂_t X = Y` on `Δ_I`, the apex included. -/
theorem bnc0900Corrector {Λ : ℝ} (hΛ : Λ < 0) {M t₀ δ : ℝ} (hδ : 0 < δ)
    (hδ14' : δ ≤ delta14' M) {F : ℝ → ℝ} (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) {X Y : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hYB : Y ∈ bnc0900BPrime t₀ δ F)
    (hYfix : EqOn Y.1 (bnc0900Psi Λ t₀ δ F X Y).1 (deltaJ t₀ δ) ∧
      EqOn Y.2.1 (bnc0900Psi Λ t₀ δ F X Y).2.1 (deltaJ t₀ δ) ∧
      EqOn Y.2.2 (bnc0900Psi Λ t₀ δ F X Y).2.2 (deltaJ t₀ δ)) :
    (∀ h : ℝ, h ≠ 0 → |h| < δ →
      bnc0900Zh t₀ δ F h X Y ∈
          LocBnc149.bnc0900ClassV (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|)) ∧
      (∀ α : ℝ, 0 ≤ α →
        JetDist 2 (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|))
          (centreA (bnc0900Gh t₀ δ F h)) (fun _ => 0) α →
        topTripleDistance (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|)) (bnc0900Zh t₀ δ F h X Y)
            zeroTriple ≤
          2 * (topTripleDistance (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|))
            (bnc0900Rh Λ (bnc0900IPrimeStart t₀ h) (δ - |h|) h X) zeroTriple +
            sumOpConstant M * α)) ∧
      JetDist 2 (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|))
        (centreA (bnc0900Gh t₀ δ F h)) (fun _ => 0)
        (fC2Norm (bnc0900IPrimeStart t₀ h) (δ - |h|) (bnc0900Gh t₀ δ F h)) ∧
      topTripleDistance (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|))
          (bnc0900Rh Λ (bnc0900IPrimeStart t₀ h) (δ - |h|) h X) zeroTriple ≤
        sumRemConstant M * lipConstant M ^ 2 * fC3Norm t₀ δ F ^ 2 * |h|) ∧
    (∀ ε > 0, ∃ η > 0, ∀ h : ℝ, h ≠ 0 → |h| < η → |h| < δ →
      fC2Norm (bnc0900IPrimeStart t₀ h) (δ - |h|) (bnc0900Gh t₀ δ F h) ≤ ε) ∧
    (∀ ε > 0, ∃ η > 0, ∀ h : ℝ, h ≠ 0 → |h| < η → |h| < δ →
      TripleDist (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|)) (bnc0900Dh h X) Y ε) ∧
    (EqOn (partialV (deltaJ t₀ δ) X.1) Y.1 (deltaJ t₀ δ) ∧
      EqOn (partialV (deltaJ t₀ δ) X.2.1) Y.2.1 (deltaJ t₀ δ) ∧
      EqOn (partialV (deltaJ t₀ δ) X.2.2) Y.2.2 (deltaJ t₀ δ)) := by
  have hm : 0 ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F)]
  obtain ⟨hδ14, -, -⟩ := delta14'_spec hm hδ14'
  have hC0 : 0 ≤ linOpConstant M := (linOpConstant_pos M hm).le
  set K := remOpConstant M * lipConstant M ^ 2 * fC3Norm t₀ δ F ^ 2 with hKdef
  have hK0 : 0 ≤ K := by
    have : 0 ≤ remOpConstant M := by unfold remOpConstant; linarith [remJetConstant_nonneg M]
    positivity
  -- the pointwise clauses on `Δ_{I′}`
  have part : ∀ h : ℝ, h ≠ 0 → |h| < δ →
      bnc0900Zh t₀ δ F h X Y ∈
          LocBnc149.bnc0900ClassV (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|)) ∧
      (∀ r : ℝ, 0 ≤ r →
        TripleDist (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|))
          (bnc0900Rh Λ (bnc0900IPrimeStart t₀ h) (δ - |h|) h X) zeroTriple r →
        (∀ α : ℝ, 0 ≤ α →
          JetDist 2 (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|))
            (centreA (bnc0900Gh t₀ δ F h)) (fun _ => 0) α →
          TripleDist (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|)) (bnc0900Zh t₀ δ F h X Y)
            zeroTriple (2 * (r + linOpConstant M * α))) ∧
        JetDist 2 (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|))
          (centreA (bnc0900Gh t₀ δ F h)) (fun _ => 0)
          (fC2Norm (bnc0900IPrimeStart t₀ h) (δ - |h|) (bnc0900Gh t₀ δ F h))) ∧
      TripleDist (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|))
        (bnc0900Rh Λ (bnc0900IPrimeStart t₀ h) (δ - |h|) h X) zeroTriple (K * |h|) := by
    intro h hh hhδ
    have hδ₁ : 0 < δ - |h| := by linarith
    obtain ⟨hsub, hsubh⟩ := IPrime_subsets (t₀ := t₀) (δ := δ) (h := h)
    refine ⟨bnc0900Corrector_Zh_classV hδ hF hX hYB hδ₁ hsub hsubh, fun r hr hR => ⟨fun α hα hA =>
      bnc0900Corrector_ZhBound hΛ hδ hδ14' hF hMF hX hYB hYfix hδ₁ hsub hsubh hr hR hα hA,
      LocBnc149.bnc09Corrector_averageC2Bound hδ₁ (bnc0900Gh_contDiffOn hδ hF hsub hsubh)⟩, ?_⟩
    exact bnc0900Corrector_remainderBound hΛ hδ hδ14 hF hMF hX hh hδ₁ hsub hsubh
  have hG := bnc0900_GhC2_tendsto_IPrime hδ hF
  -- `D_h → Y`
  have hDY : ∀ ε > 0, ∃ η > 0, ∀ h : ℝ, h ≠ 0 → |h| < η → |h| < δ →
      TripleDist (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|)) (bnc0900Dh h X) Y ε := by
    intro ε hε
    obtain ⟨η₁, hη₁, H₁⟩ := hG (ε / (2 * (2 * linOpConstant M + 1))) (by positivity)
    refine ⟨min η₁ (ε / (4 * (K + 1))), lt_min hη₁ (by positivity), fun h hh hhη hhδ => ?_⟩
    have hδ₁ : 0 < δ - |h| := by linarith
    obtain ⟨hsub, hsubh⟩ := IPrime_subsets (t₀ := t₀) (δ := δ) (h := h)
    have hR := (part h hh hhδ).2.2
    have hD := bnc0900Corrector_DhBound hΛ hδ hδ14' hF hMF hX hYB hYfix hδ₁ hsub hsubh
      (mul_nonneg hK0 (abs_nonneg h)) hR
    refine hD.mono ?_
    have hα := H₁ h hh (lt_of_lt_of_le hhη (min_le_left _ _)) hhδ
    have hα0 := fC2Norm_nonneg (bnc0900IPrimeStart t₀ h) (δ - |h|) (bnc0900Gh t₀ δ F h)
    have hh2 : |h| ≤ ε / (4 * (K + 1)) := (lt_of_lt_of_le hhη (min_le_right _ _)).le
    have e1 : K * |h| ≤ ε / 4 := by
      have := mul_le_mul_of_nonneg_left hh2 hK0
      calc K * |h| ≤ K * (ε / (4 * (K + 1))) := this
        _ ≤ ε / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    have e2 : (2 * linOpConstant M + 1) * fC2Norm (bnc0900IPrimeStart t₀ h) (δ - |h|)
        (bnc0900Gh t₀ δ F h) ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_left hα (by positivity : (0 : ℝ) ≤ 2 * linOpConstant M + 1)
      calc _ ≤ (2 * linOpConstant M + 1) * (ε / (2 * (2 * linOpConstant M + 1))) := this
        _ = ε / 2 := by field_simp
    nlinarith
  have partS : ∀ h : ℝ, h ≠ 0 → |h| < δ →
      bnc0900Zh t₀ δ F h X Y ∈
          LocBnc149.bnc0900ClassV (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|)) ∧
      (∀ α : ℝ, 0 ≤ α →
        JetDist 2 (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|))
          (centreA (bnc0900Gh t₀ δ F h)) (fun _ => 0) α →
        topTripleDistance (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|)) (bnc0900Zh t₀ δ F h X Y)
            zeroTriple ≤
          2 * (topTripleDistance (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|))
            (bnc0900Rh Λ (bnc0900IPrimeStart t₀ h) (δ - |h|) h X) zeroTriple +
            sumOpConstant M * α)) ∧
      JetDist 2 (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|))
        (centreA (bnc0900Gh t₀ δ F h)) (fun _ => 0)
        (fC2Norm (bnc0900IPrimeStart t₀ h) (δ - |h|) (bnc0900Gh t₀ δ F h)) ∧
      topTripleDistance (deltaJ (bnc0900IPrimeStart t₀ h) (δ - |h|))
          (bnc0900Rh Λ (bnc0900IPrimeStart t₀ h) (δ - |h|) h X) zeroTriple ≤
        sumRemConstant M * lipConstant M ^ 2 * fC3Norm t₀ δ F ^ 2 * |h| := by
    intro h hh hhδ
    have hδ₁ : 0 < δ - |h| := by linarith
    obtain ⟨hsub, hsubh⟩ := IPrime_subsets (t₀ := t₀) (δ := δ) (h := h)
    exact ⟨(part h hh hhδ).1, fun α hα hA =>
      bnc0900Corrector_ZhBound_sum hΛ hδ hδ14' hF hMF hX hYB hYfix hδ₁ hsub hsubh hα hA,
      LocBnc149.bnc09Corrector_averageC2Bound hδ₁ (bnc0900Gh_contDiffOn hδ hF hsub hsubh),
      bnc0900Corrector_remainderBound_sum hΛ hδ hδ14 hF hMF hX hh hδ₁ hsub hsubh⟩
  refine ⟨partS, hG, hDY, ?_⟩
  -- `∂_t X = Y`
  have hYreg := bPrime_regular hδ hF hYB
  obtain ⟨cr, cw, cφ, -⟩ := id hX
  apply bnc0900_dtX_eq_of_tendsto hδ ⟨cr, cw, cφ⟩
    ⟨hYreg.1.continuousOn, hYreg.2.1.continuousOn, hYreg.2.2.continuousOn⟩
  intro p hp ε hε
  obtain ⟨η, hη, H⟩ := hDY ε hε
  refine ⟨min η (δ / 2), lt_min hη (by linarith), fun h hh hhη hph => ?_⟩
  have hhδ : |h| < δ := by linarith [min_le_right η (δ / 2)]
  have hp' := mem_deltaJ_IPrime hp hph
  have T := H h hh (lt_of_lt_of_le hhη (min_le_left _ _)) hhδ
  have z1 := T.1.zero p hp'
  have z2 := T.2.1.zero p hp'
  have z3 := T.2.2.zero p hp'
  exact ⟨z1, z2, z3⟩

end CriticalCollapse.Bnc238
