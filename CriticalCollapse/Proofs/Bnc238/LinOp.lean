module

public import CriticalCollapse.Proofs.Bnc238.LinJets

/-!
# BNC09-00#corrector: contraction of `DΦ₀_X` on `𝒱` and the data term

* `linPhi0_contraction` (R1): `‖DΦ₀_X Z‖ ≤ C₁′(M) δ ‖Z‖` for `Z ∈ 𝒱 ∩ (C³ × C² × C²)`, by the
  linear version of the GT-CT-14 step-5 algebra: the linearised sources vanish on `Γ`
  (class `𝒱`), so GT-CT-D1 and GT-CT-S3′ (vanishing case) gain a factor `δ`.
* `delta14'` = `δ₁₄′(M) := min(δ₁₄(M), 1/(2C₁′(M))) ½`.
* `linPhi0_dataBound` (R2): `‖DΦ₀_X(0, 0, a)‖ ≤ C₁′(M) ‖a‖_{C²}` for `a` with `∂_ρ a = 0` on `Γ`
  (in particular `a = A[G]`, FL-A).

The norm is the max-jet `C³ × C² × C²` distance to `0` (`TripleDist … zeroTriple`), the norm of the landed GT-CT-14 contraction.
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14 Abel SmallSet2.Unique

/-- The max-jet constant of the linearised step-5 bound. -/
def linOpConstant (M : ℝ) : ℝ := 4 * linJetConstant M

/-- The constant `C₁′(M)` of the linearised step-5 bound in the source sum norm
`‖Z‖ = ‖∂³Z_r‖ + ‖∂²Z_ω‖ + ‖∂²Z_φ‖`:
`3 ×` the max-jet constant (`Bnc238.linPhi0_contraction_sum`). -/
def sumOpConstant (M : ℝ) : ℝ := 3 * linOpConstant M

/-- `δ₁₄′(M) := min(δ₁₄(M), 1/(2C₁′(M))) C₁′ = sumOpConstant`. -/
noncomputable def delta14' (M : ℝ) : ℝ := min (delta14 M) (1 / (2 * sumOpConstant M))

theorem linJetConstant_nonneg (M : ℝ) : 0 ≤ linJetConstant M := by
  unfold linJetConstant; positivity

theorem linOpConstant_pos (M : ℝ) (hM : 0 ≤ M) : 0 < linOpConstant M := by
  unfold linOpConstant linJetConstant; positivity

/-- `δ ≤ δ₁₄′(M)` gives `δ ≤ δ₁₄(M)` and `C₁′(M) δ ≤ ½` (sum-norm and max-jet constants). -/
theorem delta14'_spec {M δ : ℝ} (hM : 0 ≤ M) (hδ : δ ≤ delta14' M) :
    δ ≤ delta14 M ∧ sumOpConstant M * δ ≤ 1 / 2 ∧ linOpConstant M * δ ≤ 1 / 2 := by
  have hC := linOpConstant_pos M hM
  have hS : 0 < sumOpConstant M := by unfold sumOpConstant; linarith
  have h2 : δ ≤ 1 / (2 * sumOpConstant M) := hδ.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h2
  have h3 : sumOpConstant M * δ ≤ 1 / 2 := by linarith
  refine ⟨hδ.trans (min_le_left _ _), h3, ?_⟩
  unfold sumOpConstant at h3
  rcases le_total δ 0 with hδ0 | hδ0 <;> nlinarith

theorem gamma_mem_Icc {t₀ δ t : ℝ} (ht : ((0 : ℝ), t) ∈ deltaJ t₀ δ) : t ∈ Icc t₀ (t₀ + δ) :=
  gamma_of_mem_deltaJ ht

/-- On `Γ`, the linearised sources of `Z ∈ 𝒱` vanish, and so do both first partials of the
radius source. -/
theorem linSources_gamma_V {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X Z : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M)
    (cZ : ContDiffOn ℝ 3 Z.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Z.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Z.2.2 (deltaJ t₀ δ))
    (hZV : Z ∈ LocBnc149.bnc0900ClassV (deltaJ t₀ δ)) {t : ℝ}
    (ht : ((0 : ℝ), t) ∈ deltaJ t₀ δ) :
    linRadiusSource Λ X Z (0, t) = 0 ∧
      (∀ d, pd (deltaJ t₀ δ) d (linRadiusSource Λ X Z) (0, t) = 0) ∧
      linLapseSource Λ t₀ δ X Z (0, t) = 0 ∧ linScalarSource t₀ δ X Z (0, t) = 0 := by
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨g1, -, -, -, g5, -, -, -, g9, -⟩ := hX.2.1 t ht
  obtain ⟨⟨cr, cw, cφ⟩, -, -⟩ := id hX
  obtain ⟨z0, zU, zV, -, -, -, -⟩ := hZV.1 t ht
  obtain ⟨w0, -, -⟩ := hZV.2.1 t ht
  obtain ⟨f0, fU⟩ := hZV.2.2 t ht
  have htI := gamma_mem_Icc ht
  have fV : partialV D Z.2.2 (0, t) = 0 :=
    partialV_gamma_eq_zero hδ (cZ.2.2.differentiableOn (by norm_num)) (c := 0)
      (fun s hs => (hZV.2.2 s (mem_deltaJ_gamma hδ hs)).1) htI
  have cZR : ContDiffOn ℝ 2 (loc4R t₀ δ Z.1) D := (loc4Prod_R t₀ hδ 2 cZ.1).1
  have zR : ∀ s ∈ Icc t₀ (t₀ + δ), loc4R t₀ δ Z.1 (0, s) = 0 := fun s hs => by
    rw [loc4R_centre]; exact (hZV.1 s (mem_deltaJ_gamma hδ hs)).2.1
  have zRV : partialV D (loc4R t₀ δ Z.1) (0, t) = 0 :=
    partialV_gamma_eq_zero hδ (cZR.differentiableOn (by norm_num)) (c := 0) zR htI
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [linRadiusSource, g1, z0, w0]; ring
  · intro d
    have cr2 : ContDiffOn ℝ 2 X.1 D := cr.of_le (by norm_num)
    have dS : DifferentiableOn ℝ (fun q => X.1 q * Z.2.1 q + Z.1 q) D :=
      ((cr2.mul cZ.2.1).add (cZ.1.of_le (by norm_num))).differentiableOn (by norm_num)
    have dE : DifferentiableOn ℝ (fun q => 2 * |Λ| * Real.exp (X.2.1 q)) D :=
      (contDiffOn_const.mul cw.exp).differentiableOn (by norm_num)
    change pd D d (fun q => (2 * |Λ| * Real.exp (X.2.1 q)) * (X.1 q * Z.2.1 q + Z.1 q)) (0, t) = 0
    rw [pd_mul hu dE dS d ht]
    have hS : X.1 (0, t) * Z.2.1 (0, t) + Z.1 (0, t) = 0 := by rw [g1, z0]; ring
    have hdS : pd D d (fun q => X.1 q * Z.2.1 q + Z.1 q) (0, t) = 0 := by
      rw [pd_add hu ((cr2.mul cZ.2.1).differentiableOn (by norm_num))
        ((cZ.1.differentiableOn (by norm_num))) d ht]
      simp only
      rw [pd_mul hu (cr2.differentiableOn (by norm_num)) (cZ.2.1.differentiableOn (by norm_num))
        d ht, g1, w0]
      cases d
      · simp only [pd, Bool.false_eq_true, ite_false, zV]; ring
      · simp only [pd, ite_true, zU]; ring
    rw [hS, hdS]; ring
  · simp only [linLapseSource]; rw [fV, g9, w0]; ring
  · simp only [linScalarSource]
    rw [fV, fU, g9, zRV, zR t htI]
    ring

/-- For `W = (0, 0, a)` with `∂_ρ a = 0` on `Γ`, the linearised radius source vanishes
identically and the linearised scalar source vanishes on `Γ`. -/
theorem linSources_data {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) {a : ℝ × ℝ → ℝ}
    (ha0 : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → partialU (deltaJ t₀ δ) a (0, t) = 0) :
    (∀ p, linRadiusSource Λ X (fun _ => 0, fun _ => 0, a) p = 0) ∧
      ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ →
        linScalarSource t₀ δ X (fun _ => 0, fun _ => 0, a) (0, t) = 0 := by
  refine ⟨fun p => by simp [linRadiusSource], fun t ht => ?_⟩
  have hRt : partialV (deltaJ t₀ δ) (loc4R t₀ δ X.1) (0, t) = 0 := ball_R_pd_gamma hδ hX false ht
  simp only [linScalarSource, loc4R_zero, partialU_zero_fun, partialV_zero_fun]
  rw [hRt, ha0 t ht]
  ring

/-- First partials from a first-order jet bound. -/
theorem jd_partials {T : Set (ℝ × ℝ)} {n : ℕ} {f : ℝ × ℝ → ℝ} {K : ℝ}
    (h : JetDist (n + 1) T f (fun _ => 0) K) :
    ∀ p ∈ T, |partialU T f p| ≤ K ∧ |partialV T f p| ≤ K := by
  rw [jetDist_zero_succ] at h
  exact fun p hp => ⟨by simpa only [sub_zero] using h.2.1.zero p hp,
    by simpa only [sub_zero] using h.2.2.zero p hp⟩

/-- Second partials from a second-order jet bound. -/
theorem jd_partials2 {T : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {K : ℝ}
    (h : JetDist 2 T f (fun _ => 0) K) :
    ∀ p ∈ T, |partialV T (partialV T f) p| ≤ K := by
  rw [jetDist_zero_succ] at h
  exact fun p hp => (jd_partials h.2.2 p hp).2

/-- `sideD` of the zero source vanishes. -/
theorem sideD_zero_fun : sideD (fun _ => (0 : ℝ)) = fun _ => 0 := by
  funext p; simp [sideD]

/-- Graph node BNC09-00#corrector (R1): for `X ∈ 𝔅(M)` on `Δ_J`
(`4Mδ ≤ 1`, `F ∈ C²(J)`, `4(1+|Λ|+‖F‖²_{C²}) ≤ M`) and `Z ∈ 𝒱 ∩ (C³ × C² × C²)(Δ_J)` with
`‖Z‖ ≤ ε`: `‖DΦ₀_X Z‖ ≤ C₁′(M) δ ε`. -/
theorem linPhi0_contraction {Λ t₀ δ M ε : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hδM : 4 * M * δ ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    {X Z : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (hε : 0 ≤ ε)
    (cZ : ContDiffOn ℝ 3 Z.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Z.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Z.2.2 (deltaJ t₀ δ))
    (hZV : Z ∈ LocBnc149.bnc0900ClassV (deltaJ t₀ δ))
    (hZ : TripleDist (deltaJ t₀ δ) Z zeroTriple ε) :
    TripleDist (deltaJ t₀ δ) (linPhi0 Λ t₀ δ X Z) zeroTriple (linOpConstant M * δ * ε) := by
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨h4, hd16, -, hmd2⟩ := ball_small_parameters hδ hδM hM
  have hδ2 : δ ≤ 2 := by linarith
  have hm : 0 ≤ M := by linarith
  obtain ⟨jr, jw, jn⟩ := linSource_jets hδ hδM hF hM hX hε cZ hZ
  set K := linJetConstant M with hKdef
  have hK : 0 ≤ K := linJetConstant_nonneg M
  have hKε : 0 ≤ K * ε := mul_nonneg hK hε
  obtain ⟨⟨cr, cw, cφ⟩, -, -⟩ := id hX
  have hRpos : ∀ p ∈ D, 0 < loc4R t₀ δ X.1 p := fun p hp => by
    linarith [ball_R_ge_half hδ hmd2 hX hp]
  obtain ⟨-, cHw, cN⟩ := linSources_contDiffOn (Λ := Λ) hδ ⟨cr, cw, cφ⟩ hRpos cZ
  have cHr : ContDiffOn ℝ 2 (linRadiusSource Λ X Z) D :=
    (contDiffOn_const.mul cw.exp).mul (((cr.of_le (by norm_num)).mul cZ.2.1).add
      (cZ.1.of_le (by norm_num)))
  have gam := fun t (ht : ((0 : ℝ), t) ∈ D) => linSources_gamma_V hδ hX cZ hZV ht
  have rb : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f D → (∀ t, ((0 : ℝ), t) ∈ D → f (0, t) = 0) →
      JetDist 1 D f (fun _ => 0) (K * ε) → ∀ p ∈ D, |f p| ≤ K * ε * (δ / 2) := by
    intro f cf h0 hj p hp
    have hb := radial_bound hδ cf h0 (fun q hq => (jd_partials hj q hq).1) hp
    exact hb.trans (mul_le_mul_of_nonneg_left hp.2.1 hKε)
  refine ⟨?_, ?_, ?_⟩
  · have ha : ∀ p ∈ D, |partialU D (linRadiusSource Λ X Z) p| ≤ K * ε * (δ / 2) ∧
        |partialV D (linRadiusSource Λ X Z) p| ≤ K * ε * (δ / 2) := by
      intro p hp
      exact ⟨rb (pd_contDiffOn hu (n := 1) cHr true) (fun t ht => (gam t ht).2.1 true)
          (jr.pd_zero true) p hp,
        rb (pd_contDiffOn hu (n := 1) cHr false) (fun t ht => (gam t ht).2.1 false)
          (jr.pd_zero false) p hp⟩
    have hb2 : ∀ p ∈ D, |partialV D (partialV D (linRadiusSource Λ X Z)) p| ≤ K * ε :=
      jd_partials2 jr
    have h3 := sideD_jetBound_three hδ hδ2 hKε cHr (fun t ht => (gam t ht).1) ha hb2
    refine h3.mono ?_
    unfold linOpConstant
    nlinarith
  · have hc : ∀ p ∈ D, |linLapseSource Λ t₀ δ X Z p| ≤ K * ε * (δ / 2) :=
      rb cHw (fun t ht => (gam t ht).2.2.1) jw
    have he1 : ∀ p ∈ D, |partialU D (linLapseSource Λ t₀ δ X Z) p| ≤ K * ε ∧
        |partialV D (linLapseSource Λ t₀ δ X Z) p| ≤ K * ε := jd_partials jw
    have h2 := sideD_jetBound_two hδ hδ2 hKε cHw hc he1
    refine h2.mono ?_
    unfold linOpConstant
    nlinarith
  · have hB : ∀ p ∈ D, |linScalarSource t₀ δ X Z p| ≤ K * ε * p.1 := fun p hp =>
      radial_bound hδ cN (fun t ht => (gam t ht).2.2.2) (fun q hq => (jd_partials jn q hq).1) hp
    have h2 := sideS_jetBound_two hδ hδ2 hKε hKε cN hB (sideC1Norm_le_of_jetDist hδ jn)
    refine h2.mono ?_
    unfold linOpConstant
    nlinarith

/-- Graph node BNC09-00#corrector (R2): for `X ∈ 𝔅(M)` and
`a ∈ C²(Δ_J)` with `∂_ρ a = 0` on `Γ` and `‖a‖_{C²} ≤ α` (e.g. `a = A[G]`, FL-A):
`‖DΦ₀_X(0, 0, a)‖ ≤ C₁′(M) α`. -/
theorem linPhi0_dataBound {Λ t₀ δ M α : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hδM : 4 * M * δ ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    {X : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) {a : ℝ × ℝ → ℝ} (hα : 0 ≤ α)
    (ca : ContDiffOn ℝ 2 a (deltaJ t₀ δ)) (ha : JetDist 2 (deltaJ t₀ δ) a (fun _ => 0) α)
    (ha0 : ∀ t, ((0 : ℝ), t) ∈ deltaJ t₀ δ → partialU (deltaJ t₀ δ) a (0, t) = 0) :
    TripleDist (deltaJ t₀ δ) (linPhi0 Λ t₀ δ X (fun _ => 0, fun _ => 0, a)) zeroTriple
      (linOpConstant M * α) := by
  set D := deltaJ t₀ δ with hD
  obtain ⟨h4, hd16, -, hmd2⟩ := ball_small_parameters hδ hδM hM
  have hδ2 : δ ≤ 2 := by linarith
  have hm : 0 ≤ M := by linarith
  have cW : ContDiffOn ℝ 3 (fun _ : ℝ × ℝ => (0 : ℝ)) D ∧
      ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => (0 : ℝ)) D ∧ ContDiffOn ℝ 2 a D :=
    ⟨contDiffOn_const, contDiffOn_const, ca⟩
  have hW : TripleDist D (fun _ => 0, fun _ => 0, a) zeroTriple α :=
    ⟨JetDist.refl hα, JetDist.refl hα, ha⟩
  obtain ⟨-, jw, jn⟩ := linSource_jets hδ hδM hF hM hX hα cW hW
  set K := linJetConstant M with hKdef
  have hK : 0 ≤ K := linJetConstant_nonneg M
  have hKα : 0 ≤ K * α := mul_nonneg hK hα
  obtain ⟨⟨cr, cw, cφ⟩, -, -⟩ := id hX
  have hRpos : ∀ p ∈ D, 0 < loc4R t₀ δ X.1 p := fun p hp => by
    linarith [ball_R_ge_half hδ hmd2 hX hp]
  obtain ⟨-, cHw, cN⟩ := linSources_contDiffOn (Λ := Λ) (Y := (fun _ => 0, fun _ => 0, a)) hδ
    ⟨cr, cw, cφ⟩ hRpos cW
  obtain ⟨hr0, hn0⟩ := linSources_data hδ hX ha0
  have hC : 0 ≤ linOpConstant M * α := mul_nonneg (linOpConstant_pos M hm).le hα
  refine ⟨?_, ?_, ?_⟩
  · have e : EqOn (fun _ => (0 : ℝ)) (sideD (linRadiusSource Λ X (fun _ => 0, fun _ => 0, a))) D :=
      fun p hp => by
        rw [D1K0.sideD_congr_on (t₀ := t₀) (δ := δ) (H := fun _ => 0) (fun q _ => hr0 q) hp,
          sideD_zero_fun]
    exact ((JetDist.refl (f := fun _ : ℝ × ℝ => (0 : ℝ)) (n := 3) (T := D) hC).congr e
      (fun _ _ => rfl))
  · have hc : ∀ p ∈ D, |linLapseSource Λ t₀ δ X (fun _ => 0, fun _ => 0, a) p| ≤ K * α :=
      fun p hp => by simpa only [sub_zero] using jw.zero p hp
    have he1 : ∀ p ∈ D, |partialU D (linLapseSource Λ t₀ δ X (fun _ => 0, fun _ => 0, a)) p| ≤
        K * α ∧ |partialV D (linLapseSource Λ t₀ δ X (fun _ => 0, fun _ => 0, a)) p| ≤ K * α :=
      jd_partials jw
    have h2 := sideD_jetBound_two hδ hδ2 hKα cHw hc he1
    refine h2.mono ?_
    unfold linOpConstant
    nlinarith
  · have hB : ∀ p ∈ D, |linScalarSource t₀ δ X (fun _ => 0, fun _ => 0, a) p| ≤ K * α * p.1 :=
      fun p hp => radial_bound hδ cN hn0 (fun q hq => (jd_partials jn q hq).1) hp
    have h2 := sideS_jetBound_two hδ hδ2 hKα hKα cN hB (sideC1Norm_le_of_jetDist hδ jn)
    refine h2.mono ?_
    unfold linOpConstant
    nlinarith

end CriticalCollapse.Bnc238
