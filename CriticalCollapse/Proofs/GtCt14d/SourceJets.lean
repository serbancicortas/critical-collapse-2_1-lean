module

public import CriticalCollapse.Proofs.GtCt14d.BallJets

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Abel Loc4 Loc4b SmallSet2.Unique

/-- Graph node GT-CT-14 (proof L.356–362): subtraction of bounded classical jets. -/
theorem jetDist_subtract {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {n : ℕ}
    {f₁ f₂ g₁ g₂ : ℝ × ℝ → ℝ} {ε η : ℝ}
    (cf₁ : ContDiffOn ℝ n f₁ D) (cf₂ : ContDiffOn ℝ n f₂ D)
    (cg₁ : ContDiffOn ℝ n g₁ D) (cg₂ : ContDiffOn ℝ n g₂ D)
    (hf : JetDist n D f₁ f₂ ε) (hg : JetDist n D g₁ g₂ η) :
    JetDist n D (fun q => f₁ q - g₁ q) (fun q => f₂ q - g₂ q) (ε + η) := by
  have hh := jetDist_add hu cf₁ cf₂ cg₁.neg cg₂.neg hf (jetDist_neg hu cg₁ cg₂ hg)
  exact hh.congr (fun _ _ => by ring) (fun _ _ => by ring)

/-- The numerator of `N=R⁻¹(-R_ρφ_ρ+R_tφ_t)` in. -/
noncomputable def scalarNumerator (t₀ δ : ℝ) (X : Triple) (p : ℝ × ℝ) : ℝ :=
  partialV (deltaJ t₀ δ) (loc4R t₀ δ X.1) p * partialV (deltaJ t₀ δ) X.2.2 p -
    partialU (deltaJ t₀ δ) (loc4R t₀ δ X.1) p * partialU (deltaJ t₀ δ) X.2.2 p

/-- Graph node GT-CT-14 (proof L.347,356): numerator regularity, uniform bound and
comparison estimate on two balls with a common free radius, allowing different data. -/
theorem scalarNumerator_jets {Λ t₀ δ M ε : ℝ} {F G : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hε : 0 ≤ ε)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    (hMG : 4 * (1 + |Λ| + fC2Norm t₀ δ G ^ 2) ≤ M)
    {X Y : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (hY : Y ∈ gtCt14Ball Λ t₀ δ G M)
    (h : TripleDist (deltaJ t₀ δ) X Y ε) :
    ContDiffOn ℝ 1 (scalarNumerator t₀ δ X) (deltaJ t₀ δ) ∧
    ContDiffOn ℝ 1 (scalarNumerator t₀ δ Y) (deltaJ t₀ δ) ∧
    JetDist 1 (deltaJ t₀ δ) (scalarNumerator t₀ δ Y) (fun _ => 0) (4 * M ^ 2) ∧
    JetDist 1 (deltaJ t₀ δ) (scalarNumerator t₀ δ X) (scalarNumerator t₀ δ Y) (8 * M * ε) := by
  set D := deltaJ t₀ δ
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  have hm := ball_M_nonneg hδ hX
  have bX := ball_jetBounds hδ hδM hF hMF hX
  have bY := ball_jetBounds hδ hδM hG hMG hY
  have cRX := (loc4Prod_R t₀ hδ 2 hX.1.1).1
  have cRY := (loc4Prod_R t₀ hδ 2 hY.1.1).1
  have hR := jetDist_R hδ hX.1.1 hY.1.1 h.1
  have cpX : ∀ d, ContDiffOn ℝ 1 (pd D d (loc4R t₀ δ X.1)) D := fun d => pd_contDiffOn hu cRX d
  have cpY : ∀ d, ContDiffOn ℝ 1 (pd D d (loc4R t₀ δ Y.1)) D := fun d => pd_contDiffOn hu cRY d
  have cfX : ∀ d, ContDiffOn ℝ 1 (pd D d X.2.2) D := fun d => pd_contDiffOn hu hX.1.2.2 d
  have cfY : ∀ d, ContDiffOn ℝ 1 (pd D d Y.2.2) D := fun d => pd_contDiffOn hu hY.1.2.2 d
  have prodB : ∀ d, JetDist 1 D
      (fun q => pd D d (loc4R t₀ δ Y.1) q * pd D d Y.2.2 q) (fun _ => 0) (2 * M ^ 2) := by
    intro d
    have hh := jetBound_mul hu hm hm (cpY d) (cfY d) (bY.2.2.1.pd_zero d) (bY.2.2.2 d)
    convert hh using 1; ring
  have prodD : ∀ d, JetDist 1 D
      (fun q => pd D d (loc4R t₀ δ X.1) q * pd D d X.2.2 q)
      (fun q => pd D d (loc4R t₀ δ Y.1) q * pd D d Y.2.2 q) (4 * M * ε) := by
    intro d
    have hh := jetDist_mul hu hε hε (cpX d) (cpY d) (cfX d) (cfY d)
      (bX.2.2.1.pd_zero d) (bY.2.2.2 d) (hR.pd d) (h.2.2.pd d)
    convert hh using 1; ring
  have cNX : ContDiffOn ℝ 1 (scalarNumerator t₀ δ X) D :=
    ((cpX false).mul (cfX false)).sub ((cpX true).mul (cfX true))
  have cNY : ContDiffOn ℝ 1 (scalarNumerator t₀ δ Y) D :=
    ((cpY false).mul (cfY false)).sub ((cpY true).mul (cfY true))
  refine ⟨cNX, cNY, ?_, ?_⟩
  · change JetDist 1 D (fun q => partialV D (loc4R t₀ δ Y.1) q * partialV D Y.2.2 q -
      partialU D (loc4R t₀ δ Y.1) q * partialU D Y.2.2 q) (fun _ => 0) _
    have hh := jetDist_subtract hu ((cpY false).mul (cfY false)) contDiffOn_const
      ((cpY true).mul (cfY true)) contDiffOn_const (prodB false) (prodB true)
    simpa only [pd, Bool.false_eq_true, ite_false, ite_true, sub_self,
      show 2 * M ^ 2 + 2 * M ^ 2 = 4 * M ^ 2 by ring] using hh
  · change JetDist 1 D (fun q => partialV D (loc4R t₀ δ X.1) q * partialV D X.2.2 q -
      partialU D (loc4R t₀ δ X.1) q * partialU D X.2.2 q)
      (fun q => partialV D (loc4R t₀ δ Y.1) q * partialV D Y.2.2 q -
      partialU D (loc4R t₀ δ Y.1) q * partialU D Y.2.2 q) _
    have hh := jetDist_subtract hu ((cpX false).mul (cfX false)) ((cpY false).mul (cfY false))
      ((cpX true).mul (cfX true)) ((cpY true).mul (cfY true)) (prodD false) (prodD true)
    simpa only [pd, Bool.false_eq_true, ite_false, ite_true,
      show 4 * M * ε + 4 * M * ε = 8 * M * ε by ring] using hh

/-- Source comparison constants from, depending only on M. -/
def radiusJetConstant (M : ℝ) : ℝ := 32 * M * (M + 1) ^ 3
/-- Source comparison constants from, depending only on M. -/
def lapseJetConstant (M : ℝ) : ℝ := 8 * M + 8 * M * (M + 1) ^ 2
/-- Source comparison constants from, depending only on M. -/
def scalarJetConstant (M : ℝ) : ℝ := (64 * M + 160 * M ^ 2) * (M + 1)

/-- Graph node GT-CT-14 (proof L.356–359): all three sources have uniformly Lipschitz jets
on balls with common radius; the two centre data may differ. -/
theorem sourceDifferenceJets {Λ t₀ δ M ε : ℝ} {F G : ℝ → ℝ} (hδ : 0 < δ)
    (hδM : 4 * M * δ ≤ 1) (hε : 0 ≤ ε)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    (hMG : 4 * (1 + |Λ| + fC2Norm t₀ δ G ^ 2) ≤ M)
    {X Y : Triple} (hX : X ∈ gtCt14Ball Λ t₀ δ F M) (hY : Y ∈ gtCt14Ball Λ t₀ δ G M)
    (h : TripleDist (deltaJ t₀ δ) X Y ε) :
    JetDist 2 (deltaJ t₀ δ) (radiusSource Λ X) (radiusSource Λ Y) (radiusJetConstant M * ε) ∧
    JetDist 1 (deltaJ t₀ δ) (lapseSource Λ t₀ δ X) (lapseSource Λ t₀ δ Y) (lapseJetConstant M * ε) ∧
    JetDist 1 (deltaJ t₀ δ) (scalarSource t₀ δ X) (scalarSource t₀ δ Y) (scalarJetConstant M * ε) := by
  set D := deltaJ t₀ δ
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨h4, -, -, hmd2⟩ := ball_small_parameters hδ hδM hMF
  have hm : 0 ≤ M := by linarith
  have hLM : |Λ| ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F)]
  have bX := ball_jetBounds hδ hδM hF hMF hX
  have bY := ball_jetBounds hδ hδM hG hMG hY
  have cwX := hX.1.2.1
  have cwY := hY.1.2.1
  have crX : ContDiffOn ℝ 2 X.1 D := hX.1.1.of_le (by norm_num)
  have crY : ContDiffOn ℝ 2 Y.1 D := hY.1.1.of_le (by norm_num)
  have smallX := ball_lapse_small hδ hδM hMF hX
  have smallY := ball_lapse_small hδ hδM hMG hY
  have de := jetDist_exp_two hu hm hε cwX cwY bX.2.1 bY.2.1 h.2.1 smallX smallY
  have be := jetBound_exp_two hu hm cwX bX.2.1 smallX
  refine ⟨?_, ?_, ?_⟩
  · have hh := jetDist_mul hu (by positivity : 0 ≤ 4 * (M + 1) ^ 2 * ε) hε
      cwX.exp cwY.exp crX crY be bY.1 de h.1.lower
    have hc := jetDist_const_mul hu (cwX.exp.mul crX) (cwY.exp.mul crY) hh (2 * |Λ|)
    have hc' : JetDist 2 D (radiusSource Λ X) (radiusSource Λ Y)
        (32 * |Λ| * (M + 1) ^ 3 * ε) := by
      have hx : EqOn (fun q => 2 * |Λ| * (Real.exp (X.2.1 q) * X.1 q)) (radiusSource Λ X) D :=
        fun _ _ => by dsimp only [radiusSource]; ring
      have hy : EqOn (fun q => 2 * |Λ| * (Real.exp (Y.2.1 q) * Y.1 q)) (radiusSource Λ Y) D :=
        fun _ _ => by dsimp only [radiusSource]; ring
      have hc0 := hc.congr hx hy
      convert hc0 using 1; simp only [abs_mul, abs_two, abs_abs]; ring
    exact hc'.mono (by dsimp [radiusJetConstant]; gcongr)
  · have cfX := fun d => pd_contDiffOn hu hX.1.2.2 d
    have cfY := fun d => pd_contDiffOn hu hY.1.2.2 d
    have sqD : ∀ d, JetDist 1 D (fun q => pd D d X.2.2 q ^ 2)
        (fun q => pd D d Y.2.2 q ^ 2) (4 * M * ε) := by
      intro d
      have hh := jetDist_mul hu hε hε (cfX d) (cfY d) (cfX d) (cfY d)
        (bX.2.2.2 d) (bY.2.2.2 d) (h.2.2.pd d) (h.2.2.pd d)
      convert hh using 1 <;> first | (funext q; ring) | ring
    have hsq := jetDist_subtract hu ((cfX false).pow 2) ((cfY false).pow 2)
      ((cfX true).pow 2) ((cfY true).pow 2) (sqD false) (sqD true)
    have he := jetDist_const_mul hu (cwX.exp.of_le (by norm_num)) (cwY.exp.of_le (by norm_num))
      de.lower (2 * |Λ|)
    have hh := jetDist_add hu (((cfX false).pow 2).sub ((cfX true).pow 2))
      (((cfY false).pow 2).sub ((cfY true).pow 2))
      (contDiffOn_const.mul (cwX.exp.of_le (by norm_num)))
      (contDiffOn_const.mul (cwY.exp.of_le (by norm_num))) hsq he
    have hh' : JetDist 1 D (lapseSource Λ t₀ δ X) (lapseSource Λ t₀ δ Y)
        ((8 * M + 8 * |Λ| * (M + 1) ^ 2) * ε) := by
      convert hh using 1 <;> simp only [pd, Bool.false_eq_true, ite_false, ite_true,
        abs_mul, abs_two, abs_abs] <;> first | rfl | ring
    exact hh'.mono (by dsimp [lapseJetConstant]; gcongr)
  · have cRX := (loc4Prod_R t₀ hδ 2 hX.1.1).1
    have cRY := (loc4Prod_R t₀ hδ 2 hY.1.1).1
    have hRX : ∀ p ∈ D, 1 / 2 ≤ loc4R t₀ δ X.1 p := fun p hp => ball_R_ge_half hδ hmd2 hX hp
    have hRY : ∀ p ∈ D, 1 / 2 ≤ loc4R t₀ δ Y.1 p := fun p hp => ball_R_ge_half hδ hmd2 hY hp
    have dR := jetDist_R hδ hX.1.1 hY.1.1 h.1
    have di := jetDist_inv_one hu hm hε cRX cRY bY.2.2.1 dR hRX hRY
    have bi := jetBound_inv_one hu hm cRX bX.2.2.1 hRX
    obtain ⟨cNX, cNY, bNY, dN⟩ := scalarNumerator_jets hδ hδM hε hF hG hMF hMG hX hY h
    have ciX : ContDiffOn ℝ 1 (fun q => (loc4R t₀ δ X.1 q)⁻¹) D :=
      (cRX.of_le (by norm_num)).inv (fun p hp => by linarith [hRX p hp])
    have ciY : ContDiffOn ℝ 1 (fun q => (loc4R t₀ δ Y.1 q)⁻¹) D :=
      (cRY.of_le (by norm_num)).inv (fun p hp => by linarith [hRY p hp])
    have hh := jetDist_mul hu (by positivity : 0 ≤ 20 * (M + 1) * ε)
      (by positivity : 0 ≤ 8 * M * ε) ciX ciY cNX cNY bi bNY di dN
    have enX : EqOn (fun q => (loc4R t₀ δ X.1 q)⁻¹ * scalarNumerator t₀ δ X q)
        (scalarSource t₀ δ X) D := fun _ _ => by dsimp [scalarNumerator, scalarSource]; ring
    have enY : EqOn (fun q => (loc4R t₀ δ Y.1 q)⁻¹ * scalarNumerator t₀ δ Y q)
        (scalarSource t₀ δ Y) D := fun _ _ => by dsimp [scalarNumerator, scalarSource]; ring
    convert hh.congr enX enY using 1; dsimp [scalarJetConstant]; ring

end CriticalCollapse.GtCt14
