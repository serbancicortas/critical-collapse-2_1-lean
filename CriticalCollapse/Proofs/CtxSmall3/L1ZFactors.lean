module

public import CriticalCollapse.Proofs.CtxSmall3.L1SourceSup
public import CriticalCollapse.Proofs.ZClass.Z1Z2
public import CriticalCollapse.Proofs.Loc4b.ProdExp
public import CriticalCollapse.Proofs.CtxSmall3.MT2Threshold

@[expose] public section

namespace CriticalCollapse.CtxSmall3

open Set CentreExt DoubleNull Loc4b Loc4 SmallSet2 CtxSmall2 ZClass
open scoped ENNReal

/--: pointwise within-domain first partial bounds
control the exact `|f|₁` carrier used in C3X-Z1. -/
theorem ctxL1_c1Semi_le {E : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {k : ℝ}
    (hb : ∀ j : Bool, ∀ p ∈ E, |pd E j f p| ≤ k) :
    c1Semi E f ≤ ENNReal.ofReal k := by
  unfold c1Semi
  apply iSup₂_le
  intro p hp
  apply ENNReal.ofReal_le_ofReal
  have hu := hb true p hp
  have hv := hb false p hp
  change |fderivWithin ℝ f E p (1,0)| ≤ k at hu
  change |fderivWithin ℝ f E p (0,1)| ≤ k at hv
  exact max_le hu hv

/-- Graph node CTX-L1: for an actual C¹ factor
on the source sideways triangle, a uniform value and first-jet bound k
give the exact source `‖f‖_Z ≤ 4k`. -/
theorem ctxL1_zNorm_le_four {t₀ δ α k : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hα : 1/2 < α) (hα1 : α < 1) (hk : 0 ≤ k)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ))
    (h0 : ∀ p ∈ deltaJ t₀ δ, |f p| ≤ k)
    (h1 : ∀ j : Bool, ∀ p ∈ deltaJ t₀ δ,
      |pd (deltaJ t₀ δ) j f p| ≤ k) :
    zNorm α (deltaJ t₀ δ) f ≤ ENNReal.ofReal (4*k) := by
  have hZ := (c3xZ1_lipschitz t₀ δ α hδ hδ1 hα hα1 f hf).2
  have hs := supNorm_le_ofReal h0
  have hd := ctxL1_c1Semi_le h1
  calc
    zNorm α (deltaJ t₀ δ) f ≤
        supNorm (deltaJ t₀ δ) f + 3*c1Semi (deltaJ t₀ δ) f := hZ
    _ ≤ ENNReal.ofReal k + 3*ENNReal.ofReal k := by gcongr
    _ = ENNReal.ofReal (4*k) := by
      have hmul : (3:ℝ≥0∞)*ENNReal.ofReal k = ENNReal.ofReal (3*k) := by
        rw [show (3:ℝ≥0∞) = ENNReal.ofReal (3:ℝ) by norm_num,
          ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
      rw [hmul,← ENNReal.ofReal_add hk (by positivity : 0 ≤ 3*k)]
      congr 1
      ring

/-- Graph node CTX-L1: the actual reciprocal
radius Q of any U_J solution obeys `‖Q‖_Z ≤ 4k` from the κ hypothesis.
The positivity needed for reciprocal C¹ regularity comes from CTX-REPR. -/
theorem ctxL1_quotient_zNorm {Λ t₀ δ α k : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    zNorm α (deltaJ t₀ δ) (fun p => (loc4R t₀ δ X.1 p)⁻¹) ≤
      ENNReal.ofReal (4*k) := by
  rcases hκ with ⟨hk,_hΛ,_hω0,_hexp,_hr1,_hr2,_hω1,_hφ1,hQ0,hQ1⟩
  obtain ⟨hR,_hfac,hRpos⟩ := ctxRepr_radiusFactor hδ hX
  have hQreg : ContDiffOn ℝ 1 (fun p => (loc4R t₀ δ X.1 p)⁻¹)
      (deltaJ t₀ δ) :=
    (hR.of_le (by norm_num)).inv (fun p hp => (hRpos p hp).ne')
  exact ctxL1_zNorm_le_four hδ hδ1 hα hα1 (by linarith) hQreg hQ0 hQ1

/-- Graph node CTX-L1: the actual exponential
factor has `‖e^ω‖_Z ≤ 4k²`, derived from κ and the within-domain
chain rule rather than assumed as a separate source bound. -/
theorem ctxL1_exp_zNorm {Λ t₀ δ α k : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    zNorm α (deltaJ t₀ δ) (fun p => Real.exp (X.2.1 p)) ≤
      ENNReal.ofReal (4*k^2) := by
  rcases hκ with ⟨hk,_hΛ,_hω0,hexp,_hr1,_hr2,hω1,_hφ1,_hQ0,_hQ1⟩
  let E := deltaJ t₀ δ
  have hE : UniqueDiffOn ℝ E := uniqueDiffOn_deltaJ t₀ hδ
  have hω : ContDiffOn ℝ 1 X.2.1 E := hX.2.1.of_le (by norm_num)
  have hEreg : ContDiffOn ℝ 1 (fun p => Real.exp (X.2.1 p)) E := hω.exp
  have h0 : ∀ p ∈ E, |Real.exp (X.2.1 p)| ≤ k^2 := by
    intro p hp
    rw [abs_of_pos (Real.exp_pos _)]
    have he := hexp p hp
    simp only [Real.log_exp] at he
    have hh := (Real.exp_le_exp.mpr (le_abs_self (X.2.1 p))).trans he
    nlinarith [sq_nonneg (k-1)]
  have h1 : ∀ j : Bool, ∀ p ∈ E,
      |pd E j (fun p => Real.exp (X.2.1 p)) p| ≤ k^2 := by
    intro j p hp
    have hωj := hω1 j p hp
    have he := hexp p hp
    simp only [Real.log_exp] at hωj he
    have he' : Real.exp (X.2.1 p) ≤ k :=
      (Real.exp_le_exp.mpr (le_abs_self _)).trans he
    cases j
    · change |dirD E (0,1) (fun p => Real.exp (X.2.1 p)) p| ≤ _
      rw [dirD_exp hE (0,1) (hω.differentiableOn (by norm_num)) hp,abs_mul]
      change |dirD E (0,1) X.2.1 p| ≤ k at hωj
      rw [abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (X.2.1 p) * |dirD E (0,1) X.2.1 p| ≤ k*k :=
          mul_le_mul he' hωj (abs_nonneg _) (by linarith)
        _ = k^2 := by ring
    · change |dirD E (1,0) (fun p => Real.exp (X.2.1 p)) p| ≤ _
      rw [dirD_exp hE (1,0) (hω.differentiableOn (by norm_num)) hp,abs_mul]
      change |dirD E (1,0) X.2.1 p| ≤ k at hωj
      rw [abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (X.2.1 p) * |dirD E (1,0) X.2.1 p| ≤ k*k :=
          mul_le_mul he' hωj (abs_nonneg _) (by linarith)
        _ = k^2 := by ring
  exact ctxL1_zNorm_le_four hδ hδ1 hα hα1 (by positivity) hEreg h0 h1

/-- Graph node CTX-MT2, lower-order factor
subcase: the actual Q and e^ω factors are both bounded by the source
`ℓ=64k³(1+z₁)` in the exact Z norm. -/
theorem ctxMt2_qExp_lowerFactors {Λ t₀ δ α k z₁ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1)
    (hz : 0 ≤ z₁)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    zNorm α (deltaJ t₀ δ) (fun p => (loc4R t₀ δ X.1 p)⁻¹) ≤
        ENNReal.ofReal (mt2Ell k z₁) ∧
      zNorm α (deltaJ t₀ δ) (fun p => Real.exp (X.2.1 p)) ≤
        ENNReal.ofReal (mt2Ell k z₁) := by
  have hk := hκ.1
  have hQ := ctxL1_quotient_zNorm hδ hδ1 hα hα1 hX hκ
  have hE := ctxL1_exp_zNorm hδ hδ1 hα hα1 hX hκ
  have hbound1 : 4*k ≤ mt2Ell k z₁ := by
    dsimp [mt2Ell]
    nlinarith [mul_nonneg (by linarith : 0 ≤ z₁) (by positivity : 0 ≤ k^3),
      sq_nonneg (k-1)]
  have hbound2 : 4*k^2 ≤ mt2Ell k z₁ := by
    dsimp [mt2Ell]
    nlinarith [mul_nonneg (by linarith : 0 ≤ z₁) (by positivity : 0 ≤ k^3),
      sq_nonneg (k-1)]
  exact ⟨hQ.trans (ENNReal.ofReal_le_ofReal hbound1),
    hE.trans (ENNReal.ofReal_le_ofReal hbound2)⟩

/-- Graph node CTX-MT2, lower-order factor
subcase: r and each of its first within-domain partials have source
Z norm at most `4k`, hence at most `ℓ`. -/
theorem ctxMt2_radius_lowerFactors {Λ t₀ δ α k z₁ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1)
    (hz : 0 ≤ z₁)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1)) :
    zNorm α (deltaJ t₀ δ) X.1 ≤ ENNReal.ofReal (mt2Ell k z₁) ∧
      ∀ j : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) j X.1) ≤
        ENNReal.ofReal (mt2Ell k z₁) := by
  rcases hκ with ⟨hk,hΛ,hω0,hexp,hr1,hr2,hω1,hφ1,hQ0,hQ1⟩
  have hκ' : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1) :=
    ⟨hk,hΛ,hω0,hexp,hr1,hr2,hω1,hφ1,hQ0,hQ1⟩
  have hval := ctxL1_radius_value hδ hδ1 hX hκ'
  have hk0 : 0 ≤ k := by linarith
  have hℓ : 4*k ≤ mt2Ell k z₁ := by
    dsimp [mt2Ell]
    nlinarith [mul_nonneg (by linarith : 0 ≤ z₁) (by positivity : 0 ≤ k^3),
      sq_nonneg (k-1)]
  have hrZ := ctxL1_zNorm_le_four hδ hδ1 hα hα1 hk0
    (hX.1.of_le (by norm_num)) hval hr1
  constructor
  · exact hrZ.trans (ENNReal.ofReal_le_ofReal hℓ)
  intro j
  have hD : UniqueDiffOn ℝ (deltaJ t₀ δ) := uniqueDiffOn_deltaJ t₀ hδ
  have hreg : ContDiffOn ℝ 1 (pd (deltaJ t₀ δ) j X.1) (deltaJ t₀ δ) :=
    GC3.pd_contDiffOn hD (hX.1.of_le (by norm_num)) j
  have h0 : ∀ p ∈ deltaJ t₀ δ,
      |pd (deltaJ t₀ δ) j X.1 p| ≤ k := hr1 j
  have h1 : ∀ j₁ : Bool, ∀ p ∈ deltaJ t₀ δ,
      |pd (deltaJ t₀ δ) j₁ (pd (deltaJ t₀ δ) j X.1) p| ≤ k :=
    fun j₁ p hp => hr2 j₁ j p hp
  exact (ctxL1_zNorm_le_four hδ hδ1 hα hα1 hk0 hreg h0 h1).trans
    (ENNReal.ofReal_le_ofReal hℓ)

end CriticalCollapse.CtxSmall3
