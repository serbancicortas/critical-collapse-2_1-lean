module

public import CriticalCollapse.Proofs.ReadyD179.Words
public import CriticalCollapse.Proofs.Znorm186.Algebra
public import CriticalCollapse.Proofs.Loc4Tame157.Norms

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 CtxSmall Loc4 Loc4b Loc4Tame157 Loc4D3 _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph nodes CTX-MT2, C3X-H2 and C3X-H3: the two existing ordered-word conventions agree. -/
theorem foldr_pd_eq_wordPartial (D : Set (ℝ × ℝ)) (w : List Bool) (f : ℝ × ℝ → ℝ) :
    w.foldr (fun b g => pd D b g) f = GGGou2.wordPartial D w f := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change pd D b (w.foldr (fun b g => pd D b g) f) = _
    rw [ih]
    cases b <;> rfl

/-- Graph node CTX-MT2: every ordered top jet
is bounded by the existing exact-order sup seminorm on the closed domain. -/
theorem abs_foldr_pd_le_orderNorm {D : Set (ℝ × ℝ)}
    (hD : IsCompact D) (hu : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D)
    (w : List Bool) (hw : w.length = n) {p : ℝ × ℝ} (hp : p ∈ D) :
    |w.foldr (fun b g => pd D b g) f p| ≤ fieldOrderNorm n D f := by
  rw [foldr_pd_eq_wordPartial, GGGou2.wordPartial_eq_canonical hu hcl w hf hw.le hp]
  have hc : w.count true+w.count false = n := by rw [GGGou2.word_counts,hw]
  have hreg : ContDiffOn ℝ (w.count true+w.count false : ℕ) f D := by rw [hc]; exact hf
  simpa only [hc] using mixed_le_orderNorm hD hu hreg hp

/-- Graph node CTX-MT2: the actual scalar and
lapse top Z factors have norm at most `T+3Z₂`, where T is exactly
the source top sup size, rather than an additional free hypothesis. -/
theorem ctxMt2_topScalarLapse {Λ t₀ δ α Z : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hZ0 : 0 ≤ Z)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hz : CtxSmall.levelTwoSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal Z) :
    (∀ i j : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j X.2.1)) ≤
      ENNReal.ofReal (topTripleNorm 2 (deltaJ t₀ δ) X+3*Z)) ∧
    (∀ i j : Bool, zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) i (pd (deltaJ t₀ δ) j X.2.2)) ≤
      ENNReal.ofReal (topTripleNorm 2 (deltaJ t₀ δ) X+3*Z)) := by
  let D := deltaJ t₀ δ
  let T := topTripleNorm 2 D X
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hc := isCompact_deltaJ t₀ δ
  have hcl := subset_closure_interior_deltaJ t₀ hδ
  have hT0 : 0 ≤ T := topTripleNorm_nonneg 2 D X
  have hωT : fieldOrderNorm 2 D X.2.1 ≤ T := by
    dsimp [T,topTripleNorm]
    linarith [fieldOrderNorm_nonneg 3 D X.1,fieldOrderNorm_nonneg 2 D X.2.2]
  have hφT : fieldOrderNorm 2 D X.2.2 ≤ T := by
    dsimp [T,topTripleNorm]
    linarith [fieldOrderNorm_nonneg 3 D X.1,fieldOrderNorm_nonneg 2 D X.2.1]
  have hωZ : c3xWeightedDerivativeSize 2 α D X.2.1 ≤ ENNReal.ofReal Z :=
    (le_trans le_add_self le_self_add).trans hz
  have hφZ : c3xWeightedDerivativeSize 2 α D X.2.2 ≤ ENNReal.ofReal Z := le_add_self.trans hz
  have key (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 2 f D)
      (hfT : fieldOrderNorm 2 D f ≤ T) (hfZ : c3xWeightedDerivativeSize 2 α D f ≤ ENNReal.ofReal Z)
      (i j : Bool) : zNorm α D (pd D i (pd D j f)) ≤ ENNReal.ofReal (T+3*Z) := by
    have hs : supNorm D (pd D i (pd D j f)) ≤ ENNReal.ofReal T := by
      apply supNorm_le_ofReal
      intro p hp
      exact (abs_foldr_pd_le_orderNorm hc hu hcl hf [i,j] rfl hp).trans hfT
    have hz' := (CtxSmall3.ctxL1_secondSemi_le_size i j).trans hfZ
    refine (add_le_add hs hz').trans ?_
    rw [← ENNReal.ofReal_add hT0 hZ0]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨key X.2.1 hX.2.1 hωT hωZ,key X.2.2 hX.2.2.1 hφT hφZ⟩

/-- Graph node CTX-MT2 (428): the order-three
radius maximum in the flat-word convention is bounded by the source
foldr-word maximum; both enumerate all ordered third partials. -/
theorem zTop_three_le_weightedSize {D : Set (ℝ × ℝ)} {α : ℝ} {f : ℝ × ℝ → ℝ} :
    zTop 3 α D f ≤ c3xWeightedDerivativeSize 3 α D f := by
  unfold zTop c3xWeightedDerivativeSize
  refine iSup_le fun w => ?_
  have hh := le_iSup (fun v : Fin 3 → Bool =>
    zSemi α D ((List.ofFn v).foldr (fun b g => pd D b g) f))
    (fun b : Fin 3 => if b = 0 then w 2 else if b = 1 then w 1 else w 0)
  have he : List.ofFn w = [w 0,w 1,w 2] := by simp [List.ofFn_succ]
  rw [he,flatWord_three]
  simpa [List.ofFn_succ] using hh

end CriticalCollapse.Znorm186
