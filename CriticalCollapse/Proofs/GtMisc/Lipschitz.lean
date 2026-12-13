module

public import CriticalCollapse.Proofs.GtMisc.Sources
public import CriticalCollapse.Proofs.GtMisc.AbelDifference

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set Abel Loc4 Loc4b Loc4D3 SmallSet2 S0R
open _root_.CriticalCollapse.Inv

/-- Graph node GT-CT-14L: subtraction commutes with
the frozen radial-time wave operator, on the closed within-domain triangle. -/
theorem gtCt14L_waveSub {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialU D (fun q => f q-g q)) p-partialV D (partialV D (fun q => f q-g q)) p =
      (partialU D (partialU D f) p-partialV D (partialV D f) p)-
      (partialU D (partialU D g) p-partialV D (partialV D g) p) := by
  have hU := partialU_sub hu (hf.differentiableOn two_ne_zero) (hg.differentiableOn two_ne_zero)
  have hV := partialV_sub hu (hf.differentiableOn two_ne_zero) (hg.differentiableOn two_ne_zero)
  have hUf : ContDiffOn ℝ 1 (partialU D f) D := contDiffOn_dirD hu hf
  have hUg : ContDiffOn ℝ 1 (partialU D g) D := contDiffOn_dirD hu hg
  have hVf : ContDiffOn ℝ 1 (partialV D f) D := contDiffOn_dirD hu hf
  have hVg : ContDiffOn ℝ 1 (partialV D g) D := contDiffOn_dirD hu hg
  rw [partialU_congr hU hp,partialV_congr hV hp,
    partialU_sub hu (hUf.differentiableOn one_ne_zero) (hUg.differentiableOn one_ne_zero) hp,
    partialV_sub hu (hVf.differentiableOn one_ne_zero) (hVg.differentiableOn one_ne_zero) hp]
  dsimp only
  ring

/-- Graph node GT-CT-14L ( and L.260): lapse-source
regularity follows from C² scalar and lapse regularity within the triangle. -/
theorem gtCt14L_lapseSource_regular {Λ t₀ δ : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) :
    ContDiffOn ℝ 1 (lapseSource Λ t₀ δ X) (deltaJ t₀ δ) := by
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hU : ContDiffOn ℝ 1 (partialU (deltaJ t₀ δ) X.2.2) (deltaJ t₀ δ) :=
    contDiffOn_dirD hu hX.2.2.1
  have hV : ContDiffOn ℝ 1 (partialV (deltaJ t₀ δ) X.2.2) (deltaJ t₀ δ) :=
    contDiffOn_dirD hu hX.2.2.1
  exact ((hV.pow 2).sub (hU.pow 2)).add
    (contDiffOn_const.mul (hX.2.1.of_le (by norm_num)).exp)

/-- Graph node GT-CT-14L: both metric differences
have the D1 representation for distinct centre traces. -/
theorem gtCt14L_metricRepresentation {Λ t₀ δ : ℝ} {F G : ℝ → ℝ}
    (hδ : 0 < δ)
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ) :
    EqOn (fun p => X.1 p-Y.1 p) (sideD (fun p => radiusSource Λ X p-radiusSource Λ Y p)) (deltaJ t₀ δ) ∧
    EqOn (fun p => X.2.1 p-Y.2.1 p)
      (sideD (fun p => lapseSource Λ t₀ δ X p-lapseSource Λ t₀ δ Y p)) (deltaJ t₀ δ) := by
  let D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hrX : ContDiffOn ℝ 2 X.1 D := hX.1.of_le (by norm_num)
  have hrY : ContDiffOn ℝ 2 Y.1 D := hY.1.of_le (by norm_num)
  have hcX := hX.2.2.2.2.2.2.2
  have hcY := hY.2.2.2.2.2.2.2
  have hz (f g : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
      (hval : ∀ t, (0,t) ∈ D → f (0,t)=g (0,t))
      (hder : ∀ t, (0,t) ∈ D → partialU D f (0,t)=partialU D g (0,t)) :
      ∀ t, (0,t) ∈ D → (f (0,t)-g (0,t)=0) ∧
        partialU D (fun p => f p-g p) (0,t)=0 := by
    intro t ht
    exact ⟨sub_eq_zero.mpr (hval t ht),
      (partialU_sub hu (hf.differentiableOn two_ne_zero)
        (hg.differentiableOn two_ne_zero) ht).trans (sub_eq_zero.mpr (hder t ht))⟩
  constructor
  · exact (gtCtD1_kge1 t₀ hδ 0
      ((gtCt14L_radiusSource_regular hX).sub (gtCt14L_radiusSource_regular hY))).2.2.2.1
      (fun p => X.1 p-Y.1 p) (hrX.sub hrY)
      (fun p hp => (gtCt14L_waveSub hu hrX hrY hp).trans
        (congrArg₂ (·-·) (hX.2.2.2.2.2.1 p hp) (hY.2.2.2.2.2.1 p hp)))
      (hz X.1 Y.1 hrX hrY
        (fun t ht => (hcX (0,t) ⟨ht,rfl⟩).1.trans (hcY (0,t) ⟨ht,rfl⟩).1.symm)
        (fun t ht => (hcX (0,t) ⟨ht,rfl⟩).2.1.trans (hcY (0,t) ⟨ht,rfl⟩).2.1.symm))
  · exact (gtCtD1_kge1 t₀ hδ 0
      ((gtCt14L_lapseSource_regular hδ hX).sub (gtCt14L_lapseSource_regular hδ hY))).2.2.2.1
      (fun p => X.2.1 p-Y.2.1 p) (hX.2.1.sub hY.2.1)
      (fun p hp => (gtCt14L_waveSub hu hX.2.1 hY.2.1 hp).trans
        (congrArg₂ (·-·) (hX.2.2.2.2.2.2.1 p hp) (hY.2.2.2.2.2.2.1 p hp)))
      (hz X.2.1 Y.2.1 hX.2.1 hY.2.1
        (fun t ht => (hcX (0,t) ⟨ht,rfl⟩).2.2.1.trans (hcY (0,t) ⟨ht,rfl⟩).2.2.1.symm)
        (fun t ht => (hcX (0,t) ⟨ht,rfl⟩).2.2.2.1.trans (hcY (0,t) ⟨ht,rfl⟩).2.2.2.1.symm))

/-- Graph node GT-CT-14L: the exact two
low-norm Lipschitz bounds, for arbitrary classUJ solutions and C² centre traces.
The source's delta_X1 threshold implies the two smallness clauses used here;
no higher-order or global ContDiff hypothesis is imposed. -/
theorem gtCt14L_lowLipschitz {Λ t₀ δ k : ℝ} {F G : ℝ → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hsmall : 40*k^4*δ ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀+δ)))
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ)
    (hbX : LowerOrderBounds Λ t₀ δ k X) (hbY : LowerOrderBounds Λ t₀ δ k Y) :
    lambdaLow (deltaJ t₀ δ) (fun p => X.1 p-Y.1 p)
      (fun p => X.2.1 p-Y.2.1 p) (fun p => X.2.2 p-Y.2.2 p) ≤
        2*traceDerivativeSize t₀ δ (fun t => F t-G t) ∧
    fieldOrderNorm 2 (deltaJ t₀ δ) (fun p => X.1 p-Y.1 p) ≤
      28*k^4*δ*traceDerivativeSize t₀ δ (fun t => F t-G t) := by
  have hs := gtCt14L_sourceBounds hδ hδ1 hX hY hbX hbY
  obtain ⟨hr,hω⟩ := gtCt14L_metricRepresentation hδ hX hY
  exact gtCt14L_operatorClosure hδ hbX.one hsmall
    ((gtCt14L_radiusSource_regular hX).sub (gtCt14L_radiusSource_regular hY))
    (((gtCt14L_lapseSource_regular hδ hX).sub (gtCt14L_lapseSource_regular hδ hY)).continuousOn)
    (((ctxRepr_scalarEquation hδ hX).1.sub (ctxRepr_scalarEquation hδ hY).1).continuousOn)
    hr hω (gtCt14L_scalarRepresentationBound hδ hF hG hX hY)
    (fun p hp => (hs p hp).2.2.1)
    (fun p hp => ⟨(hs p hp).2.2.2.1,(hs p hp).2.2.2.2⟩)
    (fun p hp => (hs p hp).2.1) (fun p hp => (hs p hp).1)

/--: the displayed small-triangle threshold for
CTX-X1; beta and ell₁ enter only the additional Holder restriction. -/
noncomputable def deltaX1 (k ell₁ β : ℝ) : ℝ :=
  min 1 (min ((40*k^4)⁻¹) ((16000*k^4*ell₁^2)^(-1/(1-β))))

/-- Graph node GT-CT-14L: the two exact target
bounds under the displayed source delta_X1 threshold. The estimate holds for
any ell₁,beta, hence in particular ell₁=4k+Z₁(X)+Z₁(Y) and beta=alpha-1/2.
The lower-order bound carrier expands exactly k≥max_i k(X_i,Δ_J). -/
theorem gtCt14L {Λ t₀ δ k ell₁ β : ℝ} {F G : ℝ → ℝ}
    (hδ : 0 < δ) (hthreshold : δ ≤ deltaX1 k ell₁ β)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀+δ)))
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ)
    (hbX : LowerOrderBounds Λ t₀ δ k X) (hbY : LowerOrderBounds Λ t₀ δ k Y) :
    lambdaLow (deltaJ t₀ δ) (fun p => X.1 p-Y.1 p)
      (fun p => X.2.1 p-Y.2.1 p) (fun p => X.2.2 p-Y.2.2 p) ≤
        2*traceDerivativeSize t₀ δ (fun t => F t-G t) ∧
    fieldOrderNorm 2 (deltaJ t₀ δ) (fun p => X.1 p-Y.1 p) ≤
      28*k^4*δ*traceDerivativeSize t₀ δ (fun t => F t-G t) := by
  have hδ1 : δ ≤ 1 := hthreshold.trans (min_le_left _ _)
  have hδk : δ ≤ (40*k^4)⁻¹ :=
    hthreshold.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hk : 0 < 40*k^4 := by have hk := hbX.one; positivity
  have hsmall : 40*k^4*δ ≤ 1 := by
    have he := (le_div_iff₀ hk).1 (show δ ≤ 1/(40*k^4) by simpa only [one_div] using hδk)
    nlinarith only [he]
  exact gtCt14L_lowLipschitz hδ hδ1 hsmall hF hG hX hY hbX hbY

end CriticalCollapse.GtMisc
