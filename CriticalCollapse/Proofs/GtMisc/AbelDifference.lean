module

public import CriticalCollapse.Proofs.GtMisc.LowEstimate

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set Abel Loc4 Loc4b Loc4D3 SmallSet2 S0R Flat
open _root_.CriticalCollapse.Inv

/-- and L.264: the sup norm of the within-J derivative
of the trace difference, with value zero on an empty interval. -/
noncomputable def traceDerivativeSize (t₀ δ : ℝ) (F : ℝ → ℝ) : ℝ :=
  max 0 (sSup ((fun t => |derivWithin F (Icc t₀ (t₀+δ)) t|) '' Icc t₀ (t₀+δ)))

/-- Graph node GT-CT-14L: the trace derivative
supremum is finite and bounds every within-interval trace derivative. -/
theorem gtCt14L_traceDerivative_bound {t₀ δ : ℝ} (hδ : 0 < δ)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (Icc t₀ (t₀+δ))) :
    0 ≤ traceDerivativeSize t₀ δ F ∧
    ∀ t ∈ Icc t₀ (t₀+δ), |derivWithin F (Icc t₀ (t₀+δ)) t| ≤ traceDerivativeSize t₀ δ F := by
  have hcont := (hF.continuousOn_derivWithin (uniqueDiffOn_Icc (by linarith)) le_rfl).abs
  have hb := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  exact ⟨le_max_left _ _,fun t ht => (le_csSup hb (mem_image_of_mem _ ht)).trans (le_max_right _ _)⟩

/-- Graph node GT-CT-14L: the Abel contribution
has first coordinate seminorm at most the within-J derivative sup norm,
including both endpoints and the centre. -/
theorem gtCt14L_abelFirst {t₀ δ : ℝ} (hδ : 0 < δ)
    {F : ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (Icc t₀ (t₀+δ))) :
    fieldOrderNorm 1 (deltaJ t₀ δ) (fun p => flatA F p.2 p.1) ≤ traceDerivativeSize t₀ δ F := by
  obtain ⟨hE,hb⟩ := gtCt14L_traceDerivative_bound hδ hF
  apply gtCt14Uniqueness_orderOneNorm (uniqueDiffOn_deltaJ t₀ hδ)
    (flACm3_contDiffOn hδ hF) hE
  intro p hp
  have hU := flACm3_word_formula hδ hF [true] (by simp) p hp
  have hV := flACm3_word_formula hδ hF [false] (by simp) p hp
  have hUb := flACm3_weighted_average_bound hb 1 p hp
  have hVb := flACm3_weighted_average_bound hb 0 p hp
  simp only [flatWordDerivative,flatDρ,List.length_cons,List.length_nil,
    List.count_cons_self,List.count_nil,zero_add,iteratedDerivWithin_one] at hU
  simp only [flatWordDerivative,flatDt,List.length_cons,List.length_nil,
    List.count_cons_of_ne (by decide : false ≠ true),List.count_nil,zero_add,
    iteratedDerivWithin_one] at hV
  constructor
  · change |flatDρ (flatTriangle t₀ δ) (fun q => flatA F q.2 q.1) p| ≤ _
    rw [flatDρ,hU]
    exact hUb
  · change |flatDt (flatTriangle t₀ δ) (fun q => flatA F q.2 q.1) p| ≤ _
    rw [flatDt,hV]
    exact hVb

/-- Graph node GT-CT-14L: the Abel average respects
subtraction for data continuous on J; no global extensions are assumed. -/
theorem gtCt14L_abelSub {t₀ δ : ℝ} {F G : ℝ → ℝ}
    (hF : ContinuousOn F (Icc t₀ (t₀+δ))) (hG : ContinuousOn G (Icc t₀ (t₀+δ))) :
    EqOn (fun p => flatA (fun t => F t-G t) p.2 p.1)
      (fun p => flatA F p.2 p.1-flatA G p.2 p.1) (deltaJ t₀ δ) := by
  intro p hp
  have hmaps : MapsTo (fun θ => p.2+p.1*Real.sin θ)
      (uIcc (-(Real.pi/2)) (Real.pi/2)) (Icc t₀ (t₀+δ)) := by
    intro θ _
    exact flACm3_argument_mem hp ⟨Real.neg_one_le_sin θ,Real.sin_le_one θ⟩
  have hcont : Continuous (fun θ : ℝ => p.2+p.1*Real.sin θ) := by fun_prop
  have hFi := (hF.comp hcont.continuousOn hmaps).intervalIntegrable (μ := MeasureTheory.volume)
  have hGi := (hG.comp hcont.continuousOn hmaps).intervalIntegrable (μ := MeasureTheory.volume)
  simp only [flatA_eq_theta,one_mul]
  simp only [Function.comp_def] at hFi hGi
  rw [intervalIntegral.integral_sub hFi hGi]
  ring

/-- Graph node GT-CT-14L ( and L.264): first derivative
seminorms are subadditive on a compact triangle, in the landed exact-order norm. -/
theorem gtCt14L_firstNorm_add {t₀ δ : ℝ} (hδ : 0 < δ)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (deltaJ t₀ δ))
    (hg : ContDiffOn ℝ 1 g (deltaJ t₀ δ)) :
    fieldOrderNorm 1 (deltaJ t₀ δ) (fun p => f p+g p) ≤
      fieldOrderNorm 1 (deltaJ t₀ δ) f+fieldOrderNorm 1 (deltaJ t₀ δ) g := by
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  apply gtCt14Uniqueness_orderOneNorm hu (hf.add hg)
    (add_nonneg (fieldOrderNorm_nonneg _ _ _) (fieldOrderNorm_nonneg _ _ _))
  intro p hp
  have hfu := abs_fieldPartial_le_orderNorm (isCompact_deltaJ t₀ δ) hu hf hp (fun _ => 0)
  have hfv := abs_fieldPartial_le_orderNorm (isCompact_deltaJ t₀ δ) hu hf hp (fun _ => 1)
  have hgu := abs_fieldPartial_le_orderNorm (isCompact_deltaJ t₀ δ) hu hg hp (fun _ => 0)
  have hgv := abs_fieldPartial_le_orderNorm (isCompact_deltaJ t₀ δ) hu hg hp (fun _ => 1)
  rw [fieldPartial_rho hu 1 hf hp] at hfu
  rw [fieldPartial_t hu 1 hf hp] at hfv
  rw [fieldPartial_rho hu 1 hg hp] at hgu
  rw [fieldPartial_t hu 1 hg hp] at hgv
  simp only [Function.iterate_one] at hfu hfv hgu hgv
  constructor
  · rw [partialU_add hu (hf.differentiableOn one_ne_zero) (hg.differentiableOn one_ne_zero) hp]
    exact (abs_add_le _ _).trans (add_le_add hfu hgu)
  · rw [partialV_add hu (hf.differentiableOn one_ne_zero) (hg.differentiableOn one_ne_zero) hp]
    exact (abs_add_le _ _).trans (add_le_add hfv hgv)

/-- Graph node GT-CT-14L ( and L.264): the actual
scalar difference has the flat trace contribution plus the first-order norm
of the scalar-source difference operator. -/
theorem gtCt14L_scalarRepresentationBound {Λ t₀ δ : ℝ} {F G : ℝ → ℝ}
    (hδ : 0 < δ) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀+δ)))
    {X Y : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ classUJ Λ F t₀ δ) (hY : Y ∈ classUJ Λ G t₀ δ) :
    fieldOrderNorm 1 (deltaJ t₀ δ) (fun p => X.2.2 p-Y.2.2 p) ≤
      traceDerivativeSize t₀ δ (fun t => F t-G t)+
      fieldOrderNorm 1 (deltaJ t₀ δ) (sideS (fun p => scalarSource t₀ δ X p-scalarSource t₀ δ Y p)) := by
  have hNX := (ctxRepr_scalarEquation hδ hX).1
  have hNY := (ctxRepr_scalarEquation hδ hY).1
  have hlinS := S0R.sideS_sub hNX.continuousOn hNY.continuousOn
  have hlinA := gtCt14L_abelSub hF.continuousOn hG.continuousOn
  have hrepX := (ctxRepr hδ hX).2.2
  have hrepY := (ctxRepr hδ hY).2.2
  have heq : EqOn (fun p => X.2.2 p-Y.2.2 p)
      (fun p => flatA (fun t => F t-G t) p.2 p.1+
        sideS (fun q => scalarSource t₀ δ X q-scalarSource t₀ δ Y q) p) (deltaJ t₀ δ) := by
    intro p hp
    dsimp only
    have hx := hrepX hp
    have hy := hrepY hp
    have ha := hlinA hp
    have hs := hlinS hp
    dsimp only at hx hy ha hs
    linarith only [hx,hy,ha,hs]
  rw [gtCt14Uniqueness_orderNorm_congr 1 heq]
  have hFG : ContDiffOn ℝ 1 (fun t => F t-G t) (Icc t₀ (t₀+δ)) :=
    (hF.sub hG).of_le (by norm_num)
  exact (gtCt14L_firstNorm_add hδ (flACm3_contDiffOn hδ hFG)
    (SideS2.gtCtS3a_oneDerivative (hNX.sub hNY).continuousOn).1).trans
    (add_le_add (gtCt14L_abelFirst hδ hFG) le_rfl)

end CriticalCollapse.GtMisc
