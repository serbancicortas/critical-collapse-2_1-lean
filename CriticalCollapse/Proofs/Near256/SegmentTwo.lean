module

public import CriticalCollapse.Proofs.Near256.SegmentFields
public import CriticalCollapse.Proofs.Near256.SegmentData
public import CriticalCollapse.Proofs.Near256.TraceTools
public import CriticalCollapse.Proofs.Near250.Arith

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO CextO2 CextO3 CtxGs187 Ctx202 BdBondi ZClass Loc4 Loc4b DoubleNull
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-NEAR, finite bound assembly:
INV chaining and one-dimensional GLUE control the full model cone Y norm
and the radius third derivative, from any common old/far top₂ cap P. -/
theorem ctxNear_segment_two_of_bounds {Λ R a α K M τ ε P : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (ha : 0 ≤ a) (hP : 0 ≤ P)
    (hα : 1/2 < α) (hε : 0 < ε) (hτ : 3*ε < τ) (hτa : τ < a)
    (hA : modelTopTwo α (centreTriangle 0 (τ-ε)) Ω r φ ≤ ENNReal.ofReal P)
    (hB : modelTopTwo α (farBand ε τ) Ω r φ ≤ ENNReal.ofReal P) :
    coneYSize α (3*ε) (modelConeData φ (τ-3*ε)) +
      supNorm1 (Icc (τ-3*ε) τ)
        (iteratedDerivWithin 3 (fun v => r (τ-3*ε,v)) (Icc (τ-3*ε) τ)) +
      holderSemi1 (α-1/2) (Icc (τ-3*ε) τ)
        (iteratedDerivWithin 3 (fun v => r (τ-3*ε,v)) (Icc (τ-3*ε) τ)) ≤
      ENNReal.ofReal (M+a*K+K+56*P) := by
  let u := τ-3*ε
  let ℓ := 3*ε
  let E := rhoTDomain (centreTriangle 0 τ)
  let S := coneSegment u τ
  let F := pullbackRhoT φ
  let G := pullbackRhoT r
  have hℓ : 0 < ℓ := by dsimp [ℓ]; linarith only [hε]
  have hu : 0 ≤ u := sub_nonneg.mpr hτ.le
  have hwidth : τ-u = ℓ := by dsimp [u,ℓ]; ring
  have husum : u+ℓ = τ := by dsimp [u,ℓ]; ring
  have hTD := truncatedTriangle_subset_lowerRegion hdev hfill hτa
  have hsubD : centreTriangle 0 τ ⊆ D := fun p hp => (hTD hp).2.2.2
  have hsub : centreTriangle u (u+ℓ) ⊆ lowerRegion a D := by
    intro p hp
    exact hTD ⟨hu.trans hp.1,hp.2.1,by rw [← husum]; exact hp.2.2⟩
  have hs := hdev.2.2.2.2.2.1
  have hF : ContDiffOn ℝ 2 F E := contDiffOn_pullbackRhoT (hs.2.2.2.2.1.mono hsubD)
  have hG : ContDiffOn ℝ 3 G E := contDiffOn_pullbackRhoT (hs.2.2.2.1.mono hsubD)
  have uE := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle (show 0 < τ by linarith only [hε,hτ]))
  obtain ⟨hFbounds,hGbounds⟩ := ctxNear_segment_field_bounds hε hτ hα hP hF hG hA hB
  have htraceS : MapsTo (traceLine u) (Icc 0 ℓ) S := by
    intro x hx
    apply traceLine_mem_coneSegment
    rwa [hwidth]
  have htraceE : MapsTo (traceLine u) (Icc 0 ℓ) E :=
    fun x hx => coneSegment_subset_triangle hu (htraceS hx)
  have hpointS : MapsTo (outgoingTracePoint u) (Icc u τ) S :=
    fun _ hv => outgoingTracePoint_mem_coneSegment hv
  have hpointE : MapsTo (outgoingTracePoint u) (Icc u τ) E :=
    fun v hv => coneSegment_subset_triangle hu (hpointS hv)
  have hγ : ∀ s, HasDerivAt (outgoingTracePoint u) ((1/2:ℝ),(1/2:ℝ)) s := by
    intro s
    exact (((hasDerivAt_id s).sub_const u).div_const 2).prodMk
      (((hasDerivAt_id s).const_add u).div_const 2)
  have hdist : ∀ x y, zDist (outgoingTracePoint u x) (outgoingTracePoint u y) ≤ |x-y| := by
    intro x y
    apply Real.sqrt_le_iff.mpr
    refine ⟨abs_nonneg _, ?_⟩
    dsimp [outgoingTracePoint]
    nlinarith only [sq_nonneg (x-y),sq_abs (x-y)]
  have hsup2 : supNorm1 (Icc 0 ℓ)
      (iteratedDerivWithin 2 (modelConeData φ u) (Icc 0 ℓ)) ≤ ENNReal.ofReal P := by
    rw [modelConeData_pullback]
    exact line_sup_of_partials hℓ uE hF (hasDerivAt_traceLine u) htraceE
      (fun d x hx => (hFbounds d).1 _ (htraceS hx))
  have hw : coneWeightedSize 2 α ℓ (modelConeData φ u) ≤ ENNReal.ofReal (48*P) := by
    rw [modelConeData_pullback]
    convert coneWeightedSize_le_of_partials hα hℓ (show 0 ≤ 12*P by positivity)
      uE hF htraceE htraceS (fun d => (hFbounds d).2) using 1; ring
  obtain ⟨hval,hfirst⟩ := ctxNear_modelCone_low_jets hdev hb hd hNorm hℓ hsub
  have hlow : 0 ≤ M+a*K+K+P := by positivity
  have hsup : (⨆ j : Fin 3, supNorm1 (Icc 0 ℓ)
      (iteratedDerivWithin j (modelConeData φ u) (Icc 0 ℓ))) ≤ ENNReal.ofReal (M+a*K+K+P) := by
    apply iSup_le
    intro j
    fin_cases j
    · exact hval.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [hK,hP] : M+a*K ≤ M+a*K+K+P))
    · exact hfirst.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [hM,mul_nonneg ha hK,hP] : K ≤ M+a*K+K+P))
    · exact hsup2.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [hM,mul_nonneg ha hK,hK] : P ≤ M+a*K+K+P))
  have hY : coneYSize α ℓ (modelConeData φ u) ≤ ENNReal.ofReal (M+a*K+K+49*P) := by
    calc coneYSize α ℓ (modelConeData φ u) ≤ _ := add_le_add hsup hw
      _ = _ := by
        rw [← ENNReal.ofReal_add hlow (by positivity)]
        congr 1; ring
  have hsupR : supNorm1 (Icc u τ)
      (iteratedDerivWithin 3 (fun v => r (u,v)) (Icc u τ)) ≤ ENNReal.ofReal P := by
    rw [modelConeRadius_pullback]
    exact line_sup_of_partials (show u < τ by dsimp [u]; linarith only [hε]) uE hG hγ hpointE
      (fun d v hv => (hGbounds d).1 _ (hpointS hv))
  have hholR : holderSemi1 (α-1/2) (Icc u τ)
      (iteratedDerivWithin 3 (fun v => r (u,v)) (Icc u τ)) ≤ ENNReal.ofReal (6*P) := by
    rw [modelConeRadius_pullback]
    exact line_holder_of_partials (show 0 ≤ α-1/2 by linarith only [hα])
      (show u < τ by dsimp [u]; linarith only [hε]) (show 0 ≤ 6*P by positivity)
      uE hG hγ hpointE hpointS hdist (fun d => (hGbounds d).2)
  calc coneYSize α ℓ (modelConeData φ u) +
      supNorm1 (Icc u τ) (iteratedDerivWithin 3 (fun v => r (u,v)) (Icc u τ)) +
      holderSemi1 (α-1/2) (Icc u τ) (iteratedDerivWithin 3 (fun v => r (u,v)) (Icc u τ))
      ≤ _ := add_le_add (add_le_add hY hsupR) hholR
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) hP,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring

/-- Graph node CTX-NEAR, conclusion (i)
at level two: the full model cone Y norm and the third-radius cone
sup/Hölder terms are bounded by the old/far tracked quantities. -/
theorem ctxNear_segment_two {Λ R a α K M τ ε : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hα : 1/2 < α) (hε : 0 < ε) (hτ : 3*ε < τ) (hτa : τ < a) :
    coneYSize α (3*ε) (modelConeData φ (τ-3*ε)) +
      supNorm1 (Icc (τ-3*ε) τ)
        (iteratedDerivWithin 3 (fun v => r (τ-3*ε,v)) (Icc (τ-3*ε) τ)) +
      holderSemi1 (α-1/2) (Icc (τ-3*ε) τ)
        (iteratedDerivWithin 3 (fun v => r (τ-3*ε,v)) (Icc (τ-3*ε) τ)) ≤
      ENNReal.ofReal (M+a*K+K+60) *
        (1 + truncatedTopTwo α (τ-ε) Ω r φ + modelTopTwo α (farBand ε τ) Ω r φ) := by
  let W := truncatedTopTwo α (τ-ε) Ω r φ + modelTopTwo α (farBand ε τ) Ω r φ
  have hC : 0 < M+a*K+K+60 := by positivity
  by_cases hW : W = ⊤
  · have he : 1 + truncatedTopTwo α (τ-ε) Ω r φ + modelTopTwo α (farBand ε τ) Ω r φ = ⊤ := by
      rw [add_assoc]; exact (congrArg (fun t : ℝ≥0∞ => 1+t) hW).trans (add_top 1)
    rw [he,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  let P := W.toReal
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have heP : ENNReal.ofReal P = W := ENNReal.ofReal_toReal hW
  have hA : modelTopTwo α (centreTriangle 0 (τ-ε)) Ω r φ ≤ ENNReal.ofReal P := by
    rw [heP]; exact le_self_add
  have hB : modelTopTwo α (farBand ε τ) Ω r φ ≤ ENNReal.ofReal P := by
    rw [heP]; exact le_add_self
  have hbnd := ctxNear_segment_two_of_bounds hdev hb hd hNorm hfill hM hK ha hP hα hε hτ hτa hA hB
  have hlow : 0 ≤ M+a*K+K := by positivity
  have harith : M+a*K+K+56*P ≤ (M+a*K+K+60)*(1+P) := by
    nlinarith only [hP, mul_nonneg hlow hP]
  apply hbnd.trans ((ENNReal.ofReal_le_ofReal harith).trans_eq ?_)
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add zero_le_one hP,
    ENNReal.ofReal_one,heP,← add_assoc]

end CriticalCollapse.Near256
