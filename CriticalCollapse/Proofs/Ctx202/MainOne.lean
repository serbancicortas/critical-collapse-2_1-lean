module

public import CriticalCollapse.Proofs.Ctx202.OneData

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b Flat Abel GtCt14 SmallSet2
open CtxSmall CtxSmall2 CtxSmall3 YClass GAb1 Ab3Full
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/--: the exact source level-one a priori threshold.
Its constants depend only on alpha and the lower-order size k. -/
noncomputable def deltaM1 (α k : ℝ) : ℝ :=
  min (min 1 ((1500*k^5)^(-(1/(1-(α-1/2))))))
    ((640*ctxAb1CA α*cA α*k^3)^(-(1/(1-(α-1/2)))))

/-- Graph node CTX-MT1: both source clauses,
with the exact threshold and actual cone trace, without a finiteness premise.
Norms of the centre data are on the interval translated to vertex zero;
C1 norms use the audited source sum convention. -/
theorem ctxMt1 {Λ α t₀ δ k : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hκ : LowerOrderSizeBound Λ k (deltaJ t₀ δ)
      (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R t₀ δ X.1))
    (hw : δ ≤ deltaM1 α k) :
    sourceC1HolderNorm (α-1/2) δ (fun x => F (t₀+x)) ≤
      2*ctxAb1CA α*sourceY1Norm α δ (outgoingTraceData X.2.2 t₀)+1 ∧
    levelOneSize α (deltaJ t₀ δ) X ≤
      ENNReal.ofReal (2*cA α*sourceC1HolderNorm (α-1/2) δ (fun x => F (t₀+x))+1) := by
  let N := sourceC1HolderNorm (α-1/2) δ (fun x => F (t₀+x))
  let f := outgoingTraceData X.2.2 t₀
  let K := outgoingTraceData (sideS (scalarSource t₀ δ X)) t₀
  let z := (levelOneSize α (deltaJ t₀ δ) X).toReal
  let d := δ^(1-(α-1/2))
  have hwidth := hw.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hwidth.trans (min_le_left _ _)
  have hk : 0 < k := by linarith [hκ.1]
  have hCA : 1 ≤ cA α := by
    have : 0 < 1-α := by linarith
    unfold cA
    have : 0 < 9/(1-α) := by positivity
    linarith
  have hA1 := (ctxAb1_constants_nonneg ⟨hα,hα1⟩).2.2
  have hN := (ctxRepr_scalarEquation hδ hX).1
  have hS := SideS3.gtCtS0_C2 hδ hN
  have hf : MemY1 α δ f := trace_mem_one hα hα1 hδ hX.2.2.1
  have hK : MemY1 α δ K := trace_mem_one hα hα1 hδ hS
  obtain ⟨hg,hsub⟩ := sourceY1_sub hδ hf hK
  have he : EqOn (flatCone 0 (fun x => F (t₀+x))) (f-K) (Icc 0 δ) := by
    intro x hx
    have ht := Mt2Fix201.ctxMt2_trace_identity hδ hX x hx
    change flatCone 0 (fun x => F (t₀+x)) x = f x-K x
    change f x = flatCone 0 (fun x => F (t₀+x)) x+K x at ht
    linarith
  have hm : MapsTo (fun x : ℝ => t₀+x) (Icc 0 δ) (Icc t₀ (t₀+δ)) := by
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  have hFc : ContinuousOn (fun x => F (t₀+x)) (Icc 0 δ) :=
    (hF.comp (contDiff_const.add contDiff_id).contDiffOn hm).continuousOn
  have hinv := (flAb_inversion hδ hg.1).2.2.2 _ hFc he
  have hAB := (ctxAb1_norm_bound ⟨hα,hα1⟩ hδ hδ1 hg)
  rw [← source_holder_congr hinv] at hAB
  have hdata : N ≤ ctxAb1CA α*(sourceY1Norm α δ f+sourceY1Norm α δ K) :=
    hAB.trans (mul_le_mul_of_nonneg_left hsub hA1.le)
  have hHolderInv := (ctxAb1 ⟨hα,hα1⟩ hδ hδ1 hg).1.2
  have hHolder : BddAbove (holderSet (α-1/2) δ
      (derivWithin (fun x => F (t₀+x)) (Icc 0 δ))) := by
    obtain ⟨C,hC⟩ := hHolderInv
    refine ⟨C,?_⟩
    rintro v ⟨x,hx,y,hy,hxy,rfl⟩
    rw [derivWithin_congr hinv (hinv hx),derivWithin_congr hinv (hinv hy)]
    exact hC ⟨x,hx,y,hy,hxy,rfl⟩
  have hN0 : 0 ≤ N := by
    have hh : 0 ≤ YClass.holderSemi (α-1/2) δ
        (derivWithin (fun x => F (t₀+x)) (Icc 0 δ)) := by
      apply Real.sSup_nonneg
      rintro v ⟨x,hx,y,hy,hxy,rfl⟩
      positivity
    dsimp [N,sourceC1HolderNorm,sourceC1Norm]
    linarith [YClass.supNorm_nonneg (ℓ := δ) (F := fun x => F (t₀+x)),
      YClass.supNorm_nonneg (ℓ := δ) (F := derivWithin (fun x => F (t₀+x)) (Icc 0 δ))]
  have hZ := ctxL1_levelOne hΛ hδ hα hα1 hF hX hκ hwidth
  have hZ' : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal (2*cA α*N+1) := by
    refine hZ.trans ((add_le_add (mul_le_mul' le_rfl (shifted_holder_le hHolder)) le_rfl).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 2*cA α),
      ← ENNReal.ofReal_one,← ENNReal.ofReal_add (by positivity) (by norm_num)]
  have hzfin := ctxL1_finite hδ hα1 hX
  have hz : levelOneSize α (deltaJ t₀ δ) X ≤ ENNReal.ofReal z :=
    le_of_eq (ENNReal.ofReal_toReal hzfin.ne).symm
  have hzbound : z ≤ 2*cA α*N+1 := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hZ'
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*cA α*N+1)] using hh
  have hsource := ctxL1_sourceNorm hδ hδ1 hα hα1 ENNReal.toReal_nonneg hX hκ hz
  rw [weightedSize_eq_zTop] at hsource
  have htrace := trace_one_bound hα hδ (by positivity : 0 ≤ 80*k^3*d*(1+z))
    (hS.of_le (by norm_num)) hsource
  have hKbound : sourceY1Norm α δ K ≤ 320*k^3*d*(1+cA α*N) := by
    have hh := mul_le_mul_of_nonneg_left hzbound (by positivity : 0 ≤ 160*k^3*d)
    dsimp only [K] at *
    nlinarith [htrace,hh]
  let c := 320*ctxAb1CA α*cA α*k^3
  have hc : 0 < c := by dsimp [c]; positivity
  have hsmall : c*d ≤ 1/2 := by
    apply ctxMt2_threshold_coefficient hc hδ.le (by linarith : α-1/2 < 1)
    convert hw.trans (min_le_right _ _) using 1
    dsimp [deltaM1,c]
    ring
  refine ⟨?_,hZ'⟩
  have habs := ctxMt2_absorb (A := ctxAb1CA α*sourceY1Norm α δ f) hN0 hsmall
  have hpre : N ≤ ctxAb1CA α*sourceY1Norm α δ f+c*d*(1+N) := by
    have h1 : 0 ≤ 320*ctxAb1CA α*k^3*d := by positivity
    have hh := mul_le_mul_of_nonneg_left hKbound hA1.le
    have hmore := mul_le_mul_of_nonneg_left hCA h1
    dsimp [c]
    nlinarith [hdata,hh,hmore]
  simpa only [mul_assoc] using habs hpre

end CriticalCollapse.Ctx202
