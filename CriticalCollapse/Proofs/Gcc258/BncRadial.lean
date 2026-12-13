module

public import CriticalCollapse.Proofs.Gcc258.BncEstimates
public import CriticalCollapse.Proofs.Gcc258.BncCalculus

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Abel Loc4 Loc4b GtCt14 SmallSet2.Unique Bnc238 Bnc255

/-- Graph node BNC09-01S(c), scalar radial estimate: the regular radial recovery formula bounds the pure third radial
derivative at the uniform source radius. It includes rho=0 and the closed
edges. No derivative bound for the solution is an input. -/
theorem bnc0901S_scalarRadial {Λ M t₀ δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14' M) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hMF : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ M)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ) :
    ∀ p ∈ deltaJ t₀ δ,
      |partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.2.2)) p| ≤
        2*((bnc0900DerivativeConstant M+2)*fC3Norm t₀ δ F+16*M^3) := by
  let D := deltaJ t₀ δ
  let N := scalarSource t₀ δ X
  let ψ := sideS N
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hm : 0 ≤ M := by nlinarith [abs_nonneg Λ,sq_nonneg (fC2Norm t₀ δ F)]
  have hd := (delta14'_spec hm hδ14).1
  obtain ⟨_,hdM,_,_,_,_,_,hB,_,hfix⟩ := bnc0900_subtriangle_setup
    hΛ hδ hd hF hMF hX (h := 0) hδ (Subset.refl _) (by simp)
  obtain ⟨cf,cw,cr,hft,_⟩ := bnc0901S_timeJets hΛ hδ hδ14 hF hMF hX
  have cR : ContDiffOn ℝ 3 (loc4R t₀ δ X.1) D := (loc4Prod_R t₀ hδ 3 cr).1
  have cN : ContDiffOn ℝ 2 N D :=
    ((cR.of_le (by norm_num)).inv (fun p hp =>
      ((ctxRepr_radiusFactor hδ hX).2.2 p hp).ne')).mul
      ((((Calc.contDiffOn_partialU hu cR).neg).mul (Calc.contDiffOn_partialU hu cf)).add
        ((Calc.contDiffOn_partialV hu cR).mul (Calc.contDiffOn_partialV hu cf)))
  have cψ : ContDiffOn ℝ 3 ψ D := SmallSet2.loc4S_regularity hδ (by norm_num : 2 ≤ 3) cN
  have cA : ContDiffOn ℝ 3 (centreA F) D := Flat.flACm3_contDiffOn hδ hF
  have eψ : EqOn ψ (fun p => X.2.2 p-centreA F p) D := by
    intro p hp
    have H := hfix.2.2 hp
    change X.2.2 p = centreA F p+ψ p at H
    linarith
  have e3 (a b c : Bool) (p : ℝ × ℝ) (hp : p ∈ D) :
      pd D a (pd D b (pd D c ψ)) p =
        pd D a (pd D b (pd D c X.2.2)) p-pd D a (pd D b (pd D c (centreA F))) p :=
    (pd3_congr a b c eψ hp).trans (bnc0901S_pd3_sub hu cf cA a b c hp)
  let H := fun p => N p+partialV D (partialV D ψ) p
  let T := 16*M^3+(bnc0900DerivativeConstant M+1)*fC3Norm t₀ δ F
  have hH : ∀ p ∈ D, |partialU D H p| ≤ T := by
    intro p hp
    have en := Loc4b.partialU_add hu ((cN.of_le (by norm_num)).differentiableOn one_ne_zero)
      ((Calc.contDiffOn_partialV hu (Calc.contDiffOn_partialV hu cψ)).differentiableOn one_ne_zero) hp
    have hn := ball_scalarSource_pd hδ hdM (hF.of_le (by norm_num)) hMF hB true hp
    change |partialU D N p| ≤ 16*M^3 at hn
    have ht := hft p hp true false
    have ha := bnc0901S_centreA_pd3 hδ hF hp true false false
    have ep := e3 true false false p hp
    have hψb : |partialU D (partialV D (partialV D ψ)) p| ≤
        bnc0900DerivativeConstant M*fC3Norm t₀ δ F+fC3Norm t₀ δ F := by
      change |pd D true (pd D false (pd D false ψ)) p| ≤ _
      rw [ep]
      exact (abs_sub _ _).trans (add_le_add ht ha)
    change |partialU D (fun p => N p+partialV D (partialV D ψ) p) p| ≤ T
    rw [en]
    exact (abs_add_le _ _).trans (by dsimp only [T]; linarith)
  have rr : EqOn (partialU D (partialU D (partialU D ψ)))
      (fun p => partialU D H p-avgI 2 (partialU D H) p) D := by
    simpa only [D,ψ,H,deltaJ,Abel.sideTriangle,Nat.reduceAdd,Function.iterate_succ_apply,Function.iterate_zero_apply]
      using SmallSet2.loc4S_RR hδ (by norm_num : 2 ≤ 3) cN 1 0 (by norm_num)
  intro p hp
  have hψ3 : |partialU D (partialU D (partialU D ψ)) p| ≤ 2*T := by
    rw [rr hp]
    exact (abs_sub _ _).trans (by
      have ha := abs_avgI_le (rhoStar_deltaJ t₀ δ) 2 hH hp
      linarith [hH p hp])
  have ha := bnc0901S_centreA_pd3 hδ hF hp true true true
  change |partialU D (partialU D (partialU D (centreA F))) p| ≤ fC3Norm t₀ δ F at ha
  have ep := e3 true true true p hp
  have ef : partialU D (partialU D (partialU D X.2.2)) p =
      partialU D (partialU D (partialU D ψ)) p+
        partialU D (partialU D (partialU D (centreA F))) p := by
    change pd D true (pd D true (pd D true X.2.2)) p =
      pd D true (pd D true (pd D true ψ)) p+pd D true (pd D true (pd D true (centreA F))) p
    linarith
  rw [ef]
  have hh := (abs_add_le _ _).trans (add_le_add hψ3 ha)
  dsimp only [T] at hh
  nlinarith [show 0 ≤ fC3Norm t₀ δ F from ENNReal.toReal_nonneg]

end CriticalCollapse.Gcc258
