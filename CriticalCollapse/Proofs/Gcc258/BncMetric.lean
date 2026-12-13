module

public import CriticalCollapse.Proofs.Gcc258.BncEstimates
public import CriticalCollapse.Proofs.Gcc258.BncCalculus

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 Loc4b GtCt14 SmallSet2.Unique Bnc238 Bnc255

/-- Graph node BNC09-01S(c), metric radial estimates: differentiating the actual wave equations bounds the pure radial
third lapse derivative and fourth radius derivative at the uniform radius.
The bound is independent of higher norms and includes the centre. -/
theorem bnc0901S_metricRadial {Λ M t₀ δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14' M) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hMF : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ M)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ) :
    ∀ p ∈ deltaJ t₀ δ,
      |partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.2.1)) p| +
      |partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ)
        (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.1))) p| ≤
        2*bnc0900DerivativeConstant M*fC3Norm t₀ δ F+4*M^2+2*M := by
  let D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hm : 0 ≤ M := by nlinarith [abs_nonneg Λ,sq_nonneg (fC2Norm t₀ δ F)]
  have hLM : 4*|Λ| ≤ M := by nlinarith [sq_nonneg (fC2Norm t₀ δ F)]
  have hd := (delta14'_spec hm hδ14).1
  obtain ⟨_,hdM,_,_,_,_,_,hB,_,_⟩ := bnc0900_subtriangle_setup
    hΛ hδ hd hF hMF hX (h := 0) hδ (Subset.refl _) (by simp)
  obtain ⟨cf,cw,cr,_,hmt⟩ := bnc0901S_timeJets hΛ hδ hδ14 hF hMF hX
  have cr2 : ContDiffOn ℝ 2 X.1 D := cr.of_le (by norm_num)
  have cw2 : ContDiffOn ℝ 2 X.2.1 D := cw.of_le (by norm_num)
  have cf2 : ContDiffOn ℝ 2 X.2.2 D := cf.of_le (by norm_num)
  have cHr : ContDiffOn ℝ 2 (radiusSource Λ X) D := (contDiffOn_const.mul cw2.exp).mul cr2
  have cHw : ContDiffOn ℝ 1 (lapseSource Λ t₀ δ X) D :=
    (((Calc.contDiffOn_partialV hu cf2).pow 2).sub
      ((Calc.contDiffOn_partialU hu cf2).pow 2)).add (contDiffOn_const.mul (cw2.of_le (by norm_num)).exp)
  have er : EqOn (partialU D (partialU D X.1))
      (fun p => partialV D (partialV D X.1) p+radiusSource Λ X p) D := by
    intro p hp
    have H := hX.2.2.2.2.2.1 p hp
    change partialU D (partialU D X.1) p-partialV D (partialV D X.1) p = radiusSource Λ X p at H
    linarith
  have ew : EqOn (partialU D (partialU D X.2.1))
      (fun p => partialV D (partialV D X.2.1) p+lapseSource Λ t₀ δ X p) D := by
    intro p hp
    have H := hX.2.2.2.2.2.2.1 p hp
    change partialU D (partialU D X.2.1) p-partialV D (partialV D X.2.1) p = lapseSource Λ t₀ δ X p at H
    linarith
  intro p hp
  have bHr := (ball_radiusSource_jets hδ hdM hMF hB hp).2 true true
  change |partialU D (partialU D (radiusSource Λ X)) p| ≤ 4*|Λ| at bHr
  have bHw : |partialU D (lapseSource Λ t₀ δ X) p| ≤ 4*M^2+M := by
    obtain ⟨bdf,bd2f⟩ := ball_scalar_jets_le_M hδ hdM (hF.of_le (by norm_num)) hMF hB hp
    obtain ⟨be,_,_,bdw,_⟩ := ball_radius_source_bounds hδ hdM hMF hB hp
    have b1 : |2*partialV D X.2.2 p*partialU D (partialV D X.2.2) p| ≤ 2*M^2 := by
      have H := mul_le_mul (bdf false) (bd2f true false) (abs_nonneg _) hm
      change |partialV D X.2.2 p| * |partialU D (partialV D X.2.2) p| ≤ M*M at H
      rw [abs_mul,abs_mul,abs_two]
      nlinarith
    have b2 : |2*partialU D X.2.2 p*partialU D (partialU D X.2.2) p| ≤ 2*M^2 := by
      have H := mul_le_mul (bdf true) (bd2f true true) (abs_nonneg _) hm
      change |partialU D X.2.2 p| * |partialU D (partialU D X.2.2) p| ≤ M*M at H
      rw [abs_mul,abs_mul,abs_two]
      nlinarith
    have b3 : |2*|Λ| * Real.exp (X.2.1 p)*partialU D X.2.1 p| ≤ M := by
      simp only [abs_mul,abs_two,abs_abs,abs_of_pos (Real.exp_pos _)]
      have H : 2*|Λ| * Real.exp (X.2.1 p)*|partialU D X.2.1 p| ≤
          2*|Λ| * (3/2)*(1/8) := by gcongr; exact bdw true
      nlinarith
    have e := pd_lapseSource (Λ := Λ) hδ cw2 cf2 true hp
    change partialU D (lapseSource Λ t₀ δ X) p = _ at e
    rw [e]
    have H := (abs_add_le
      (2*partialV D X.2.2 p*partialU D (partialV D X.2.2) p-
        2*partialU D X.2.2 p*partialU D (partialU D X.2.2) p)
      (2*|Λ| * Real.exp (X.2.1 p)*partialU D X.2.1 p)).trans
        (add_le_add (abs_sub _ _) le_rfl)
    exact H.trans (by linarith)
  have emr : partialU D (partialU D (partialU D (partialU D X.1))) p =
      partialU D (partialU D (partialV D (partialV D X.1))) p+
        partialU D (partialU D (radiusSource Λ X)) p := by
    rw [Calc.partialU_congr (fun q hq => Calc.partialU_congr er hq) hp]
    exact bnc0901S_pd2_add hu (Calc.contDiffOn_partialV hu (Calc.contDiffOn_partialV hu cr)) cHr true true hp
  have emw : partialU D (partialU D (partialU D X.2.1)) p =
      partialU D (partialV D (partialV D X.2.1)) p+partialU D (lapseSource Λ t₀ δ X) p := by
    rw [Calc.partialU_congr ew hp]
    exact Loc4b.partialU_add hu
      ((Calc.contDiffOn_partialV hu (Calc.contDiffOn_partialV hu cw)).differentiableOn one_ne_zero)
      (cHw.differentiableOn one_ne_zero) hp
  have btr : |partialU D (partialU D (partialV D (partialV D X.1))) p| ≤
      bnc0900DerivativeConstant M*fC3Norm t₀ δ F := by
    have H := hmt p hp true true false
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans H
  have btw : |partialU D (partialV D (partialV D X.2.1)) p| ≤
      bnc0900DerivativeConstant M*fC3Norm t₀ δ F := by
    have H := hmt p hp true false true
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans H
  rw [emw,emr]
  have H1 := (abs_add_le _ _).trans (add_le_add btw bHw)
  have H2 := (abs_add_le _ _).trans (add_le_add btr bHr)
  linarith

end CriticalCollapse.Gcc258
