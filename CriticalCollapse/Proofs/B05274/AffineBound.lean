module

public import CriticalCollapse.Proofs.B05274.ForcingBounds

@[expose] public section
namespace CriticalCollapse.B05274
open Set Bnc04b Bnc04c Bnc04d Bnc04e

/-- Graph node BNC09-05, forcing estimate:
the four forcing rows depend only on the edge bound and the lower sources. -/
theorem bnc0905_forcing_bound {c η m M E L : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry c η r m M)
    (e : (QuadrantBorel c η × QuadrantBorel c η) ×
      (QuadrantBorel c η × QuadrantBorel c η))
    (L02 L11 L20 : QuadrantBorel c η)
    (he : ‖e‖ ≤ E) (h02 : ‖L02‖ ≤ L) (h11 : ‖L11‖ ≤ L) (h20 : ‖L20‖ ≤ L) :
    ‖borelCornerForcing hη g e L02 L11 L20‖ ≤ E+(M/m)*(1/m)*L := by
  have hρ := bnc0904_slope_ratio_nonneg hη g
  have hm : 0 ≤ 1/m := one_div_nonneg.mpr g.lower_pos.le
  have he2 : ‖e.1.1‖ ≤ E := (norm_fst_le _).trans ((norm_fst_le e).trans he)
  have he3 : ‖e.1.2‖ ≤ E := (norm_snd_le _).trans ((norm_fst_le e).trans he)
  have he1 : ‖e.2.1‖ ≤ E := (norm_fst_le _).trans ((norm_snd_le e).trans he)
  have he0 : ‖e.2.2‖ ≤ E := (norm_snd_le _).trans ((norm_snd_le e).trans he)
  have row (v : Bool) (q : ℝ) (hq : 0 < q) (hq1 : 1 ≤ q)
      (a f : QuadrantBorel c η) (ha : ‖a‖ ≤ E) (hf : ‖f‖ ≤ L) :
      ‖borelEdgeRow hη g v hq a‖+‖borelSourceRow hη g v hq f‖ ≤ E+(M/m)*(1/m)*L := by
    have hed := (borelEdgeRow hη g v hq).le_opNorm a
    have hsr := (borelSourceRow hη g v hq).le_opNorm f
    have hed' : ‖borelEdgeRow hη g v hq a‖ ≤ E := by
      calc
        _ ≤ ‖borelEdgeRow hη g v hq‖*‖a‖ := hed
        _ ≤ 1*‖a‖ := mul_le_mul_of_nonneg_right (bnc0905_edgeRow_norm hη g v hq) (norm_nonneg a)
        _ ≤ E := by simpa using ha
    have hsr' : ‖borelSourceRow hη g v hq f‖ ≤ (M/m)*(1/m)*L := by
      calc
        _ ≤ ‖borelSourceRow hη g v hq‖*‖f‖ := hsr
        _ ≤ ((M/m)/q)*(1/m)*‖f‖ := mul_le_mul_of_nonneg_right
          (bnc0905_sourceRow_norm hη g v hq) (norm_nonneg f)
        _ ≤ (M/m)*(1/m)*‖f‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_self hρ hq1) hm) (norm_nonneg f)
        _ ≤ (M/m)*(1/m)*L := mul_le_mul_of_nonneg_left hf (mul_nonneg hρ hm)
    exact add_le_add hed' hsr'
  have h2 := (norm_add_le _ _).trans (row true 5 (by norm_num) (by norm_num) _ _ he2 h02)
  have h3 := (norm_sub_le _ _).trans (row false 1 (by norm_num) (by norm_num) _ _ he3 h02)
  have h1 := (norm_add_le _ _).trans (row true 3 (by norm_num) (by norm_num) _ _ he1 h11)
  have h0 := (norm_add_le _ _).trans (row true 1 (by norm_num) (by norm_num) _ _ he0 h20)
  exact norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨h2,h3⟩,norm_prod_le_iff.mpr ⟨h1,h0⟩⟩

/-- Graph node BNC09-05, resolvent step: the actual
third jet has the source resolvent estimate without a quantitative third-jet
premise. Closed-domain C³ supplies only its qualitative carrier membership. -/
theorem bnc0905_actual_jet_resolvent_bound {c η θ θ0 : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ}
    (g : CornerGeometry c η r ((1-θ)/2) ((1+θ)/2))
    (hφ : ContDiffOn ℝ 3 φ (bncQuadrant c η))
    (hWave : ∀ p ∈ bncPuncturedQuadrant c η,
      2*r p*partialU (bncQuadrant c η) (partialV (bncQuadrant c η) φ) p +
      partialU (bncQuadrant c η) r p*partialV (bncQuadrant c η) φ p +
      partialV (bncQuadrant c η) r p*partialU (bncQuadrant c η) φ p = 0)
    (h0 : 0 ≤ θ) (hθ : θ ≤ θ0) (hθ0 : θ0 < 1/2)
    (hsmall : (0.40:ℝ)*((1+θ0)/(1-θ0))^4 ≤ 1/2) :
    ‖actualBorelJet hη hφ‖ ≤
      (4+17*cornerScale θ+20*(cornerScale θ)^2+50*(cornerScale θ)^3)*
        ‖actualBorelCornerForcing hη g hφ‖ := by
  have hfix := bnc0904_actual_borel_fixedPoint hη g hφ hWave
  obtain ⟨Z,hZ,_⟩ := bnc0904_borel_affine_solution hη g h0 hθ hθ0 hsmall
    (actualBorelCornerForcing hη g hφ)
  have he := bnc0904_affine_unique _ (bnc0904_borel_resolvent hη g h0 hθ hθ0 hsmall).1
    _ Z (actualBorelJet hη hφ) hZ.1 hfix
  rw [he]
  exact hZ.2.2

end CriticalCollapse.B05274
