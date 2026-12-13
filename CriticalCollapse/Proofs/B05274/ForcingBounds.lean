module

public import CriticalCollapse.Proofs.Bnc04e.Main
public import CriticalCollapse.Proofs.B03265.CornerJetProfile

@[expose] public section
namespace CriticalCollapse.B05274
open Set Bnc04b Bnc04c Bnc04d Bnc04e GGGou2

/-- Graph node BNC09-05, source norm: pointwise
bounds control the exact Borel supremum norm. -/
theorem bnc0905_borel_norm {α : Type*} [MeasurableSpace α]
    (f : BorelFields α) {K : ℝ} (hK : 0 ≤ K) (hf : ∀ p, |f p| ≤ K) : ‖f‖ ≤ K :=
  lp.norm_le_of_forall_le hK hf

/-- Graph node BNC09-05, forcing estimate:
dividing a source by a positive slope costs only 1/m in supremum norm. -/
theorem bnc0905_divideSlope_norm {c η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry c η r m M) (v : Bool) :
    ‖borelDivideSlope hη g v‖ ≤ 1/m := by
  unfold borelDivideSlope borelMultiplier
  exact LinearMap.mkContinuous_norm_le _ (one_div_nonneg.mpr g.lower_pos.le) _

/-- Graph node BNC09-05, forcing estimate:
the ordinary source row has norm at most (M/m)/q/m. -/
theorem bnc0905_sourceRow_norm {c η m M q : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry c η r m M) (v : Bool) (hq : 0 < q) :
    ‖borelSourceRow hη g v hq‖ ≤ ((M/m)/q)*(1/m) := by
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  exact mul_le_mul (by simpa using bnc0904_borelRow_norm hη g v hq (show (0:ℝ)≤1 by norm_num))
    (bnc0905_divideSlope_norm hη g v) (norm_nonneg _) (by
      exact div_nonneg (bnc0904_slope_ratio_nonneg hη g) hq.le)

/-- Graph node BNC09-05, edge estimate:
the weighted edge row has norm at most one. -/
theorem bnc0905_edgeRow_norm {c η m M q : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry c η r m M) (v : Bool) (hq : 0 < q) :
    ‖borelEdgeRow hη g v hq‖ ≤ 1 := by
  unfold borelEdgeRow borelMultiplier
  exact LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- Graph node BNC09-05, source estimate:
the three sources depend only on radius order three and scalar order two. -/
theorem bnc0905_sources_bound {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ w : List Bool, w.length ≤ 3 → |wordPartial D w r p| ≤ B)
    (hf : ∀ w : List Bool, w.length ≤ 2 → |wordPartial D w φ p| ≤ B) :
    |thirdSource02 D r φ p| ≤ 8*B^2 ∧
    |thirdSource11 D r φ p| ≤ 8*B^2 ∧
    |thirdSource20 D r φ p| ≤ 8*B^2 := by
  have hb (a b : ℝ) (ha : |a| ≤ B) (hb : |b| ≤ B) : |a*b| ≤ B^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul ha hb (abs_nonneg _) hB
  refine ⟨?_,?_,?_⟩
  · unfold thirdSource02
    have h0 := hb _ _ (hr [true,false] (by decide)) (hf [false,false] (by decide))
    have h1 := hb _ _ (hr [false,false] (by decide)) (hf [true,false] (by decide))
    have h2 := hb _ _ (hr [true,false,false] (by decide)) (hf [false] (by decide))
    have h3 := hb _ _ (hr [false,false,false] (by decide)) (hf [true] (by decide))
    simp only [wordPartial,abs_mul] at h0 h1 h2 h3
    have a1 := abs_sub (-2*(partialU D (partialV D (r)) p)*(partialV D (partialV D (φ)) p)) (4*(partialV D (partialV D (r)) p)*(partialU D (partialV D (φ)) p))
    have a2 := abs_sub (-2*(partialU D (partialV D (r)) p)*(partialV D (partialV D (φ)) p)-4*(partialV D (partialV D (r)) p)*(partialU D (partialV D (φ)) p)) (1*(partialU D (partialV D (partialV D (r))) p)*(partialV D (φ) p))
    have a3 := abs_sub (-2*(partialU D (partialV D (r)) p)*(partialV D (partialV D (φ)) p)-4*(partialV D (partialV D (r)) p)*(partialU D (partialV D (φ)) p)-1*(partialU D (partialV D (partialV D (r))) p)*(partialV D (φ) p)) (1*(partialV D (partialV D (partialV D (r))) p)*(partialU D (φ) p))
    norm_num only [abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),one_mul] at a1 a2 a3
    nlinarith only [h0, h1, h2, h3, a1, a2, a3]
  · unfold thirdSource11
    have h0 := hb _ _ (hr [true,false] (by decide)) (hf [true,false] (by decide))
    have h1 := hb _ _ (hr [true,true] (by decide)) (hf [false,false] (by decide))
    have h2 := hb _ _ (hr [false,false] (by decide)) (hf [true,true] (by decide))
    have h3 := hb _ _ (hr [true,true,false] (by decide)) (hf [false] (by decide))
    have h4 := hb _ _ (hr [true,false,false] (by decide)) (hf [true] (by decide))
    simp only [wordPartial,abs_mul] at h0 h1 h2 h3 h4
    have a1 := abs_sub (-4*(partialU D (partialV D (r)) p)*(partialU D (partialV D (φ)) p)) (1*(partialU D (partialU D (r)) p)*(partialV D (partialV D (φ)) p))
    have a2 := abs_sub (-4*(partialU D (partialV D (r)) p)*(partialU D (partialV D (φ)) p)-1*(partialU D (partialU D (r)) p)*(partialV D (partialV D (φ)) p)) (1*(partialV D (partialV D (r)) p)*(partialU D (partialU D (φ)) p))
    have a3 := abs_sub (-4*(partialU D (partialV D (r)) p)*(partialU D (partialV D (φ)) p)-1*(partialU D (partialU D (r)) p)*(partialV D (partialV D (φ)) p)-1*(partialV D (partialV D (r)) p)*(partialU D (partialU D (φ)) p)) (1*(partialU D (partialU D (partialV D (r))) p)*(partialV D (φ) p))
    have a4 := abs_sub (-4*(partialU D (partialV D (r)) p)*(partialU D (partialV D (φ)) p)-1*(partialU D (partialU D (r)) p)*(partialV D (partialV D (φ)) p)-1*(partialV D (partialV D (r)) p)*(partialU D (partialU D (φ)) p)-1*(partialU D (partialU D (partialV D (r))) p)*(partialV D (φ) p)) (1*(partialU D (partialV D (partialV D (r))) p)*(partialU D (φ) p))
    norm_num only [abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),one_mul] at a1 a2 a3 a4
    nlinarith only [h0, h1, h2, h3, h4, a1, a2, a3, a4]
  · unfold thirdSource20
    have h0 := hb _ _ (hr [true,true] (by decide)) (hf [true,false] (by decide))
    have h1 := hb _ _ (hr [true,false] (by decide)) (hf [true,true] (by decide))
    have h2 := hb _ _ (hr [true,true,true] (by decide)) (hf [false] (by decide))
    have h3 := hb _ _ (hr [true,true,false] (by decide)) (hf [true] (by decide))
    simp only [wordPartial,abs_mul] at h0 h1 h2 h3
    have a1 := abs_sub (-4*(partialU D (partialU D (r)) p)*(partialU D (partialV D (φ)) p)) (2*(partialU D (partialV D (r)) p)*(partialU D (partialU D (φ)) p))
    have a2 := abs_sub (-4*(partialU D (partialU D (r)) p)*(partialU D (partialV D (φ)) p)-2*(partialU D (partialV D (r)) p)*(partialU D (partialU D (φ)) p)) (1*(partialU D (partialU D (partialU D (r))) p)*(partialV D (φ) p))
    have a3 := abs_sub (-4*(partialU D (partialU D (r)) p)*(partialU D (partialV D (φ)) p)-2*(partialU D (partialV D (r)) p)*(partialU D (partialU D (φ)) p)-1*(partialU D (partialU D (partialU D (r))) p)*(partialV D (φ) p)) (1*(partialU D (partialU D (partialV D (r))) p)*(partialU D (φ) p))
    norm_num only [abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),one_mul] at a1 a2 a3
    nlinarith only [h0, h1, h2, h3, a1, a2, a3]

end CriticalCollapse.B05274
