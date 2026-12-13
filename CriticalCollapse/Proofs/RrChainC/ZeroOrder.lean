module

public import CriticalCollapse.Proofs.RrChainB.Chart
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set GammaCe

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE §2.3(i)): a bootstrap logarithmic
error at most one half gives the explicit comparison constants one half and two. -/
theorem strip2Z0_logComparison {x xa : ℝ} (hx : 0 < x) (hxa : 0 < xa)
    (hlog : |Real.log (x/xa)| ≤ 1/2) : xa/2 ≤ x ∧ x ≤ 2*xa := by
  have hhalf : (1/2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this
    exact this
  have hb := RrChainB.rrF1ChDef_jacobianBounds (hlog.trans hhalf)
  rw [Real.exp_log (div_pos hx hxa)] at hb
  constructor
  · have := (le_div_iff₀ hxa).mp hb.1
    linarith
  · exact (div_le_iff₀ hxa).mp hb.2

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE §2.3(i)): the two bootstrap
logarithmic comparisons multiply to the squared-lapse comparison with
constants independent of the bootstrap coefficients. -/
theorem strip2Z0_lapseComparison {gamma gammaA rV rVA : ℝ}
    (hg : 0 < gamma) (hga : 0 < gammaA) (hr : 0 < rV) (hra : 0 < rVA)
    (hglog : |Real.log (gamma/gammaA)| ≤ 1/2)
    (hrlog : |Real.log (rV/rVA)| ≤ 1/2) :
    gammaA/2 ≤ gamma ∧ gamma ≤ 2*gammaA ∧
    rVA/2 ≤ rV ∧ rV ≤ 2*rVA ∧
    gammaA*rVA/4 ≤ gamma*rV ∧ gamma*rV ≤ 4*gammaA*rVA := by
  obtain ⟨hglo,hghi⟩ := strip2Z0_logComparison hg hga hglog
  obtain ⟨hrlo,hrhi⟩ := strip2Z0_logComparison hr hra hrlog
  refine ⟨hglo,hghi,hrlo,hrhi,?_,?_⟩
  · have h := mul_le_mul hglo hrlo (by positivity) hg.le
    nlinarith only [h]
  · have h := mul_le_mul hghi hrhi hr.le (by positivity)
    nlinarith only [h]

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE §2.3(ii),(iii)): outgoing
transport carries a boundary error into the strip with the exact interval
length. All derivatives are computed in the actual two-dimensional domain. -/
theorem strip2Z0_transport {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {u VEnd V target B C : ℝ} (hV : V ∈ Icc VEnd 0)
    (hcone : ∀ x ∈ Icc VEnd 0, (u,x) ∈ D)
    (hf : DifferentiableOn ℝ f D)
    (hbound : ∀ x ∈ Icc VEnd 0, |partialV D f (u,x)| ≤ B)
    (hdatum : |f (u,VEnd)-target| ≤ C) :
    |f (u,V)-target| ≤ C+B*(V-VEnd) := by
  have hdiff : ∀ x ∈ Icc VEnd 0,
      HasDerivWithinAt (fun x => f (u,x)) (partialV D f (u,x)) (Icc VEnd 0) x :=
    fun x hx => trace_hasDerivWithinAt hcone (hf _ (hcone x hx))
  have h := (convex_Icc VEnd (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff (fun x hx => by simpa only [Real.norm_eq_abs] using hbound x hx)
    ⟨le_rfl,hV.1.trans hV.2⟩ hV
  simp only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hV.1)] at h
  have heq : f (u,V)-target = (f (u,V)-f (u,VEnd))+(f (u,VEnd)-target) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith)

end CriticalCollapse.RrChainC
