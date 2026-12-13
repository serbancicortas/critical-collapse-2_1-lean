module

public import CriticalCollapse.Proofs.B0ChainA.TraceLimits
public import CriticalCollapse.Section4.DvRA
public import CriticalCollapse.Section4.KappaLN

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 Elem

/-- Graph node B0-HYP51 (arXiv v1 L.1464-1471):
the source radius ansatz has exactly the kappa/2 coefficient after the V-chart
change. The cancellation uses 2n-1-2nc^2=0. -/
theorem hyp51_radius_model {n : ℕ} (hn : 4 ≤ n) (Λ u V : ℝ) (hV : V ≠ 0) :
    (2 * (n : ℝ) * |V| ^ (2*(n : ℝ)-1)) *
      dvRA (b0c n) Λ (u,-|V| ^ (2*n)) =
    (n : ℝ) * |V| ^ (2*(n : ℝ)-1) +
      kappaLN n (b0c n) Λ / 2 * |u| ^ (b0c n ^ 2+2) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hc : 2*(n : ℝ)*(b0c n)^2 = 2*(n : ℝ)-1 := by
    rw [b0c_sq_eq n hn]
    field_simp
  have hv := abs_pos.mpr hV
  have hp : |- |V| ^ (2*n)| ^ (-(b0c n)^2) =
      |V| ^ (-(2*(n : ℝ)-1)) := by
    rw [abs_neg,abs_of_pos (pow_pos hv _),← Real.rpow_natCast_mul hv.le]
    congr 1
    push_cast
    linarith only [hc]
  have hcancel : |V| ^ (2*(n : ℝ)-1) * |V| ^ (-(2*(n : ℝ)-1)) = 1 := by
    rw [← Real.rpow_add hv,add_neg_cancel,Real.rpow_zero]
  have hfour : (4 : ℝ) ^ (-2 * (b0c n)^2-1/2) = (4 : ℝ)^(-2*(b0c n)^2)/2 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 4),← Real.sqrt_eq_rpow]
    norm_num
  simp only [dvRA,hp,hfour,kappaLN]
  calc
    _ = (n : ℝ) * |V| ^ (2*(n : ℝ)-1) +
      ((n : ℝ) * (4 : ℝ)^(-2*(b0c n)^2) * |Λ| * ((b0c n)^2+2)⁻¹/2 *
        |u|^((b0c n)^2+2)) *
          (|V|^(2*(n : ℝ)-1) * |V|^(-(2*(n : ℝ)-1))) := by ring
    _ = _ := by rw [hcancel]; ring

/-- Graph node B0-HYP51: the improved A4
multiplicative radius estimate passes through the singular coordinate change
and to V=0 with the SAME coefficient C. The input gPaper is the source paper
partial derivative and g its continuous V-chart extension. -/
theorem hyp51_radius_asymptotic {n : ℕ} (hn : 4 ≤ n) {Λ uIn u C : ℝ}
    (hΛ : Λ < 0) (hu : u ∈ Ico uIn 0)
    {g : ℝ × ℝ → ℝ} {gPaper : ℝ → ℝ}
    (hg : ContinuousOn g (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))
    (hchart : ∀ V ∈ Ioo (b0VC n Λ u) 0,
      g (u,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1)) * gPaper V)
    (hA4 : ∀ V ∈ Ioo (b0VC n Λ u) 0,
      |gPaper V - dvRA (b0c n) Λ (u,-|V|^(2*n))| ≤
        C * (|dvRA (b0c n) Λ (u,-|V|^(2*n))| * |u|^(2-b0alpha n))) :
    |g (u,0) - kappaLN n (b0c n) Λ/2 * |u|^(b0c n^2+2)| ≤
      C * (|kappaLN n (b0c n) Λ/2 * |u|^(b0c n^2+2)| * |u|^(2-b0alpha n)) := by
  let M := kappaLN n (b0c n) Λ/2 * |u|^(b0c n^2+2)
  have hVC : b0VC n Λ u < 0 := b0Vchart_neg (b0vC_neg n hΛ hu.2)
  have hmap : MapsTo (fun V => (u,V)) (Icc (b0VC n Λ u) 0)
      (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) := by
    intro V hV
    rcases lt_or_eq_of_le hV.2 with hV0 | rfl
    · exact Or.inl ((reg41_region_iff (by omega) hΛ).2 ⟨hu.1,hu.2,hV.1,hV0⟩)
    · exact Or.inr ⟨hu.1,hu.2,rfl⟩
  have hnh : Icc (b0VC n Λ u) 0 ∈ 𝓝[<] (0 : ℝ) := by
    filter_upwards [(eventually_gt_nhds hVC).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with V hV hV0
    exact ⟨hV.le,hV0.le⟩
  have ht : Tendsto (fun V => g (u,V)) (𝓝[<] 0) (𝓝 (g (u,0))) :=
    ((hg.comp (continuousOn_const.prodMk continuousOn_id) hmap) 0
      ⟨hVC.le,le_rfl⟩).mono_of_mem_nhdsWithin hnh
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have habs : Tendsto (fun V : ℝ => |V|) (𝓝[<] 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hpow := habs.rpow_const_nhds_zero (show 0 < 2*(n : ℝ)-1 by linarith)
  have hm : Tendsto (fun V : ℝ => (n : ℝ)*|V|^(2*(n : ℝ)-1)+M) (𝓝[<] 0) (𝓝 M) := by
    simpa using (hpow.const_mul (n : ℝ)).add_const M
  have hleft := (ht.sub hm).abs
  have hright := (hm.abs.mul_const (|u|^(2-b0alpha n))).const_mul C
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [(eventually_gt_nhds hVC).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with V hV hV0
  have hI : V ∈ Ioo (b0VC n Λ u) 0 := ⟨hV,hV0⟩
  have hJ : 0 ≤ 2*(n : ℝ)*|V|^(2*(n : ℝ)-1) := by positivity
  have he := mul_le_mul_of_nonneg_left (hA4 V hI) hJ
  rw [hchart V hI,← hyp51_radius_model hn Λ u V (ne_of_lt hV0)]
  calc
    _ = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1)) *
      |gPaper V-dvRA (b0c n) Λ (u,-|V|^(2*n))| := by
        rw [← mul_sub,abs_mul,abs_of_nonneg hJ]
    _ ≤ _ := he
    _ = _ := by rw [abs_mul,abs_of_nonneg hJ]; ring

end CriticalCollapse.B0ChainA
