module

public import CriticalCollapse.Proofs.MiscBGB.CommonBackgroundChart
public import CriticalCollapse.Proofs.MiscBGB.ActualRegionI

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem Ri211

/-- IIF-BG domain support (RR-63A-CLOSE section 7): the enlarged
Region I is contained in the actual negative glued source domain. -/
theorem bgSource_regionI_subset {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    (uIn : ℝ) :
    regionK (b0c n^2) ((4:ℝ)^(zC (b0c n)-1)*|Λ|^(1/b0c n^2)) uIn ⊆
      B0.b0D uIn := by
  have hK : 0 < (4:ℝ)^(zC (b0c n)-1)*|Λ|^(1/b0c n^2) := by
    have := abs_pos.mpr hΛ.ne
    positivity
  intro z hz
  refine ⟨hz.1,hz.2.2.1,?_⟩
  exact hz.2.2.2.trans_lt
    (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hz.2.1.ne) _)))

/-- IIF-BG actual Region I derivative transfer (II-F-CLOSE section
2.1): within-domain raw partials equal the common-chart pullback partials
with their exact outgoing Jacobian. The selected U9 source supplies
unique differentiation on the smaller region, including its boundaries. -/
theorem bgCommon_regionI_pullback_partials {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) (uIn : ℝ)
    (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0)
    (hcut : |uIn| ≤ u9SourceCutoff hn hΛ)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (B0.b0D uIn))
    (p : ℝ × ℝ)
    (hp : p ∈ regionK (b0c n^2) ((4:ℝ)^(zC (b0c n)-1)*|Λ|^(1/b0c n^2)) uIn) :
    let R := regionK (b0c n^2) ((4:ℝ)^(zC (b0c n)-1)*|Λ|^(1/b0c n^2)) uIn
    let D := B0.toUV n '' B0.b0D uIn
    let F : ℝ × ℝ → ℝ := fun z => f (z.1,B0.b0vOfV n z.2)
    partialU D F (B0.toUV n p) = partialU R f p ∧
      partialV D F (B0.toUV n p) =
        (2*(n:ℝ)*|B0.b0Vchart n p.2|^(2*(n:ℝ)-1))*partialV R f p := by
  intro R D F
  have hsub := bgSource_regionI_subset hn hΛ uIn
  have hpD := hsub hp
  have hparam := u9Source_parameter (Lambda := Λ) hn (b0Par_c_sq n hn)
  have hselected := u9Source_spec hn hΛ hparam hu.2 hcut
  have hUR : UniqueDiffOn ℝ R := (hselected.1 2 le_rfl).2.1
  have hfu := Model2.partialU_subset hsub hUR hp
    (hf.differentiableOn (by norm_num) p hpD)
  have hfv := Model2.partialV_subset hsub hUR hp
    (hf.differentiableOn (by norm_num) p hpD)
  have hc := bgCommon_pullback_partials hn hΛ uIn hu hf p hpD
  exact ⟨hc.1.trans hfu.symm,by simpa only [← hfv,B0.toUV] using hc.2⟩

end CriticalCollapse.MiscBGB
