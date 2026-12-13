module

public import CriticalCollapse.Proofs.Prio12.FirstStripTraceCompression
public import CriticalCollapse.Proofs.Prio12.FirstStripTraceExtension
public import CriticalCollapse.Proofs.Prio12.FirstStripTraceExtensionTwo

@[expose] public section

namespace CriticalCollapse.Prio12

open Set Filter
open scoped Topology

private theorem traceEstimate_rightInterval {a b M : ℝ} (hab : a < b) (hb : b < 0)
    {f W : ℝ → ℝ} (hf : ContinuousOn f (Ico a 0)) (hW : ContinuousOn W (Ico a 0))
    (hW0 : ∀ x ∈ Icc a b, 0 < W x) (hbound : ∀ x ∈ Icc a b, |f x| ≤ M * W x) :
    ∃ e ∈ Ioo b 0, ∀ x ∈ Icc a e, |f x| ≤ (M+1) * W x := by
  have hn : Ico a 0 ∈ 𝓝 b := mem_of_superset (Ioo_mem_nhds hab hb) Ioo_subset_Ico_self
  have hfb := (hf b ⟨hab.le, hb⟩).continuousAt hn
  have hwb := (hW b ⟨hab.le, hb⟩).continuousAt hn
  have hstrict : |f b| < (M+1) * W b := by
    linarith only [hbound b ⟨hab.le, le_rfl⟩, hW0 b ⟨hab.le, le_rfl⟩]
  have hevent : ∀ᶠ x in 𝓝 b, |f x| < (M+1)*W x :=
    hfb.abs.eventually_lt (hwb.const_mul _) hstrict
  have hevent' : {x : ℝ | |f x| < (M+1)*W x ∧ x < 0} ∈ 𝓝[≥] b :=
    nhdsWithin_le_nhds (inter_mem hevent (Iio_mem_nhds hb))
  obtain ⟨e, hbe, he⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hevent'
  refine ⟨e, ⟨hbe, (he ⟨hbe.le, le_rfl⟩).2⟩, ?_⟩
  intro x hx
  rcases le_total x b with hxb | hbx
  · exact (hbound x ⟨hx.1,hxb⟩).trans (by linarith only [hW0 x ⟨hx.1,hxb⟩])
  · exact (he ⟨hbx, hx.2⟩).1.le

/-- RR64B-CLOSE §3.1. A clipped outgoing trace extends with its
inverse half-power bound, with a fixed additive enlargement of the
coefficient. The amount of unused interval used in the extension may
depend on the actual trace. -/
theorem rr64b1_extendWeightedOutgoingTrace {a b M : ℝ} (hab : a < b) (hb : b < 0)
    (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hbound : ∀ x ∈ Icc a b, |f x| ≤ M*|x|^(-(1/2):ℝ)) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Ico a 0) ∧ EqOn g f (Icc a b) ∧
      ∀ x ∈ Ico a 0, |g x| ≤ (M+1)*|x|^(-(1/2):ℝ) := by
  obtain ⟨F,hF,hFeq⟩ := rr64A_extendTraceC1 hab hb hf
  let W := fun x : ℝ => |x|^(-(1/2):ℝ)
  have hW : ContinuousOn W (Ico a 0) :=
    continuousOn_id.abs.rpow_const (fun x hx => Or.inl (abs_ne_zero.mpr hx.2.ne))
  obtain ⟨e,he,hFbound⟩ := traceEstimate_rightInterval hab hb hF.continuousOn hW
    (fun x hx => Real.rpow_pos_of_pos (abs_pos.mpr (hx.2.trans_lt hb).ne) _)
    (fun x hx => by rw [hFeq hx]; exact hbound x hx)
  obtain ⟨s,hs,hseq,hsle,hsI,_⟩ := rr64b1_traceCompression he.1
  have hsIcc : MapsTo s (Ico a 0) (Icc a e) := by
    intro x hx
    rcases le_total x b with hxb | hbx
    · exact hseq hxb ▸ ⟨hx.1, hxb.trans he.1.le⟩
    · exact ⟨hab.le.trans (hsI x hbx).1, (hsI x hbx).2⟩
  have hsIco : MapsTo s (Ico a 0) (Ico a 0) :=
    fun x hx => ⟨(hsIcc hx).1,(hsIcc hx).2.trans_lt he.2⟩
  refine ⟨F ∘ s, hF.comp (hs.of_le (by norm_num)).contDiffOn hsIco, ?_, ?_⟩
  · intro x hx
    exact (congrArg F (hseq hx.2)).trans (hFeq hx)
  · intro x hx
    have hx0 := hx.2
    have hs0 := (hsle x).trans_lt hx0
    have hAbs : |x| ≤ |s x| := by rw [abs_of_neg hx0, abs_of_neg hs0]; linarith [hsle x]
    exact (hFbound (s x) (hsIcc hx)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hx0.ne) hAbs (by norm_num))
      (by linarith))

/-- RR64B-CLOSE §3.1. A clipped incoming trace extends with the
inverse-radius bound on its within derivative. The extension preserves
the C² regularity used by the approximate wave equation. -/
theorem rr64b1_extendWeightedIncomingTrace {a b M : ℝ} (hab : a < b) (hb : b < 0)
    (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc a b))
    (hbound : ∀ x ∈ Icc a b, |derivWithin f (Icc a b) x| ≤ M*|x|⁻¹) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 2 g (Ico a 0) ∧ EqOn g f (Icc a b) ∧
      ∀ x ∈ Ico a 0, |derivWithin g (Ico a 0) x| ≤ (M+1)*|x|⁻¹ := by
  obtain ⟨F,hF,hFeq⟩ := rr64A_extendTraceC2 hab hb hf
  let W := fun x : ℝ => |x|⁻¹
  have hW : ContinuousOn W (Ico a 0) :=
    continuousOn_id.abs.inv₀ (fun x hx => abs_ne_zero.mpr hx.2.ne)
  have hSub : Icc a b ⊆ Ico a 0 := fun x hx => ⟨hx.1, hx.2.trans_lt hb⟩
  let DF := derivWithin F (Ico a 0)
  have hUd := uniqueDiffOn_Ico a (0 : ℝ)
  have hDF : ContinuousOn DF (Ico a 0) :=
    (hF.continuousOn_fderivWithin hUd (by norm_num)).clm_apply continuousOn_const
  have hDFbound (x : ℝ) (hx : x ∈ Icc a b) : |DF x| ≤ M * W x := by
    have hd := ((hF.differentiableOn (by norm_num)) x (hSub hx)).hasDerivWithinAt
    have heq := ((hd.mono hSub).congr hFeq.symm (hFeq hx).symm).derivWithin
      (uniqueDiffOn_Icc hab x hx)
    change |derivWithin F (Ico a 0) x| ≤ M * W x
    rw [← heq]
    exact hbound x hx
  obtain ⟨e,he,hFbound⟩ := traceEstimate_rightInterval hab hb hDF hW
    (fun x hx => inv_pos.mpr (abs_pos.mpr (hx.2.trans_lt hb).ne)) hDFbound
  obtain ⟨s,hs,hseq,hsle,hsI,hsDer⟩ := rr64b1_traceCompression he.1
  have hsIcc : MapsTo s (Ico a 0) (Icc a e) := by
    intro x hx
    rcases le_total x b with hxb | hbx
    · exact hseq hxb ▸ ⟨hx.1, hxb.trans he.1.le⟩
    · exact ⟨hab.le.trans (hsI x hbx).1, (hsI x hbx).2⟩
  have hsIco : MapsTo s (Ico a 0) (Ico a 0) :=
    fun x hx => ⟨(hsIcc hx).1,(hsIcc hx).2.trans_lt he.2⟩
  refine ⟨F ∘ s, hF.comp hs.contDiffOn hsIco, ?_, ?_⟩
  · intro x hx
    exact (congrArg F (hseq hx.2)).trans (hFeq hx)
  · intro x hx
    have hx0 := hx.2
    have hs0 := (hsle x).trans_lt hx0
    have hAbs : |x| ≤ |s x| := by rw [abs_of_neg hx0, abs_of_neg hs0]; linarith [hsle x]
    have hds := ((hs.differentiable (by norm_num)) x).hasDerivAt.hasDerivWithinAt
      (s := Ico a 0)
    have hdF := ((hF.differentiableOn (by norm_num)) (s x) (hsIco hx)).hasDerivWithinAt
    rw [(hdF.comp x hds hsIco).derivWithin (hUd x hx), abs_mul,
      abs_of_nonneg (hsDer x).1]
    exact ((mul_le_of_le_one_right (abs_nonneg _) (hsDer x).2).trans
      (hFbound (s x) (hsIcc hx))).trans (mul_le_mul_of_nonneg_left
        (inv_anti₀ (abs_pos.mpr hx0.ne) hAbs) (by linarith))

end CriticalCollapse.Prio12
