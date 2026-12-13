module

public import CriticalCollapse.Proofs.RrChainD.IntegralJets

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 MeasureTheory Filter
open scoped Topology

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): absorption of a
finite weighted maximum on a compact set. Finiteness is proved from
continuity and a strictly positive weight, and is never assumed as a
uniform scalar estimate. -/
theorem strip2G_compactWeightedAbsorption {E : Type*} [TopologicalSpace E]
    {S : Set E} {X W : E → ℝ} {A q : ℝ}
    (hS : IsCompact S) (hX : ContinuousOn X S) (hW : ContinuousOn W S)
    (hWp : ∀ p ∈ S, 0 < W p) (hq : q ≤ (1 : ℝ)/2)
    (hGain : ∀ M : ℝ, 0 ≤ M → (∀ p ∈ S, |X p| ≤ M*W p) →
      ∀ p ∈ S, |X p| ≤ (A+q*M)*W p) :
    ∀ p ∈ S, |X p| ≤ 2*A*W p := by
  by_cases hne : S.Nonempty
  · obtain ⟨p, hp, hmax⟩ := hS.exists_isMaxOn hne
      (hX.abs.div hW (fun p hp => (hWp p hp).ne'))
    let M := |X p| / W p
    have hM : 0 ≤ M := div_nonneg (abs_nonneg _) (hWp p hp).le
    have hb : ∀ z ∈ S, |X z| ≤ M*W z := by
      intro z hz
      exact (div_le_iff₀ (hWp z hz)).mp (hmax hz)
    have hg := (div_le_iff₀ (hWp p hp)).mpr (hGain M hM hb p hp)
    change M ≤ A+q*M at hg
    have hM2 : M ≤ 2*A := by nlinarith only [hg,mul_le_mul_of_nonneg_right hq hM]
    intro z hz
    exact (hb z hz).trans (mul_le_mul_of_nonneg_right hM2 (hWp z hz).le)
  · exact fun p hp => (hne ⟨p,hp⟩).elim

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): the vertical
weighted kernel integral is continuous as ingoing time varies. Its bound
is obtained from compactness of the actual source rectangle. -/
theorem strip2_verticalIntegralContinuousOn {uIn uEnd wEnd w : ℝ}
    {f : ℝ × ℝ → ℝ} (hw : w ∈ Icc wEnd 0)
    (hf : ContinuousOn f (strip2 uIn uEnd wEnd)) :
    ContinuousOn (fun u => ∫ z in wEnd..w, f (u,z)) (Icc uIn uEnd) := by
  let D := strip2 uIn uEnd wEnd
  have hcomp : IsCompact D := by
    dsimp only [D]
    rw [strip2_eq_prod]
    exact isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hf
  have hmap (u : ℝ) (hu : u ∈ Icc uIn uEnd) :
      MapsTo (fun z => (u,z)) (Icc wEnd w) D := by
    intro z hz
    exact ⟨hu.1,hu.2,hz.1,hz.2.trans hw.2⟩
  have htrace (u : ℝ) (hu : u ∈ Icc uIn uEnd) :
      ContinuousOn (fun z => f (u,z)) (Icc wEnd w) :=
    hf.comp (continuousOn_const.prodMk continuousOn_id) (hmap u hu)
  intro u hu
  apply intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ => B) (μ := volume)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [uIoc_of_le hw.1]
    exact ((htrace t ht).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards with z hz
    rw [uIoc_of_le hw.1] at hz
    exact hB (t,z) (hmap t ht ⟨hz.1.le,hz.2⟩)
  · exact intervalIntegrable_const
  · filter_upwards with z hz
    rw [uIoc_of_le hw.1] at hz
    exact (hf.comp (continuousOn_id.prodMk continuousOn_const)
      (fun t ht => hmap t ht ⟨hz.1.le,hz.2⟩)).continuousWithinAt hu

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): the two scalar
transport operators absorb once their composed weighted kernel has norm
at most one half. Both initial-edge terms remain in the free term.
This is an analytic kernel theorem; it does not assume a scalar bound or
stand in for any complete graph predecessor. -/
theorem strip2G_coupledWeightedAbsorption {uIn uEnd wEnd C : ℝ}
    {X Y A B W : ℝ × ℝ → ℝ}
    (hX : ContinuousOn X (strip2 uIn uEnd wEnd))
    (hY : ContinuousOn Y (strip2 uIn uEnd wEnd))
    (hA : ContinuousOn A (strip2 uIn uEnd wEnd))
    (hB : ContinuousOn B (strip2 uIn uEnd wEnd))
    (hW : ContinuousOn W (strip2 uIn uEnd wEnd))
    (hWp : ∀ p ∈ strip2 uIn uEnd wEnd, 0 < W p)
    (hAp : ∀ p ∈ strip2 uIn uEnd wEnd, 0 ≤ A p)
    (hBp : ∀ p ∈ strip2 uIn uEnd wEnd, 0 ≤ B p)
    (hXt : ∀ p ∈ strip2 uIn uEnd wEnd,
      |X p| ≤ |X (uEnd,p.2)| + ∫ s in p.1..uEnd, A (s,p.2)*|Y (s,p.2)|)
    (hYt : ∀ p ∈ strip2 uIn uEnd wEnd,
      |Y p| ≤ |Y (p.1,wEnd)| + ∫ z in wEnd..p.2, B (p.1,z)*|X (p.1,z)|)
    (hFree : ∀ p ∈ strip2 uIn uEnd wEnd,
      |X (uEnd,p.2)| + (∫ s in p.1..uEnd, A (s,p.2)*|Y (s,wEnd)|) ≤ C*W p)
    (hKernel : ∀ p ∈ strip2 uIn uEnd wEnd,
      (∫ s in p.1..uEnd, A (s,p.2)*(∫ z in wEnd..p.2, B (s,z)*W (s,z))) ≤
        ((1 : ℝ)/2)*W p) :
    ∀ p ∈ strip2 uIn uEnd wEnd, |X p| ≤ 2*C*W p := by
  let D := strip2 uIn uEnd wEnd
  have hc : IsCompact D := by
    dsimp only [D]
    rw [strip2_eq_prod]
    exact isCompact_Icc.prod isCompact_Icc
  apply strip2G_compactWeightedAbsorption hc hX hW hWp le_rfl
  intro M hM hbound p hp
  rcases p with ⟨u,w⟩
  have hmV (s : ℝ) (hs : s ∈ Icc uIn uEnd) :
      MapsTo (fun z => (s,z)) (Icc wEnd w) D := by
    intro z hz
    exact ⟨hs.1,hs.2,hz.1,hz.2.trans hp.2.2.2⟩
  have hcV (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f D) (s : ℝ) (hs : s ∈ Icc uIn uEnd) :
      IntervalIntegrable (fun z => f (s,z)) volume wEnd w := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hp.2.2.1]
    exact hf.comp (continuousOn_const.prodMk continuousOn_id) (hmV s hs)
  have hmU : MapsTo (fun s => (s,w)) (Icc u uEnd) D := by
    intro s hs
    exact ⟨hp.1.trans hs.1,hs.2,hp.2.2⟩
  have hAc : ContinuousOn (fun s => A (s,w)) (Icc u uEnd) :=
    hA.comp (continuousOn_id.prodMk continuousOn_const) hmU
  have hYc : ContinuousOn (fun s => |Y (s,wEnd)|) (Icc u uEnd) :=
    hY.abs.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => ⟨hp.1.trans hs.1,hs.2,le_rfl,hp.2.2.1.trans hp.2.2.2⟩)
  have hInner : ContinuousOn (fun s => ∫ z in wEnd..w, B (s,z)*W (s,z)) (Icc u uEnd) :=
    (strip2_verticalIntegralContinuousOn hp.2.2 (hB.mul hW)).mono
      (fun _ hs => ⟨hp.1.trans hs.1,hs.2⟩)
  have hYmajor : ∀ s ∈ Icc uIn uEnd,
      |Y (s,w)| ≤ |Y (s,wEnd)| + M*(∫ z in wEnd..w, B (s,z)*W (s,z)) := by
    intro s hs
    have HI : (∫ z in wEnd..w, B (s,z)*|X (s,z)|) ≤
        M*(∫ z in wEnd..w, B (s,z)*W (s,z)) := by
      calc
        _ ≤ ∫ z in wEnd..w, M*(B (s,z)*W (s,z)) := by
          apply intervalIntegral.integral_mono_on hp.2.2.1
            (hcV _ (hB.mul hX.abs) s hs) ((hcV _ (hB.mul hW) s hs).const_mul M)
          intro z hz
          have H := mul_le_mul_of_nonneg_left (hbound (s,z) (hmV s hs hz)) (hBp (s,z) (hmV s hs hz))
          change B (s,z)*|X (s,z)| ≤ M*(B (s,z)*W (s,z))
          nlinarith only [H]
        _ = _ := intervalIntegral.integral_const_mul _ _
    exact (hYt (s,w) ⟨hs.1,hs.2,hp.2.2⟩).trans (add_le_add_right HI _)
  have HI : (∫ s in u..uEnd, A (s,w)*|Y (s,w)|) ≤
      (∫ s in u..uEnd, A (s,w)*|Y (s,wEnd)|) +
        M*(∫ s in u..uEnd, A (s,w)*(∫ z in wEnd..w, B (s,z)*W (s,z))) := by
    calc
      _ ≤ ∫ s in u..uEnd, A (s,w)*|Y (s,wEnd)| +
          M*(A (s,w)*(∫ z in wEnd..w, B (s,z)*W (s,z))) := by
        apply intervalIntegral.integral_mono_on hp.2.1
          (by
            apply ContinuousOn.intervalIntegrable
            rw [uIcc_of_le hp.2.1]
            exact (hA.mul hY.abs).comp (continuousOn_id.prodMk continuousOn_const) hmU)
          (by
            apply ContinuousOn.intervalIntegrable
            rw [uIcc_of_le hp.2.1]
            exact (hAc.mul hYc).add ((hAc.mul hInner).const_mul M))
        intro s hs
        have H := mul_le_mul_of_nonneg_left
          (hYmajor s ⟨hp.1.trans hs.1,hs.2⟩) (hAp (s,w) (hmU hs))
        nlinarith only [H]
      _ = _ := by
        rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
        · apply ContinuousOn.intervalIntegrable
          rw [uIcc_of_le hp.2.1]
          exact hAc.mul hYc
        · exact (by
            apply ContinuousOn.intervalIntegrable
            rw [uIcc_of_le hp.2.1]
            exact (hAc.mul hInner).const_mul M)
  have H := hXt (u,w) hp
  have HF := hFree (u,w) hp
  have HK := mul_le_mul_of_nonneg_left (hKernel (u,w) hp) hM
  nlinarith only [H,HI,HF,HK]

end CriticalCollapse.RrChainD
