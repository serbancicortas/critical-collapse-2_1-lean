module

public import CriticalCollapse.Proofs.Rij276.CentreWeighted
public import CriticalCollapse.Proofs.Rij276.IntegratedKernels
public import CriticalCollapse.Proofs.Ria279.ClippedGeometrySeven

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull Rij276 Ria279

/-- K4b–K4c: a uniform mixed-jet bound on the clipped past yields
the incoming weighted derivative from the centre and the outgoing
weighted derivative from its actual clipped endpoint. -/
theorem r63b4_improvedWeightedTransport {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    {u v seam P Q L : ℝ} (huv : u ≤ v) (hus : u ≤ seam)
    (hP : 0 ≤ P) (hL : 0 ≤ L)
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hf : ContDiffOn ℝ 2 f D)
    (hT : clippedDelta7 u v seam ⊆ D)
    (hcl : clippedDelta7 u v seam ⊆ closure (interior D))
    (hrc : r (u,u) = 0) (hz : ∀ p ∈ D, r p = 0 → f p = 0)
    (hrows : ∀ p ∈ clippedDelta7 u v seam,
      (p.2-p.1)/4 ≤ r p ∧ |f p| ≤ L*r p ∧
      |partialU D r p| ≤ P ∧ |partialV D r p| ≤ P)
    (hW : ∀ p ∈ clippedDelta7 u v seam, p.1 < p.2 →
      |partialU D (partialV D (fun q => Real.sqrt (r q)*f q)) p| ≤ Q) :
    let W := fun q => Real.sqrt (r q)*f q
    |partialU D W (u,v)| ≤ (v-u)*Q ∧
      |partialV D W (u,v)| ≤ |partialV D W (min v seam,v)|+(min v seam-u)*Q := by
  intro W
  let b := min v seam
  have hub : u ≤ b := le_min huv hus
  have hbv : b ≤ v := min_le_left _ _
  have hU (t : ℝ) (ht : t ∈ Icc u v) : (u,t) ∈ clippedDelta7 u v seam :=
    ⟨le_rfl,le_min ht.1 hus,ht.2⟩
  have hV (s : ℝ) (hs : s ∈ Icc u b) : (s,v) ∈ clippedDelta7 u v seam :=
    ⟨hs.1,hs.2,le_rfl⟩
  have hmU : MapsTo (fun t => (u,t)) (Icc u v) D := fun t ht => hT (hU t ht)
  have hmV : MapsTo (fun t => (t,v)) (Icc u b) D := fun t ht => hT (hV t ht)
  have hcU := sqrtProduct_expr_continuousOn
    (hr.continuousOn.comp (by fun_prop) hmU) (hf.continuousOn.comp (by fun_prop) hmU)
    ((contDiffOn_partialU (n := 1) hr hD).continuousOn.comp (by fun_prop) hmU)
    ((contDiffOn_partialU (n := 1) hf hD).continuousOn.comp (by fun_prop) hmU) hL hP
    (fun t ht => by change 0 ≤ r (u,t); linarith only [(hrows _ (hU t ht)).1,ht.1])
    (fun t ht => (hrows _ (hU t ht)).2.1) (fun t ht => (hrows _ (hU t ht)).2.2.1)
  have hcV := sqrtProduct_expr_continuousOn
    (hr.continuousOn.comp (by fun_prop) hmV) (hf.continuousOn.comp (by fun_prop) hmV)
    ((contDiffOn_partialV (n := 1) hr hD).continuousOn.comp (by fun_prop) hmV)
    ((contDiffOn_partialV (n := 1) hf hD).continuousOn.comp (by fun_prop) hmV) hL hP
    (fun t ht => by change 0 ≤ r (t,v); linarith only [(hrows _ (hV t ht)).1,ht.2.trans hbv])
    (fun t ht => (hrows _ (hV t ht)).2.1) (fun t ht => (hrows _ (hV t ht)).2.2.2)
  have hcu : ContinuousOn (fun t => partialU D W (u,t)) (Icc u v) :=
    hcU.congr (fun t ht => sqrtProduct_partialU hD (hr.of_le (by norm_num))
      (hf.of_le (by norm_num)) (hmU ht) (hz _ (hmU ht)))
  have hcv : ContinuousOn (fun s => partialV D W (s,v)) (Icc u b) :=
    hcV.congr (fun s ht => sqrtProduct_partialV hD (hr.of_le (by norm_num))
      (hf.of_le (by norm_num)) (hmV ht) (hz _ (hmV ht)))
  have hpU (t : ℝ) (ht : t ∈ Ioo u v) : 0 < r (u,t) := by
    linarith only [(hrows _ (hU t (Ioo_subset_Icc_self ht))).1,ht.1]
  have hpV (t : ℝ) (ht : t ∈ Ioo u b) : 0 < r (t,v) := by
    linarith only [(hrows _ (hV t (Ioo_subset_Icc_self ht))).1,ht.2.trans_le hbv]
  have heU := outgoing_null_majorant huv hcu hmU
    (fun t ht => (sqrtProduct_partials_differentiable hD hr hf
      (hmU (Ioo_subset_Icc_self ht)) (hpU t ht)).1)
    (B := fun _ => Q) (fun t ht => by
      have htT := hU t (Ioo_subset_Icc_self ht)
      have hp := hT htT
      have hcomm := partialUV_comm_withinAt hD hp
        (((hr _ hp).sqrt (hpU t ht).ne').mul (hf _ hp)) (hcl htT)
      change partialU D (partialV D W) (u,t) =
        partialV D (partialU D W) (u,t) at hcomm
      rw [← hcomm]
      exact hW _ htT ht.1) intervalIntegrable_const
  have hder (t : ℝ) (ht : t ∈ Ioo u b) :
      HasDerivAt (fun s => partialV D W (s,v)) (partialU D (partialV D W) (t,v)) t := by
    have hpath : HasDerivWithinAt (fun s : ℝ => (s,v)) ((1:ℝ),0) (Icc u b) t :=
      (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ v)
    have hdiff := (sqrtProduct_partials_differentiable hD hr hf
      (hmV (Ioo_subset_Icc_self ht)) (hpV t ht)).2
    exact (hdiff.hasFDerivWithinAt.comp_hasDerivWithinAt t hpath hmV).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have heV := norm_sub_le_integral_of_norm_deriv_le_of_le hub hcv
    (fun t ht => (hder t ht).differentiableAt.differentiableWithinAt)
    (ae_of_all _ fun t ht => by
      rw [(hder t ht).deriv,Real.norm_eq_abs]
      exact hW _ (hV t (Ioo_subset_Icc_self ht)) (ht.2.trans_le hbv))
    (show IntervalIntegrable (fun _ : ℝ => Q) volume u b from intervalIntegrable_const)
  have hzero : partialU D W (u,u) = 0 := by
    have hp := hmU (show u ∈ Icc u v from ⟨le_rfl,huv⟩)
    change partialU D (fun q => Real.sqrt (r q)*f q) (u,u) = 0
    rw [sqrtProduct_partialU hD (hr.of_le (by norm_num)) (hf.of_le (by norm_num))
      hp (hz _ hp),hrc,Real.sqrt_zero]
    simp
  simp only [hzero,sub_zero,intervalIntegral.integral_const,smul_eq_mul] at heU
  simp only [Real.norm_eq_abs,intervalIntegral.integral_const,smul_eq_mul] at heV
  refine ⟨heU,?_⟩
  calc
    |partialV D W (u,v)| ≤
        |partialV D W (u,v)-partialV D W (b,v)|+|partialV D W (b,v)| := by
      simpa only [sub_add_cancel] using
        abs_add_le (partialV D W (u,v)-partialV D W (b,v)) (partialV D W (b,v))
    _ ≤ _ := by
      rw [abs_sub_comm] at heV
      linarith only [heV]

end CriticalCollapse.RrChainA
