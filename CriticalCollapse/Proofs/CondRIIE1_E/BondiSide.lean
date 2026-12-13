module

public import CriticalCollapse.Proofs.RrChainB.ChartInverse
public import CriticalCollapse.Proofs.EpsChainB.FirstStripSmoothCorrectedChart
public import CriticalCollapse.Proofs.FrontierW74.OpenSideChart
public import CriticalCollapse.Proofs.CextO.Locality
public import CriticalCollapse.Proofs.RrChainC.FirstStripBondiContinuity

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter RrChainB RrChainC EpsChainB DoubleNull FrontierW74
open scoped Topology

set_option autoImplicit false

/-- Equal domain germs give equal radial iterates at a common point. -/
theorem riiE1E_radialGerm {D E : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hDE : D =ᶠ[𝓝 p] E) (hp : p ∈ D) (r f : ℝ × ℝ → ℝ) (j : ℕ) :
    ((radialOperator D r)^[j]) f p = ((radialOperator E r)^[j]) f p := by
  have hRadius := CextO.partialV_germ_eventuallyEq hDE
    (Filter.EventuallyEq.rfl : r =ᶠ[𝓝[D] p] r)
  have hIter : ∀ k : ℕ,
      ((radialOperator D r)^[k]) f =ᶠ[𝓝[D] p] ((radialOperator E r)^[k]) f := by
    intro k
    induction k with
    | zero => exact Filter.EventuallyEq.rfl
    | succ k ih =>
      filter_upwards [hRadius, CextO.partialV_germ_eventuallyEq hDE ih] with q hr hf
      simp only [Function.iterate_succ_apply',radialOperator,hr,hf]
  exact (hIter j).self_of_nhdsWithin hp

/-- Localizing inside an open set preserves the germ of any intermediate
domain that contains the corresponding open restriction. -/
theorem riiE1E_openGerm {T A O : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hSmall : T ∩ O ⊆ A) (hLarge : A ⊆ T) (hO : IsOpen O) (hp : p ∈ O) :
    T =ᶠ[𝓝 p] A := by
  filter_upwards [hO.mem_nhds hp] with q hq
  exact propext ⟨fun h => hSmall ⟨h,hq⟩,fun h => hLarge h⟩

/-- Null derivatives of all orders depend only on the germ of the domain. -/
theorem riiE1E_iterateVGerm {D E : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hDE : D =ᶠ[𝓝 p] E) (hp : p ∈ D) (f : ℝ × ℝ → ℝ) (j : ℕ) :
    ((partialV D)^[j]) f p = ((partialV E)^[j]) f p := by
  have hIter : ∀ k : ℕ,
      ((partialV D)^[k]) f =ᶠ[𝓝[D] p] ((partialV E)^[k]) f := by
    intro k
    induction k with
    | zero => exact Filter.EventuallyEq.rfl
    | succ k ih =>
      simpa only [Function.iterate_succ_apply'] using CextO.partialV_germ_eventuallyEq hDE ih
  exact (hIter j).self_of_nhdsWithin hp

/-- A smooth restricted interval gives regularity of the fields evaluated
with the inverse of the entire corrected chart. -/
theorem riiE1E_correctedSideRegularity {H : ℝ → ℝ} {z B l h : ℝ}
    {T : Set (ℝ × ℝ)} {R P : ℝ × ℝ → ℝ}
    (hH : ContinuousOn H (Icc z B)) (hlh : l < h)
    (hJ : Icc l h ⊆ Icc z B) (hSmooth : ContDiffOn ℝ 3 H (Icc l h))
    (hMap : MapsTo Prod.snd T (Icc l h))
    (hR : ContDiffOn ℝ 4 R T) (hP : ContDiffOn ℝ 3 P T) :
    let χ := renormalizedV H B
    let F := fun q : ℝ × ℝ => (q.1,χ q.2)
    let U := F '' T
    let w := fun q : ℝ × ℝ => (q.1,Function.invFunOn χ (Icc z B) q.2)
    ContDiffOn ℝ 4 (R ∘ w) U ∧ ContDiffOn ℝ 3 (P ∘ w) U := by
  intro χ F U w
  have hnt : (Icc l h).Nontrivial :=
    ⟨l,⟨le_rfl,hlh.le⟩,h,⟨hlh.le,le_rfl⟩,hlh.ne⟩
  obtain ⟨hG,_⟩ := firstStrip_correctedChart_sideDiffeo hH hJ ordConnected_Icc hnt hSmooth
  have hzB : z < B := (hJ ⟨le_rfl,hlh.le⟩).1.trans_lt
    (hlh.trans_le (hJ ⟨hlh.le,le_rfl⟩).2)
  have hGlo := (rrF1ChDef_diffeomorphism hzB 0 (by simpa using hH)).strictMonoOn
  let w₀ := fun q : ℝ × ℝ => (q.1,Function.invFunOn χ (Icc l h) q.2)
  have hEq : EqOn w w₀ U := by
    rintro _ ⟨q,hq,rfl⟩
    exact Prod.ext rfl ((hGlo.injOn.leftInvOn_invFunOn (hJ (hMap hq))).trans
      (hG.leftInvOn (hMap hq)).symm)
  have hw₀ : MapsTo w₀ U T := by
    rintro _ ⟨q,hq,rfl⟩
    have he : w₀ (F q) = q := Prod.ext rfl (hG.leftInvOn (hMap hq))
    rwa [he]
  have hc : ContDiffOn ℝ 4 w₀ U :=
    contDiffOn_fst.prodMk (hG.contDiffOn_inv.comp contDiffOn_snd (by
      rintro _ ⟨q,hq,rfl⟩
      exact mem_image_of_mem χ (hMap hq)))
  exact ⟨(hR.comp hc hw₀).congr (fun _ hq => congrArg R (hEq hq)),
    (hP.comp (hc.of_le (by norm_num)) hw₀).congr (fun _ hq => congrArg P (hEq hq))⟩

/-- Extend a continuous pointwise bound across the removed horizontal line. -/
theorem riiE1E_extendOffSeam {T : Set (ℝ × ℝ)} {s : ℝ} {f g : ℝ × ℝ → ℝ}
    (hDense : T ⊆ closure (interior T)) (hf : ContinuousOn f T) (hg : ContinuousOn g T)
    (h : ∀ q ∈ T, q.2 ≠ s → f q ≤ g q) : ∀ q ∈ T, f q ≤ g q := by
  let A : Set (ℝ × ℝ) := {q ∈ T | q.2 ≠ s}
  have hA : T ⊆ closure A := by
    refine hDense.trans (closure_minimal ?_ isClosed_closure)
    intro p hp
    apply mem_closure_iff.mpr
    intro O hO hpO
    have hd : Dense ((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' ({s}ᶜ : Set ℝ)) :=
      (dense_compl_singleton s).preimage isOpenMap_snd
    obtain ⟨q,⟨hq,hq'⟩⟩ := hd.inter_open_nonempty (O ∩ interior T)
      (hO.inter isOpen_interior) ⟨p,hpO,hp⟩
    exact ⟨q,hq.1,interior_subset hq.2,hq'⟩
  intro q hq
  exact ContinuousWithinAt.closure_le (hA hq)
    ((hf q hq).mono inter_subset_left) ((hg q hq).mono inter_subset_left)
    (fun p hp => h p hp.1 hp.2)

end CriticalCollapse.Cond
