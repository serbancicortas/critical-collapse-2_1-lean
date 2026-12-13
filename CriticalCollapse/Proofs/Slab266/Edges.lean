module

public import CriticalCollapse.Proofs.Ap263.SourceNorm
public import CriticalCollapse.Proofs.LocRi191.EdgeData

@[expose] public section
namespace CriticalCollapse.Slab266
open Set Filter Topology Ap263 DoubleNull GtCore148

/-- Graph node GT-CONT-SLAB, data edges: the
component C1 control is continuous on the classical solution domain. -/
theorem gtContSlab_sizeContinuous {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ) :
    ContinuousOn (firstOrderSize D Ω r φ) D := by
  have hk := hs.1
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le
    (by exact_mod_cast (by omega : 2 ≤ k+1))
  have hw : ContDiffOn ℝ 2 (fun p => Real.log (Ω p)) D :=
    (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).of_le (by exact_mod_cast hk)
  have hf : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hk)
  exact ((((((((hr.continuousOn.abs.add hw.continuousOn.abs).add hf.continuousOn.abs).add
    (contDiffOn_partialU (n := 1) hr hs.2.1).continuousOn.abs).add
    (contDiffOn_partialU (n := 1) hw hs.2.1).continuousOn.abs).add
    (contDiffOn_partialU (n := 1) hf hs.2.1).continuousOn.abs).add
    (contDiffOn_partialV (n := 1) hr hs.2.1).continuousOn.abs).add
    (contDiffOn_partialV (n := 1) hw hs.2.1).continuousOn.abs).add
    (contDiffOn_partialV (n := 1) hf hs.2.1).continuousOn.abs)

/-- Graph node GT-CONT-SLAB, data edges: the first
and second derivatives of any u trace equal the within-domain partials,
including endpoints of the data interval. -/
theorem gtContSlab_traceU {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {v : ℝ}
    (hD : UniqueDiffOn ℝ D) (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ 2 f D) (hsub : ∀ u ∈ I, (u,v) ∈ D) :
    ∀ u ∈ I,
      derivWithin (fun s => f (s,v)) I u = partialU D f (u,v) ∧
      iteratedDerivWithin 2 (fun s => f (s,v)) I u =
        partialU D (partialU D f) (u,v) := by
  have he : EqOn (derivWithin (fun s => f (s,v)) I)
      (fun s => partialU D f (s,v)) I := by
    intro u hu
    exact (sliceU (hf.differentiableOn two_ne_zero _ (hsub u hu)) hsub).derivWithin (hI u hu)
  intro u hu
  have hd := sliceU
    ((contDiffOn_partialU (n := 1) hf hD).differentiableOn one_ne_zero _ (hsub u hu)) hsub
  have hh := (hd.congr_of_mem he hu).derivWithin (hI u hu)
  exact ⟨he hu,by simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using hh⟩

/-- Graph node GT-CONT-SLAB, data edges: the
corresponding first and second xi trace identities on any data interval. -/
theorem gtContSlab_traceV {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {f : ℝ × ℝ → ℝ} {u : ℝ}
    (hD : UniqueDiffOn ℝ D) (hI : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ 2 f D) (hsub : ∀ v ∈ I, (u,v) ∈ D) :
    ∀ v ∈ I,
      derivWithin (fun s => f (u,s)) I v = partialV D f (u,v) ∧
      iteratedDerivWithin 2 (fun s => f (u,s)) I v =
        partialV D (partialV D f) (u,v) := by
  have he : EqOn (derivWithin (fun s => f (u,s)) I)
      (fun s => partialV D f (u,s)) I := by
    intro v hv
    exact (sliceV (hf.differentiableOn two_ne_zero _ (hsub v hv)) hsub).derivWithin (hI v hv)
  intro v hv
  have hd := sliceV
    ((contDiffOn_partialV (n := 1) hf hD).differentiableOn one_ne_zero _ (hsub v hv)) hsub
  have hh := (hd.congr_of_mem he hv).derivWithin (hI v hv)
  exact ⟨he hv,by simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using hh⟩

/-- Graph node GT-CONT-SLAB, data edges: a
classical solution supplies all source DR regularity and the u Ray equation
on every nondegenerate u interval contained in its domain. -/
theorem gtContSlab_edgeDataU {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {I : Set ℝ} {v : ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω r φ) (hI : UniqueDiffOn ℝ I)
    (hsub : ∀ u ∈ I, (u,v) ∈ D) :
    ContDiffOn ℝ k (fun u => (r (u,v),Real.log (Ω (u,v)),φ (u,v))) I ∧
    ContDiffOn ℝ (k+1 : ℕ) (fun u => r (u,v)) I ∧
    ∀ u ∈ I, edgeRay I (fun u => (r (u,v),Real.log (Ω (u,v)),φ (u,v))) u = 0 := by
  have hk := hs.1
  have hrk : ContDiffOn ℝ k r D := hs.2.2.2.1.of_le (by exact_mod_cast Nat.le_succ k)
  have hwk := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hY := hrk.prodMk (hwk.prodMk hs.2.2.2.2.1)
  have hr : ContDiffOn ℝ 2 r D := hrk.of_le (by exact_mod_cast hk)
  have hw : ContDiffOn ℝ 2 (fun p => Real.log (Ω p)) D := hwk.of_le (by exact_mod_cast hk)
  have hf : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hk)
  refine ⟨hY.comp (contDiffOn_id.prodMk contDiffOn_const) hsub,
    hs.2.2.2.1.comp (contDiffOn_id.prodMk contDiffOn_const) hsub,?_⟩
  intro u hu
  obtain ⟨r1,r2⟩ := gtContSlab_traceU hs.2.1 hI hr hsub u hu
  have w1 := (gtContSlab_traceU hs.2.1 hI hw hsub u hu).1
  have f1 := (gtContSlab_traceU hs.2.1 hI hf hsub u hu).1
  have he := hs.2.2.2.2.2.2 (u,v) (hsub u hu)
  have hc := (BPIds2.gt04_constraints_of_ray hs.2.1 hr
    (hs.2.2.1.of_le (by exact_mod_cast (by omega : 1 ≤ k))) (hsub u hu)
    (hs.2.2.2.2.2.1 _ (hsub u hu)) he.2.2.2.1 he.2.2.2.2).1
  simpa only [edgeRay,r1,r2,w1,f1,GT03.constraintU] using hc

/-- Graph node GT-CONT-SLAB, data edges: all
source DR regularity and the xi Ray equation on a contained xi interval. -/
theorem gtContSlab_edgeDataV {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {I : Set ℝ} {u : ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω r φ) (hI : UniqueDiffOn ℝ I)
    (hsub : ∀ v ∈ I, (u,v) ∈ D) :
    ContDiffOn ℝ k (fun v => (r (u,v),Real.log (Ω (u,v)),φ (u,v))) I ∧
    ContDiffOn ℝ (k+1 : ℕ) (fun v => r (u,v)) I ∧
    ∀ v ∈ I, edgeRay I (fun v => (r (u,v),Real.log (Ω (u,v)),φ (u,v))) v = 0 := by
  have hk := hs.1
  have hrk : ContDiffOn ℝ k r D := hs.2.2.2.1.of_le (by exact_mod_cast Nat.le_succ k)
  have hwk := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have hY := hrk.prodMk (hwk.prodMk hs.2.2.2.2.1)
  have hr : ContDiffOn ℝ 2 r D := hrk.of_le (by exact_mod_cast hk)
  have hw : ContDiffOn ℝ 2 (fun p => Real.log (Ω p)) D := hwk.of_le (by exact_mod_cast hk)
  have hf : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hk)
  refine ⟨hY.comp (contDiffOn_const.prodMk contDiffOn_id) hsub,
    hs.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hsub,?_⟩
  intro v hv
  obtain ⟨r1,r2⟩ := gtContSlab_traceV hs.2.1 hI hr hsub v hv
  have w1 := (gtContSlab_traceV hs.2.1 hI hw hsub v hv).1
  have f1 := (gtContSlab_traceV hs.2.1 hI hf hsub v hv).1
  have he := hs.2.2.2.2.2.2 (u,v) (hsub v hv)
  have hc := (BPIds2.gt04_constraints_of_ray hs.2.1 hr
    (hs.2.2.1.of_le (by exact_mod_cast (by omega : 1 ≤ k))) (hsub v hv)
    (hs.2.2.2.2.2.1 _ (hsub v hv)) he.2.2.2.1 he.2.2.2.2).2
  simpa only [edgeRay,r1,r2,w1,f1,GT03.constraintV] using hc

end CriticalCollapse.Slab266
