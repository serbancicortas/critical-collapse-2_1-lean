module

public import CriticalCollapse.Proofs.BpChainB.Region
public import CriticalCollapse.Proofs.BpChainC.BootstrapCompactness

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology Model2

/--: W is the set of positive heights
whose entire source rectangle exists and satisfies A0-A3. Its pointwise
clauses are the source A1-A3 with constants 10, 100, 100. The additional
blueshift comparison and exponential identity are conclusions of step 6.
All field derivatives use their own original domains. -/
noncomputable def bootstrapHeights (p : ℕ) (L u0 uTop vTop lam : ℝ)
    (E D : Set (ℝ × ℝ)) (O0 r0 phi0 O r phi : ℝ × ℝ → ℝ) : Set ℝ :=
  {w | w ∈ Ioc 0 vTop ∧ Icc u0 uTop ×ˢ Icc 0 w ⊆ D ∧
    ∀ q ∈ Icc u0 uTop ×ˢ Icc 0 w,
      0 < partialV D r q ∧
      partialV D r q ≤ 10*Real.exp (-BpChainB.coneB L u0 E O0 r0 (q.1,0)) ∧
      |renormLapse D O r q-renormLapse E O0 r0 (q.1,0)| ≤
        100*Real.exp (-BpChainB.coneB L u0 E O0 r0 (q.1,0))*q.2^(1/4 : ℝ)*|q.1| *
          (renormLapse E O0 r0 (q.1,0))^2 ∧
      (∫ t in (0 : ℝ)..q.2, |renormDvPhi D r phi (q.1,t)-renormDvPhi E r0 phi0 (q.1,t)|^2) ≤
        100*lam^2*q.2^(2*p+1)*Real.exp (2*BpChainB.coneB L u0 E O0 r0 (q.1,0))}

/-- BP-PERT#openness-closedness-existence, L.632-637: the actual
bootstrap set is downward closed among its positive heights. -/
theorem bootstrapHeights_downward {p : ℕ} {L u0 uTop vTop lam : ℝ}
    {E D : Set (ℝ × ℝ)} {O0 r0 phi0 O r phi : ℝ × ℝ → ℝ}
    {w v : ℝ} (hw : w ∈ bootstrapHeights p L u0 uTop vTop lam E D O0 r0 phi0 O r phi)
    (hv : 0 < v) (hvw : v ≤ w) :
    v ∈ bootstrapHeights p L u0 uTop vTop lam E D O0 r0 phi0 O r phi := by
  have hsub : Icc u0 uTop ×ˢ Icc 0 v ⊆ Icc u0 uTop ×ˢ Icc 0 w :=
    fun _ hq => ⟨hq.1,hq.2.1,hq.2.2.trans hvw⟩
  exact ⟨⟨hv,hvw.trans hw.1.2⟩,hsub.trans hw.2.1,fun q hq => hw.2.2 q (hsub hq)⟩

/-- BP-PERT#openness-closedness-existence, L.641-649: a downward
closed set of heights with a strict right extension at each nonfinal
member is relatively open. The endpoint member is included. -/
theorem bpPert_heights_isOpen {vTop : ℝ} {W : Set ℝ}
    (hdown : ∀ w ∈ W, ∀ v : ℝ, 0 < v → v ≤ w → v ∈ W)
    (hext : ∀ w ∈ W, w < vTop → ∃ w' ∈ W, w < w') :
    IsOpen {h : Ioc (0 : ℝ) vTop | h.1 ∈ W} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  by_cases hlast : x.1=vTop
  · exact Filter.Eventually.of_forall (fun y => hdown x.1 hx y.1 y.2.1
      (by rw [hlast]; exact y.2.2))
  · obtain ⟨w',hw',hxx⟩ := hext x.1 hx (lt_of_le_of_ne x.2.2 hlast)
    have hn : ∀ᶠ y : Ioc (0 : ℝ) vTop in 𝓝 x, y.1 < w' :=
      (continuous_subtype_val.tendsto x).eventually (Iio_mem_nhds hxx)
    filter_upwards [hn] with y hy
    exact hdown w' hw' y.1 y.2.1 hy.le

/-- BP-PERT#openness-closedness-existence, L.651-654: a source
height set is relatively closed if every positive height approachable
from below by members belongs to the set. -/
theorem bpPert_heights_isClosed {vTop : ℝ} {W : Set ℝ}
    (hlimit : ∀ w ∈ Ioc (0 : ℝ) vTop,
      (∀ t ∈ Ico (0 : ℝ) w, ∃ v ∈ W, t < v) → w ∈ W) :
    IsClosed {h : Ioc (0 : ℝ) vTop | h.1 ∈ W} := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  apply hlimit x.1 x.2
  intro t ht
  have hn : {y : Ioc (0 : ℝ) vTop | t < y.1} ∈ 𝓝 x :=
    (continuous_subtype_val.tendsto x).eventually (Ioi_mem_nhds ht.2)
  obtain ⟨y,hy,hyW⟩ := (mem_closure_iff_nhds.mp hx) _ hn
  exact ⟨y.1,hyW,hy⟩

/-- BP-PERT#openness-closedness-existence, L.641-649: the finite
strict-gap extension works with continuity only on the actual closed
collar. Continuous extensions are used solely inside this analytic proof. -/
theorem bpPert_finite_gap_extension_on {n : ℕ} {a b w wBig : ℝ}
    (hwBig : w < wBig) (f g : Fin n → ℝ × ℝ → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (Icc a b ×ˢ Icc w wBig))
    (hg : ∀ i, ContinuousOn (g i) (Icc a b ×ˢ Icc w wBig))
    (hgap : ∀ i, ∀ u ∈ Icc a b, f i (u,w) < g i (u,w)) :
    ∃ w' ∈ Ioc w wBig, ∀ q ∈ Icc a b ×ˢ Icc w w', ∀ i, f i q < g i q := by
  let S := Icc a b ×ˢ Icc w wBig
  have hext : ∀ i, ∃ F G : C(ℝ × ℝ,ℝ), EqOn F (f i) S ∧ EqOn G (g i) S := by
    intro i
    let Fi : C(S,ℝ) := ⟨fun q => f i q,(hf i).domRestrict⟩
    let Gi : C(S,ℝ) := ⟨fun q => g i q,(hg i).domRestrict⟩
    obtain ⟨F,hF⟩ := Fi.exists_restrict_eq (isCompact_Icc.prod isCompact_Icc).isClosed
    obtain ⟨G,hG⟩ := Gi.exists_restrict_eq (isCompact_Icc.prod isCompact_Icc).isClosed
    refine ⟨F,G,?_,?_⟩
    · intro q hq
      exact congrArg (fun H : C(S,ℝ) => H ⟨q,hq⟩) hF
    · intro q hq
      exact congrArg (fun H : C(S,ℝ) => H ⟨q,hq⟩) hG
  choose F G hF hG using hext
  have hgaps : ∀ i, ∀ u ∈ Icc a b, F i (u,w) < G i (u,w) := by
    intro i u hu
    rw [hF i ⟨hu,le_rfl,hwBig.le⟩,hG i ⟨hu,le_rfl,hwBig.le⟩]
    exact hgap i u hu
  obtain ⟨v,hv,hvGap⟩ := bpPert_finite_gap_extension (fun i => F i) (fun i => G i)
    (fun i => (F i).continuous) (fun i => (G i).continuous) hgaps
  let w' := min v wBig
  have hw' : w < w' := lt_min hv hwBig
  refine ⟨w',⟨hw',min_le_right _ _⟩,?_⟩
  intro q hq i
  have hqS : q ∈ S := ⟨hq.1,hq.2.1,hq.2.2.trans (min_le_right _ _)⟩
  rw [← hF i hqS,← hG i hqS]
  exact hvGap q ⟨hq.1,hq.2.1,hq.2.2.trans (min_le_left _ _)⟩ i

end CriticalCollapse.BpChainC
