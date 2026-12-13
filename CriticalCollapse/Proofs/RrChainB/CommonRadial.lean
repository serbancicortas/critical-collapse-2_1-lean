module

public import CriticalCollapse.Proofs.Rrx294.CommonRadius

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set

/-- Graph node RR-63-F, I-m (P63-65-RERUNS §3.6): continuous
monotone source radii have exactly their endpoint intervals as radial
images; their common radial interval is the intersection of those images. -/
theorem rr63F_commonRadialInterval {a b : ℝ} {r rE : ℝ → ℝ} (hab : a ≤ b)
    (hr : ContinuousOn r (Icc a b)) (he : ContinuousOn rE (Icc a b))
    (hm : MonotoneOn r (Icc a b)) (hmE : MonotoneOn rE (Icc a b)) :
    r '' Icc a b = Icc (r a) (r b) ∧
    rE '' Icc a b = Icc (rE a) (rE b) ∧
    (r '' Icc a b) ∩ (rE '' Icc a b) =
      Icc (max (r a) (rE a)) (min (r b) (rE b)) := by
  have hI := hr.image_Icc_of_monotoneOn hab hm
  have hIE := he.image_Icc_of_monotoneOn hab hmE
  refine ⟨hI,hIE,?_⟩
  rw [hI,hIE]
  ext x
  simp only [mem_inter_iff,mem_Icc,max_le_iff,le_min_iff]
  tauto

/-- Graph node RR-63-F, I-m (P63-65-RERUNS §3.6; difference-in-Bondi
formula L.901): for every radius in the actual common image, choosing
its epsilon preimage puts both ends of the background shift segment in
the background radial image. No extension of either profile is used. -/
theorem rr63F_commonRadiusPreimage {a b x : ℝ} {r rE : ℝ → ℝ} (hab : a ≤ b)
    (hr : ContinuousOn r (Icc a b)) (hm : MonotoneOn r (Icc a b))
    (hx : x ∈ (r '' Icc a b) ∩ (rE '' Icc a b)) :
    ∃ v ∈ Icc a b, rE v = x ∧ r v ∈ Icc (r a) (r b) ∧
      x ∈ Icc (r a) (r b) ∧ uIcc (r v) x ⊆ r '' Icc a b := by
  obtain ⟨v,hv,hvx⟩ := hx.2
  have hI := hr.image_Icc_of_monotoneOn hab hm
  have hvB : r v ∈ Icc (r a) (r b) := hI ▸ mem_image_of_mem r hv
  have hxB : x ∈ Icc (r a) (r b) := hI ▸ hx.1
  refine ⟨v,hv,hvx,hvB,hxB,?_⟩
  rw [hI]
  exact uIcc_subset_Icc hvB hxB

/-- Graph node RR-63-F, I-m (P63-65-RERUNS §3.6): same-null-point
C2 differences and radius displacement imply the complete order-zero,
one and two equal-radius conclusion on the actual common radial image.
All shift memberships follow from source image geometry inside the proof. -/
theorem rr63F_commonRadiusC2 {a b eps B C R : ℝ} {r rE f fE : ℝ → ℝ}
    (hab : a < b) (hr : ContinuousOn r (Icc a b))
    (hm : StrictMonoOn r (Icc a b))
    (hf : ContDiffOn ℝ 3 f (Icc (r a) (r b)))
    (hB : ∀ k : ℕ, k ≤ 3 → ∀ x ∈ Icc (r a) (r b),
      |iteratedDerivWithin k f (Icc (r a) (r b)) x| ≤ B)
    (hB0 : 0 ≤ B) (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hR : ∀ v ∈ Icc a b, |rE v-r v| ≤ R*eps)
    (hpair : ∀ v ∈ Icc a b, ∀ i : ℕ, i ≤ 2 →
      |iteratedDerivWithin i fE (rE '' Icc a b) (rE v)-
        (1-eps)*iteratedDerivWithin i f (Icc (r a) (r b)) (r v)| ≤ C*eps) :
    ∀ x ∈ (r '' Icc a b) ∩ (rE '' Icc a b), ∀ i : ℕ, i ≤ 2 →
      |iteratedDerivWithin i fE (rE '' Icc a b) x-
        iteratedDerivWithin i f (Icc (r a) (r b)) x| ≤ (C+B*R+B)*eps := by
  have hrab : r a < r b := hm ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab
  intro x hx
  obtain ⟨v,hv,hvx,hvB,hxB,_⟩ := rr63F_commonRadiusPreimage hab.le hr hm.monotoneOn hx
  have H := Rrx294.regionIIEpsilonPart2_commonRadiusC2 hrab
    (ρE := rE v) (by simpa only [hvx] using hxB) hvB hf hB hB0 he0 he1
    (hR v hv) (hpair v hv)
  simpa only [hvx] using H

end CriticalCollapse.RrChainB
