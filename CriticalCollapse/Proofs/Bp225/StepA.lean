module

public import CriticalCollapse.Proofs.BpTsc.Trapped
public import CriticalCollapse.Proofs.Gt222.FirstSingularity
public import CriticalCollapse.Proofs.Geom.FirstSingular

@[expose] public section
namespace CriticalCollapse.Bp225
open Set Geom

/-- Analytic input of BP-TSC step A: a nonnegative outgoing partial
along a contained segment `{u} × [a,b]` gives `f(u,a) ≤ f(u,b)` (the mirror of `BpTsc.outgoing_le`). -/
theorem outgoing_ge {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 1 f D)
    {a b u : ℝ} (hab : a ≤ b) (hseg : ∀ t ∈ Icc a b, (u, t) ∈ D)
    (hsign : ∀ t ∈ Icc a b, 0 ≤ partialV D f (u, t)) :
    f (u, a) ≤ f (u, b) := by
  have hi := Energy2.integral_partialV_segment hD hf (a := a) (b := b) (u := u)
    (by simpa [uIcc_of_le hab] using hseg)
  have hn : 0 ≤ ∫ t in a..b, partialV D f (u, t) :=
    intervalIntegral.integral_nonneg hab hsign
  linarith

/-- Graph node BP-TSC#stepA-strip-in-D: let `D` be a maximal
development (class `C^3`) with `u_a < u_b ≤ v_1 < v_2 ≤ 2 r_in`, let `[u_a,u_b) × {v_1} ⊆ D` and
`(u_a, v_2) ∈ D` (H1), and suppose every point of `D ∩ Σ` is regular
(`∂_v r > 0`), where `Σ := [u_a,u_b) × [v_1,v_2]`. Then `Σ ⊆ D` and all of `Σ` is regular.
Hypotheses (H2), (H3), (H4) of BP-TSC are not used by step A and are omitted. The standing
hypothesis `Λ < 0` (GT-24 and BP-MON need it) is the only addition. -/
theorem bpTscStepA_stripInD {Λ rIn : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hD : IsMaximalDevelopment 3 Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    {ua ub v1 v2 : ℝ} (_hab : ua < ub) (hbv1 : ub ≤ v1) (_hv12 : v1 < v2) (hv2 : v2 ≤ 2 * rIn)
    (hH1a : ∀ u ∈ Ico ua ub, (u, v1) ∈ D) (hH1b : (ua, v2) ∈ D)
    (hreg : ∀ x ∈ D ∩ (Ico ua ub ×ˢ Icc v1 v2), 0 < partialV D r x) :
    Ico ua ub ×ˢ Icc v1 v2 ⊆ D ∧
      ∀ x ∈ Ico ua ub ×ˢ Icc v1 v2, 0 < partialV D r x := by
  have hdev := hD.1
  have hs := hdev.2.2.2.2.2.1
  have huniq : UniqueDiffOn ℝ D := hs.2.1
  have hrC1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by
    norm_cast)
  have hmon := (BpMon4.bpMon_amended hdev hΛ).1
  have hua0 : 0 ≤ ua := (hdev.2.1 hH1b).1
  have hsub : Ico ua ub ×ˢ Icc v1 v2 ⊆ D := by
    intro y hy
    by_contra hyD
    have hyT : y ∈ domainOfDependence rIn :=
      ⟨hua0.trans hy.1.1, by linarith [hy.1.2, hy.2.1], hy.2.2.trans hv2⟩
    obtain ⟨-, -, ⟨x, hx⟩, hall⟩ := bpFsp_firstSingularPoint hdev ⟨hyT, hyD⟩
    obtain ⟨hfs, hxu, hxv⟩ := hall x hx
    have hxT := hfs.1.1
    have hxD := hfs.1.2
    have hx1 : ua < x.1 := by
      by_contra h
      exact hxD (hdev.2.2.2.1 (ua, v2) hH1b x hxT (not_lt.mp h) (hxv.trans hy.2.2))
    have hxub : x.1 < ub := lt_of_le_of_lt hxu hy.1.2
    have hx2 : v1 < x.2 := by
      by_contra h
      have hmem : (x.1, v1) ∈ D := hH1a x.1 ⟨hx1.le, hxub⟩
      exact hxD (hdev.2.2.2.1 (x.1, v1) hmem x hxT le_rfl (not_lt.mp h))
    have hx2v : x.2 ≤ v2 := hxv.trans hy.2.2
    have hxlt : x.1 < x.2 := by linarith
    obtain ⟨vq, hvq1, hvq2⟩ : ∃ vq : ℝ, v1 < vq ∧ vq < x.2 :=
      ⟨(v1 + x.2) / 2, by linarith, by linarith⟩
    have hxvq : x.1 < vq := by linarith
    have hpastD : ∀ z : ℝ × ℝ, z ∈ domainOfDependence rIn → z.1 ≤ x.1 → z.2 ≤ x.2 →
        z ≠ x → z ∈ D := fun z hz h1 h2 hne => hfs.2 ⟨⟨hz, h1, h2⟩, hne⟩
    have hvqne : ∀ t : ℝ, (t, vq) ≠ x := fun t h => hvq2.ne (congrArg Prod.snd h)
    have hTvq : ∀ t : ℝ, 0 ≤ t → t ≤ x.1 → (t, vq) ∈ domainOfDependence rIn :=
      fun t h0 h1 => ⟨h0, by show t ≤ vq; linarith, by show vq ≤ 2 * rIn; linarith⟩
    have hmemq : (x.1, vq) ∈ D := hpastD _ (hTvq _ hxT.1 le_rfl) le_rfl hvq2.le (hvqne _)
    have hcpos : 0 < r (x.1, vq) := by
      have hr0 := hdev.2.2.2.2.2.2.1 _ hmemq
      rcases lt_or_eq_of_le hr0.1 with h | h
      · exact h
      · exfalso
        have hc : (x.1, vq) ∈ centerLine := hr0.2.mp h.symm
        have h' : x.1 = vq := hc
        linarith
    obtain ⟨z, hz, hzlt⟩ := Gt222.gt24_smallRadius hD hΛ hfs hxlt (q := (ua, vq))
      hx1 hvq2 hcpos
    have hzD : z ∈ D := hpastD z hz.1.2 hz.1.1.1.2 hz.1.1.2.2 hz.2
    have hz1ub : z.1 < ub := lt_of_le_of_lt hz.1.1.1.2 hxub
    have hseg1 : ∀ t ∈ Icc vq z.2, (z.1, t) ∈ D := by
      intro t ht
      exact hdev.2.2.2.1 z hzD (z.1, t)
        ⟨hua0.trans hz.1.1.1.1, by show z.1 ≤ t; linarith [hz.1.1.1.2, ht.1, hxvq],
          by show t ≤ 2 * rIn; linarith [hz.1.1.2.2, ht.2]⟩ le_rfl ht.2
    have hsign1 : ∀ t ∈ Icc vq z.2, 0 ≤ partialV D r (z.1, t) := by
      intro t ht
      exact (hreg (z.1, t) ⟨hseg1 t ht, ⟨⟨hz.1.1.1.1, hz1ub⟩,
        ⟨by linarith [ht.1], by linarith [ht.2, hz.1.1.2.2]⟩⟩⟩).le
    have h1 : r (z.1, vq) ≤ r z := by
      have := outgoing_ge huniq hrC1 hz.1.1.2.1 hseg1 hsign1
      simpa using this
    have hseg2 : ∀ t ∈ Icc z.1 x.1, (t, vq) ∈ D := by
      intro t ht
      exact hpastD _ (hTvq t (hua0.trans (hz.1.1.1.1.trans ht.1)) ht.2) ht.2 hvq2.le (hvqne _)
    have h2 : r (x.1, vq) ≤ r (z.1, vq) :=
      BpTsc.incoming_le huniq hrC1 hz.1.1.1.2 hseg2
        (fun t ht => (hmon (t, vq) (hseg2 t ht)).le)
    linarith
  exact ⟨hsub, fun x hx => hreg x ⟨hsub hx, hx⟩⟩

end CriticalCollapse.Bp225
