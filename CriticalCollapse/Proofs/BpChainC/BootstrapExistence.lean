module

public import CriticalCollapse.Proofs.Gt222.FirstSingularity
public import CriticalCollapse.Proofs.Geom.FirstSingular
public import CriticalCollapse.Proofs.BpChainC.BootstrapCompactness

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology Geom

/-- BP-PERT#openness-closedness-existence,:
a uniform positive radius excludes every missing point of the limiting
rectangle. This proves the PDE existence step from the landed first-singular
point and GT-24 theorems in the original development coordinates. -/
theorem bpPert_limiting_rectangle_exists {k : ℕ} {Λ R a b c d rho : ℝ}
    {datum : ℝ → ℝ} {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment k Λ R datum D O r phi) (hΛ : Λ < 0)
    (hab : a ≤ b) (hsep : b < c) (hcd : c ≤ d) (hrho : 0 < rho)
    (hrectT : Icc a b ×ˢ Icc c d ⊆ domainOfDependence R)
    (hleft : (a,d) ∈ D) (hbottom : ∀ u ∈ Icc a b, (u,c) ∈ D)
    (hlower : ∀ q ∈ D ∩ (Icc a b ×ˢ Icc c d), rho ≤ r q) :
    Icc a b ×ˢ Icc c d ⊆ D := by
  intro y hy
  by_contra hyD
  obtain ⟨-, -, ⟨x,hx⟩,hall⟩ := bpFsp_firstSingularPoint hm.1 ⟨hrectT hy,hyD⟩
  obtain ⟨hfs,hxu,hxv⟩ := hall x hx
  have hxT := hfs.1.1
  have hxD := hfs.1.2
  have hax : a < x.1 := by
    by_contra hn
    exact hxD (hm.1.2.2.2.1 (a,d) hleft x hxT (not_lt.mp hn) (hxv.trans hy.2.2))
  have hxb : x.1 ≤ b := hxu.trans hy.1.2
  have hcx : c < x.2 := by
    by_contra hn
    exact hxD (hm.1.2.2.2.1 (x.1,c) (hbottom x.1 ⟨hax.le,hxb⟩)
      x hxT le_rfl (not_lt.mp hn))
  have hoff : x.1 < x.2 := hxb.trans_lt (hsep.trans hcx)
  obtain ⟨z,hz,hzr⟩ := Gt222.gt24_smallRadius hm hΛ hfs hoff (q := (a,c)) hax hcx hrho
  have hzD : z ∈ D := hfs.2 ⟨⟨hz.1.2,hz.1.1.1.2,hz.1.1.2.2⟩,hz.2⟩
  have hzrect : z ∈ Icc a b ×ˢ Icc c d :=
    ⟨⟨hz.1.1.1.1,hz.1.1.1.2.trans hxb⟩,
      hz.1.1.2.1,hz.1.1.2.2.trans (hxv.trans hy.2.2)⟩
  exact (not_lt_of_ge (hlower z ⟨hzD,hzrect⟩)) hzr

/-- BP-PERT#openness-closedness-existence, L.653-654: a continuous
bound on the half-open height interval passes to its upper edge. Only
continuity within the closed interval is required. -/
theorem bpPert_closed_height_lower {c d rho : ℝ} {f : ℝ → ℝ}
    (hcd : c < d) (hf : ContinuousOn f (Icc c d))
    (hlower : ∀ t ∈ Ico c d, rho ≤ f t) : rho ≤ f d := by
  have hcl : closure (Ico c d) = Icc c d := closure_Ico hcd.ne
  apply le_on_closure hlower continuousOn_const
    (by simpa only [hcl] using hf)
    (by rw [hcl]; exact ⟨hcd.le,le_rfl⟩)

/-- BP-PERT#openness-closedness-existence, L.651-654: the radius
lower bound on the half-open union suffices for limiting-rectangle existence.
The lower bound at already existing top-edge points is proved by continuity. -/
theorem bpPert_limiting_rectangle_of_half_open {k : ℕ} {Λ R a b c d rho : ℝ}
    {datum : ℝ → ℝ} {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment k Λ R datum D O r phi) (hΛ : Λ < 0)
    (hab : a ≤ b) (hsep : b < c) (hcd : c < d) (hrho : 0 < rho)
    (hrectT : Icc a b ×ˢ Icc c d ⊆ domainOfDependence R)
    (hleft : (a,d) ∈ D)
    (hhalf : Icc a b ×ˢ Ico c d ⊆ D)
    (hlower : ∀ q ∈ Icc a b ×ˢ Ico c d, rho ≤ r q) :
    Icc a b ×ˢ Icc c d ⊆ D := by
  apply bpPert_limiting_rectangle_exists hm hΛ hab hsep hcd.le hrho hrectT hleft
    (fun u hu => hhalf ⟨hu,le_rfl,hcd⟩)
  intro q hq
  have hline : ∀ t ∈ Icc c q.2, (q.1,t) ∈ D := by
    intro t ht
    exact hm.1.2.2.2.1 q hq.1 (q.1,t)
      (hrectT ⟨hq.2.1,ht.1,ht.2.trans hq.2.2.2⟩) le_rfl ht.2
  by_cases ht : q.2 < d
  · exact hlower q ⟨hq.2.1,hq.2.2.1,ht⟩
  · have heq : q.2 = d := le_antisymm hq.2.2.2 (not_lt.mp ht)
    have hc : ContinuousOn (fun t => r (q.1,t)) (Icc c d) :=
      hm.1.2.2.2.2.2.1.2.2.2.1.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => hline t (by simpa only [heq] using ht))
    have hh := bpPert_closed_height_lower hcd hc (fun t ht => hlower (q.1,t) ⟨hq.2.1,ht⟩)
    change rho ≤ r (q.1,q.2)
    rw [heq]
    exact hh

end CriticalCollapse.BpChainC
