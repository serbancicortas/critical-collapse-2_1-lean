module

public import CriticalCollapse.Proofs.Gt222.FirstSingularity
public import CriticalCollapse.Proofs.BpMon4.GT08
public import CriticalCollapse.Model.HasTrappedCircle
public import CriticalCollapse.Model.CenterEndpoint

@[expose] public section
namespace CriticalCollapse.Fs224
open Set

/-- Graph node GT-25, proof L.776 of: radius is nondecreasing on an
outgoing segment on which its within-domain outgoing derivative is nonnegative. -/
theorem radius_monoV {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ)
    {u a b : ℝ} (hab : a ≤ b) (hs : ∀ t ∈ Icc a b, (u,t) ∈ D)
    (hv : ∀ t ∈ Icc a b, 0 ≤ partialV D r (u,t)) : r (u,a) ≤ r (u,b) := by
  have sol := hd.2.2.2.2.2.1
  have hr : ContDiffOn ℝ 1 r D := sol.2.2.2.1.of_le (by
    have hk := sol.1; norm_cast; omega)
  have hf := Energy2.integral_partialV_segment sol.2.1 hr
    (fun t ht => hs t (by rwa [uIcc_of_le hab] at ht))
  have hi : 0 ≤ ∫ t in a..b, partialV D r (u,t) :=
    intervalIntegral.integral_nonneg hab hv
  rw [hf] at hi
  linarith

/-- Graph node GT-25, proof L.776 of: radius is nonincreasing on
incoming segments of a development, by GT-08(b). -/
theorem radius_antiU {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hd : IsDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    {v a b : ℝ} (hab : a ≤ b) (hs : ∀ t ∈ Icc a b, (t,v) ∈ D) :
    r (b,v) ≤ r (a,v) := by
  have sol := hd.2.2.2.2.2.1
  have hr : ContDiffOn ℝ 1 r D := sol.2.2.2.1.of_le (by
    have hk := sol.1; norm_cast; omega)
  have hf := Energy2.integral_partialU_segment sol.2.1 hr
    (fun t ht => hs t (by rwa [uIcc_of_le hab] at ht))
  have hi : 0 ≤ ∫ t in a..b, -partialU D r (t,v) := by
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    exact neg_nonneg.mpr (BpMon4.gt08_duRadiusNegative hd hΛ (hs t ht)).le
  rw [intervalIntegral.integral_neg, hf] at hi
  linarith

/-- Graph node GT-25(a): a first singularity whose
punctured past has nonnegative outgoing radius derivative lies on the centre.
Lambda is negative by the standing convention at L.56. -/
theorem gt25a {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment k Λ R φd D Ω r φ)
    (hΛ : Λ < 0) {p : ℝ × ℝ} (hp : Geom.IsFirstSingularPoint R D p)
    (hv : ∀ x ∈ Geom.pastBox R p \ {p}, 0 ≤ partialV D r x) : p ∈ centerLine := by
  have hd := hm.1
  have hpT := hp.1.1
  by_contra hn
  have hoff : p.1 < p.2 := lt_of_le_of_ne hpT.2.1 hn
  have hp0 : 0 < p.1 := by
    by_contra hc
    have he : p.1 = 0 := le_antisymm (le_of_not_gt hc) hpT.1
    exact hp.1.2 (hd.2.2.2.2.1 ⟨he, hpT.1.trans hpT.2.1, hpT.2.2⟩)
  let b := (p.1 + p.2) / 2
  have hpb : p.1 < b := by dsimp [b]; linarith
  have hbp : b < p.2 := by dsimp [b]; linarith
  have hbottom : ∀ t ∈ Icc 0 p.1, (t,b) ∈ Geom.pastBox R p \ {p} := by
    intro t ht
    refine ⟨⟨⟨ht.1, ht.2.trans hpb.le, hbp.le.trans hpT.2.2⟩, ht.2, hbp.le⟩, ?_⟩
    intro he
    have he' : (t,b) = p := he
    exact hbp.ne (congrArg Prod.snd he')
  have hcD := hp.2 (hbottom p.1 ⟨hpT.1, le_rfl⟩)
  have hcpos : 0 < r (p.1,b) := by
    have hrad := hd.2.2.2.2.2.2.1 _ hcD
    exact lt_of_le_of_ne hrad.1 (Ne.symm (fun hz => hpb.ne (hrad.2.mp hz)))
  obtain ⟨x, hx, hxr⟩ := Gt222.gt24_smallRadius hm hΛ hp hoff
    (q := (0,b)) hp0 hbp hcpos
  have hxP : x ∈ Geom.pastBox R p \ {p} :=
    ⟨⟨hx.1.2, hx.1.1.1.2, hx.1.1.2.2⟩, hx.2⟩
  have hseg : ∀ t ∈ Icc b x.2, (x.1,t) ∈ Geom.pastBox R p \ {p} := by
    intro t ht
    refine ⟨⟨⟨hx.1.2.1, hx.1.1.1.2.trans hpb.le |>.trans ht.1,
      ht.2.trans hx.1.2.2.2⟩, hx.1.1.1.2, ht.2.trans hx.1.1.2.2⟩, ?_⟩
    intro he
    have he' : (x.1,t) = p := he
    apply hxP.2
    change x = p
    apply Prod.ext
    · simpa only using congrArg Prod.fst he'
    · have hh := congrArg Prod.snd he'
      exact le_antisymm hx.1.1.2.2 (hh ▸ ht.2)
  have h1 := radius_monoV hd hx.1.1.2.1 (fun t ht => hp.2 (hseg t ht))
    (fun t ht => hv _ (hseg t ht))
  have h2 := radius_antiU hd hΛ hx.1.1.1.2
    (fun t ht => hp.2 (hbottom t ⟨hx.1.2.1.trans ht.1, ht.2⟩))
  have heq : (x.1,x.2) = x := Prod.eta x
  rw [heq] at h1
  linarith

end CriticalCollapse.Fs224
