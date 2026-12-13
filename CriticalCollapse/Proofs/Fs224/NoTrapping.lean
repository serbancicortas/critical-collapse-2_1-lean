module

public import CriticalCollapse.Proofs.Fs224.FirstSingularity
public import CriticalCollapse.Proofs.Fs224.Endpoint

@[expose] public section
namespace CriticalCollapse.Fs224
open Set

/-- Graph node GT-25(b): in a proper maximal
 development without a trapped circle the centre endpoint exists and is the unique
minimizer of the coordinate sum on the missing triangle. -/
theorem gt25b {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment k Λ R φd D Ω r φ)
    (hΛ : Λ < 0) (hne : D ≠ domainOfDependence R) (hntrap : ¬ HasTrappedCircle D r) :
    ∃ p, centerEndpoint D = {p} ∧
      p ∈ domainOfDependence R \ D ∧
      (∀ x ∈ domainOfDependence R \ D, p.1 + p.2 ≤ x.1 + x.2) ∧
      (∀ x ∈ domainOfDependence R \ D, x.1 + x.2 = p.1 + p.2 → x = p) := by
  classical
  have hd := hm.1
  obtain ⟨U, hU, hDU⟩ := hd.2.2.1
  have hK : IsCompact (domainOfDependence R \ D) := by
    have he : domainOfDependence R \ D = domainOfDependence R ∩ Uᶜ := by
      ext x
      simp only [hDU, mem_sdiff, mem_inter_iff, mem_compl_iff]
      tauto
    rw [he]
    exact (Geom.isCompact_domainOfDependence R).inter_right hU.isClosed_compl
  have hKne : (domainOfDependence R \ D).Nonempty := by
    by_contra hn
    apply hne
    exact Subset.antisymm hd.2.1 (by simpa only [not_nonempty_iff_eq_empty,
      sdiff_eq_empty] using hn)
  obtain ⟨p, hpK, hpmin⟩ := hK.exists_isMinOn hKne
    (continuous_fst.add continuous_snd).continuousOn
  have hfirst : ∀ x ∈ domainOfDependence R \ D,
      (∀ y ∈ domainOfDependence R \ D, x.1 + x.2 ≤ y.1 + y.2) →
      Geom.IsFirstSingularPoint R D x := by
    intro x hx hmin
    refine ⟨hx, ?_⟩
    rintro y ⟨⟨hyT, hy1, hy2⟩, hyx⟩
    by_contra hyD
    have hh := hmin y ⟨hyT, hyD⟩
    apply hyx
    change y = x
    apply Prod.ext <;> linarith
  have hdiag : ∀ x ∈ domainOfDependence R \ D,
      (∀ y ∈ domainOfDependence R \ D, x.1 + x.2 ≤ y.1 + y.2) → x.1 = x.2 := by
    intro x hx hmin
    have hxf := hfirst x hx hmin
    apply gt25a hm hΛ hxf
    intro y hy
    exact le_of_not_gt (fun hh => hntrap ⟨y, hxf.2 hy, hh⟩)
  have hpd := hdiag p hpK hpmin
  have hpe : p = (p.1,p.1) := Prod.ext rfl hpd.symm
  have hb := endpoint_of_firstSingular hd (hpe ▸ hfirst p hpK hpmin)
  refine ⟨p, ?_, hpK, hpmin, ?_⟩
  · simpa only [← hpe] using hb
  · intro x hx he
    have hxm : ∀ y ∈ domainOfDependence R \ D, x.1 + x.2 ≤ y.1 + y.2 := by
      intro y hy
      rw [he]
      exact hpmin hy
    have hxd := hdiag x hx hxm
    apply Prod.ext <;> linarith

/-- Graph node GT-25: both the centre location
of first singularities with nonnegative expansion on their past, and the unique
coordinate-sum minimizer when there are no trapped circles. -/
theorem gt25 {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hm : IsMaximalDevelopment k Λ R φd D Ω r φ)
    (hΛ : Λ < 0) :
    (∀ p, Geom.IsFirstSingularPoint R D p →
      (∀ x ∈ Geom.pastBox R p \ {p}, 0 ≤ partialV D r x) → p ∈ centerLine) ∧
    (D ≠ domainOfDependence R → ¬ HasTrappedCircle D r →
      ∃ p, centerEndpoint D = {p} ∧ p ∈ domainOfDependence R \ D ∧
        (∀ x ∈ domainOfDependence R \ D, p.1 + p.2 ≤ x.1 + x.2) ∧
        (∀ x ∈ domainOfDependence R \ D, x.1 + x.2 = p.1 + p.2 → x = p)) :=
  ⟨fun _ hp hv => gt25a hm hΛ hp hv, fun hn ht => gt25b hm hΛ hn ht⟩

end CriticalCollapse.Fs224
