module

public import CriticalCollapse.Proofs.Geom.FirstSingular
public import CriticalCollapse.Model.CenterEndpoint

@[expose] public section
namespace CriticalCollapse.Fs224
open Set

/-- Graph nodes GT-25(b), GT-26(c): a missing centre
point with all earlier nonnegative centre times regular is the unique centre endpoint. -/
theorem endpoint_of_centreCut {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) {t : ℝ}
    (htT : (t,t) ∈ domainOfDependence R) (htD : (t,t) ∉ D)
    (hdiag : ∀ s, 0 ≤ s → s < t → (s,s) ∈ D) : centerEndpoint D = {(t,t)} := by
  have ht0 : 0 < t := by
    rcases htT.1.eq_or_lt with he | he
    · exact False.elim (htD (hd.2.2.2.2.1 ⟨he.symm, htT.1, htT.2.2⟩))
    · exact he
  have hpcl : (t,t) ∈ closure (D ∩ centerLine) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let s := max 0 (t - ε / 2)
    have hs0 : 0 ≤ s := le_max_left _ _
    have hst : s < t := max_lt ht0 (by linarith)
    have hsd : t - ε / 2 ≤ s := le_max_right _ _
    refine ⟨(s,s), ⟨hdiag s hs0 hst, rfl⟩, ?_⟩
    rw [dist_comm]
    simp only [Prod.dist_eq, Real.dist_eq, max_self]
    rw [abs_of_nonpos (by linarith : s - t ≤ 0)]
    linarith
  have hupper : D ∩ centerLine ⊆ {x : ℝ × ℝ | x.1 ≤ t} := by
    rintro x ⟨hx, hxc⟩
    by_contra hn
    have htx : t ≤ x.1 := (lt_of_not_ge hn).le
    exact htD (hd.2.2.2.1 x hx (t,t) htT htx (hxc ▸ htx))
  have hclupper : closure (D ∩ centerLine) ⊆ {x : ℝ × ℝ | x.1 ≤ t} :=
    closure_minimal hupper (isClosed_le continuous_fst continuous_const)
  have hcldiag : closure (D ∩ centerLine) ⊆ centerLine :=
    closure_minimal (fun _ hx => hx.2) (isClosed_eq continuous_fst continuous_snd)
  have hclT : closure (D ∩ centerLine) ⊆ domainOfDependence R :=
    closure_minimal (fun _ hx => hd.2.1 hx.1) (Geom.isClosed_domainOfDependence R)
  ext x
  constructor
  · intro hx
    have hxt : x.1 ≤ t := hclupper hx.1
    have hxd := hcldiag hx.1
    have hxe : x.1 = t := by
      rcases lt_or_eq_of_le hxt with hh | hh
      · exact False.elim (hx.2 ⟨by
          have he : x = (x.1,x.1) := Prod.ext rfl hxd.symm
          rw [he]
          exact hdiag x.1 (hclT hx.1).1 hh, hxd⟩)
      · exact hh
    exact Prod.ext hxe (hxd ▸ hxe)
  · intro hx
    have he : x = (t,t) := hx
    rw [he]
    exact ⟨hpcl, fun hh => htD hh.1⟩

/-- Graph nodes GT-25(b), GT-26(c): a centre
first singularity determines the unique centre endpoint. -/
theorem endpoint_of_firstSingular {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) {t : ℝ}
    (hp : Geom.IsFirstSingularPoint R D (t,t)) : centerEndpoint D = {(t,t)} := by
  apply endpoint_of_centreCut hd hp.1.1 hp.1.2
  intro s hs hst
  apply hp.2
  refine ⟨⟨⟨hs, le_rfl, hst.le.trans hp.1.1.2.2⟩, hst.le, hst.le⟩, ?_⟩
  intro he
  exact hst.ne (congrArg Prod.fst he)

/-- Graph node GT-26(b): a development is the whole
triangle if and only if it contains every centre point of that triangle. -/
theorem gt26_full_iff_centre {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment k Λ R φd D Ω r φ) :
    D = domainOfDependence R ↔ centerLine ∩ domainOfDependence R ⊆ D := by
  constructor
  · intro he x hx
    exact he ▸ hx.2
  · intro hc
    apply Subset.antisymm hd.2.1
    intro x hx
    have hdiag : (x.2,x.2) ∈ D := hc ⟨rfl, by
      exact ⟨hx.1.trans hx.2.1, le_rfl, hx.2.2⟩⟩
    exact hd.2.2.2.1 _ hdiag x hx hx.2.1 le_rfl

end CriticalCollapse.Fs224
