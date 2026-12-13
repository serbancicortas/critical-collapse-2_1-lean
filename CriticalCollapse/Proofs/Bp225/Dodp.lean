module

public import CriticalCollapse.Proofs.Bp225.Glue
public import CriticalCollapse.Proofs.GtCore148.GT19
public import CriticalCollapse.Proofs.Gt222.FirstSingularity
public import CriticalCollapse.Proofs.Geom.FirstSingular

@[expose] public section
namespace CriticalCollapse.Bp225
open Set Geom

/-- GT-19, domain-of-dependence form, unpacked: if the data agree on
`[0,ρ]`, the fields of two developments agree on `D ∩ E ∩ {v ≤ 2ρ}`. -/
theorem dodp_fields_agree {k : ℕ} {Λ rIn ρ : ℝ} {φd ψd : ℝ → ℝ}
    {D E : Set (ℝ × ℝ)} {ΩD rD φD ΩE rE φE : ℝ × ℝ → ℝ}
    (hdata : EqOn φd ψd (Icc 0 ρ))
    (hD : IsDevelopment k Λ rIn φd D ΩD rD φD) (hE : IsDevelopment k Λ rIn ψd E ΩE rE φE)
    {p : ℝ × ℝ} (hp : p ∈ D ∩ E) (h2 : p.2 ≤ 2 * ρ) :
    rD p = rE p ∧ ΩD p = ΩE p ∧ φD p = φE p := by
  have h := ((GtCore148.gt19 hD).2 ψd ρ hE hdata) (show p ∈ D ∩ E ∩ {p | p.2 ≤ 2 * ρ} from ⟨hp, h2⟩)
  simp only [GtMisc.fieldTuple, Prod.mk.injEq] at h
  exact h

/-- One inclusion of BP-DOD': every point `x ≠ (2ρ,2ρ)` of `D ∩ T_ρ`
lies in `E`. Steps 1-3 of the source proof: first singular point `y ≤ x` of `E` (BP-FSP), then
`u_y < v_y` is excluded by GT-24 and `u_y = v_y` by maximality of `E`. -/
theorem dodp_subset {Λ rIn ρ : ℝ} (hΛ : Λ < 0) {φd ψd : ℝ → ℝ}
    {D E : Set (ℝ × ℝ)} {ΩD rD φD ΩE rE φE : ℝ × ℝ → ℝ}
    (hdata : EqOn φd ψd (Icc 0 ρ))
    (hD : IsMaximalDevelopment 3 Λ rIn φd D ΩD rD φD)
    (hE : IsMaximalDevelopment 3 Λ rIn ψd E ΩE rE φE)
    {x : ℝ × ℝ} (hxD : x ∈ D) (hxρ : x ∈ domainOfDependence ρ) (hxv : x ≠ (2 * ρ, 2 * ρ)) :
    x ∈ E := by
  by_contra hxE
  have hxT : x ∈ domainOfDependence rIn := hD.1.2.1 hxD
  obtain ⟨-, -, ⟨y, hy⟩, hall⟩ := bpFsp_firstSingularPoint hE.1 (y := x) ⟨hxT, hxE⟩
  obtain ⟨hfs, hyu, hyv⟩ := hall y hy
  have yT := hfs.1.1
  have yE : y ∉ E := hfs.1.2
  have hyD : y ∈ D := hD.1.2.2.2.1 x hxD y yT hyu hyv
  have hy2 : y.2 ≤ 2 * ρ := hyv.trans hxρ.2.2
  have hyvert : y ≠ (2 * ρ, 2 * ρ) := by
    intro h
    apply hxv
    have h1 : y.1 = 2 * ρ := congrArg Prod.fst h
    have h2 : 2 * ρ ≤ x.1 := by linarith
    exact Prod.ext (le_antisymm (hxρ.2.1.trans hxρ.2.2) h2)
      (le_antisymm hxρ.2.2 (h2.trans hxρ.2.1))
  have hy1 : 0 < y.1 := by
    rcases lt_or_eq_of_le yT.1 with h | h
    · exact h
    · exfalso; apply yE
      exact hE.1.2.2.2.2.1 ⟨h.symm, yT.1.trans yT.2.1, yT.2.2⟩
  have hpastD : ∀ z ∈ pastBox rIn y, z ∈ D :=
    fun z hz => hD.1.2.2.2.1 y hyD z hz.1 hz.2.1 hz.2.2
  have hfield := fun {p : ℝ × ℝ} (hp : p ∈ D ∩ E) (h2 : p.2 ≤ 2 * ρ) =>
    dodp_fields_agree hdata hD.1 hE.1 hp h2
  have hag : ∀ z ∈ pastBox rIn y \ {y}, rD z = rE z := by
    intro z hz
    exact (hfield ⟨hpastD z hz.1, hfs.2 hz⟩ (hz.1.2.2.trans hy2)).1
  rcases lt_or_eq_of_le yT.2.1 with hlt | heq
  · -- Case `u_y < v_y`: GT-24 for `E` against the positive minimum of `r_D` on a rectangle.
    obtain ⟨U, hU, hDU⟩ := hD.1.2.2.1
    have hyU : y ∈ U := (hDU ▸ hyD : y ∈ U ∩ domainOfDependence rIn).1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hyU
    obtain ⟨uq, huq0, huq1, huqε⟩ : ∃ uq : ℝ, 0 < uq ∧ uq < y.1 ∧ y.1 - ε / 2 ≤ uq :=
      ⟨max (y.1 / 2) (y.1 - ε / 2), lt_of_lt_of_le (by linarith) (le_max_left _ _),
        max_lt (by linarith) (by linarith), le_max_right _ _⟩
    obtain ⟨vq, hvq1, hvq2, hvqε⟩ : ∃ vq : ℝ, y.1 < vq ∧ vq < y.2 ∧ y.2 - ε / 2 ≤ vq :=
      ⟨max ((y.1 + y.2) / 2) (y.2 - ε / 2), lt_of_lt_of_le (by linarith) (le_max_left _ _),
        max_lt (by linarith) (by linarith), le_max_right _ _⟩
    have hRT : Icc uq y.1 ×ˢ Icc vq y.2 ⊆ domainOfDependence rIn := fun z hz =>
      ⟨huq0.le.trans hz.1.1, (hz.1.2.trans hvq1.le).trans hz.2.1, hz.2.2.trans yT.2.2⟩
    have hRball : Icc uq y.1 ×ˢ Icc vq y.2 ⊆ Metric.ball y ε := by
      intro z hz
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_lt ?_ ?_
      · rw [abs_lt]; constructor <;> linarith [hz.1.1, hz.1.2]
      · rw [abs_lt]; constructor <;> linarith [hz.2.1, hz.2.2]
    have hRD : Icc uq y.1 ×ˢ Icc vq y.2 ⊆ D := fun z hz => by
      rw [hDU]; exact ⟨hball (hRball hz), hRT hz⟩
    have hcont : ContinuousOn rD (Icc uq y.1 ×ˢ Icc vq y.2) :=
      (hD.1.2.2.2.2.2.1.2.2.2.1.continuousOn).mono hRD
    have hRc : IsCompact (Icc uq y.1 ×ˢ Icc vq y.2) := isCompact_Icc.prod isCompact_Icc
    have hne : (Icc uq y.1 ×ˢ Icc vq y.2).Nonempty :=
      ⟨y, ⟨huq1.le, le_rfl⟩, ⟨hvq2.le, le_rfl⟩⟩
    obtain ⟨z0, hz0R, hz0⟩ := hRc.exists_isMinOn hne hcont
    have hz0pos : 0 < rD z0 := by
      have hreg := hD.1.2.2.2.2.2.2.1 z0 (hRD hz0R)
      rcases lt_or_eq_of_le hreg.1 with h | h
      · exact h
      · exfalso
        have hc : z0 ∈ centerLine := hreg.2.mp h.symm
        have h' : z0.1 = z0.2 := hc
        linarith [hz0R.1.2, hz0R.2.1]
    obtain ⟨z, hz, hzlt⟩ := Gt222.gt24_smallRadius hE hΛ hfs hlt (q := (uq, vq))
      huq1 hvq2 hz0pos
    have hzpast : z ∈ pastBox rIn y \ {y} := ⟨⟨hz.1.2, hz.1.1.1.2, hz.1.1.2.2⟩, hz.2⟩
    have h1 := hag z hzpast
    have h2 := isMinOn_iff.mp hz0 z hz.1.1
    linarith
  · -- Case `y = (s,s)`, `s < 2ρ`: extend `E` by a `v`-strip of `D`, contradicting maximality.
    have hs : y.2 < 2 * ρ := lt_of_le_of_ne hy2 (fun h => hyvert (Prod.ext (heq.trans h) h))
    have hagree : ∀ p ∈ E ∩ D, p.2 < (y.2 + 2 * ρ) / 2 →
        ΩE p = ΩD p ∧ rE p = rD p ∧ φE p = φD p := by
      intro p hp ht
      have h := hfield ⟨hp.2, hp.1⟩ (by linarith)
      exact ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩
    obtain ⟨Ω', r', φ', hdev, e1, e2, e3, -, -, -⟩ :=
      isDevelopment_extend_strip hE.1 hD.1 ((y.2 + 2 * ρ) / 2) hagree
    have hEq := hE.2 _ Ω' r' φ' hdev subset_union_left e1.symm e2.symm e3.symm
    have hmem : y ∈ E ∪ (D ∩ {p : ℝ × ℝ | p.2 < (y.2 + 2 * ρ) / 2}) :=
      Or.inr ⟨hyD, show y.2 < (y.2 + 2 * ρ) / 2 by linarith⟩
    rw [hEq] at hmem
    exact yE hmem

/-- Graph node BP-DODp: let `0 < ρ ≤ r_in`, let the data agree on
`[0,ρ]` (`φ_d = ψ_d`), and let `D`, `E` be maximal `C^3` developments of `φ_d`, `ψ_d`. Then
`(D ∩ T_ρ) \ {(2ρ,2ρ)} = (E ∩ T_ρ) \ {(2ρ,2ρ)}` and the fields agree there. Here
`T_ρ = domainOfDependence ρ = {0 ≤ u ≤ v ≤ 2ρ}`. The standing hypothesis `Λ < 0` of the section
 is the hypothesis of GT-24 and is the only
addition to the node's source hypotheses. -/
theorem bpDodp_vertexRemoved {Λ rIn ρ : ℝ} (hΛ : Λ < 0) {φd ψd : ℝ → ℝ}
    {D E : Set (ℝ × ℝ)} {ΩD rD φD ΩE rE φE : ℝ × ℝ → ℝ}
    (_hρ : 0 < ρ) (_hρr : ρ ≤ rIn) (hdata : EqOn φd ψd (Icc 0 ρ))
    (hD : IsMaximalDevelopment 3 Λ rIn φd D ΩD rD φD)
    (hE : IsMaximalDevelopment 3 Λ rIn ψd E ΩE rE φE) :
    (D ∩ domainOfDependence ρ) \ {(2 * ρ, 2 * ρ)} = (E ∩ domainOfDependence ρ) \ {(2 * ρ, 2 * ρ)} ∧
    EqOn ΩD ΩE ((D ∩ domainOfDependence ρ) \ {(2 * ρ, 2 * ρ)}) ∧
    EqOn rD rE ((D ∩ domainOfDependence ρ) \ {(2 * ρ, 2 * ρ)}) ∧
    EqOn φD φE ((D ∩ domainOfDependence ρ) \ {(2 * ρ, 2 * ρ)}) := by
  have hset : (D ∩ domainOfDependence ρ) \ {(2 * ρ, 2 * ρ)} =
      (E ∩ domainOfDependence ρ) \ {(2 * ρ, 2 * ρ)} := by
    ext x
    constructor
    · rintro ⟨⟨hxD, hxρ⟩, hxv⟩
      exact ⟨⟨dodp_subset hΛ hdata hD hE hxD hxρ hxv, hxρ⟩, hxv⟩
    · rintro ⟨⟨hxE, hxρ⟩, hxv⟩
      exact ⟨⟨dodp_subset hΛ (fun a ha => (hdata ha).symm) hE hD hxE hxρ hxv, hxρ⟩, hxv⟩
  have hf : ∀ x ∈ (D ∩ domainOfDependence ρ) \ {(2 * ρ, 2 * ρ)},
      rD x = rE x ∧ ΩD x = ΩE x ∧ φD x = φE x := by
    intro x hx
    have hxE : x ∈ E := (hset ▸ hx : x ∈ (E ∩ domainOfDependence ρ) \ {(2 * ρ, 2 * ρ)}).1.1
    exact dodp_fields_agree hdata hD.1 hE.1 ⟨hx.1.1, hxE⟩ hx.1.2.2.2
  exact ⟨hset, fun x hx => (hf x hx).2.1, fun x hx => (hf x hx).1, fun x hx => (hf x hx).2.2⟩

end CriticalCollapse.Bp225
