module

public import CriticalCollapse.Proofs.Bpx292.Application
public import CriticalCollapse.Proofs.Bpx292.Cone

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology Geom

/-- BP-RED(a), and L.330-331: agreement of the
radius on the vertex-removed triangle gives agreement of the classical
within-domain incoming derivatives, including on its upper edge. -/
theorem bpRed_partialU {Λ rIn vStar : ℝ} {φ₀ : ℝ → ℝ}
    {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev Ω2 r φ : ℝ × ℝ → ℝ}
    (hv : 0 < vStar) (hvr : vStar < 2 * rIn)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar})
    (hD₀ : IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (lam : ℝ) (hD : IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ)
    (hT : D ∩ domainOfDependence (vStar / 2) =
      domainOfDependence (vStar / 2) \ {(vStar, vStar)})
    (hr : EqOn r r0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}))
    {p : ℝ × ℝ} (hp : p ∈ domainOfDependence (vStar / 2) \ {(vStar, vStar)}) :
    partialU D r p = partialU D₀ r0 p := by
  have hρ : 0 < vStar / 2 := by linarith
  have hρr : vStar / 2 ≤ rIn := by linarith
  have hdata : EqOn (phiLam φ₀ vStar lam) φ₀ (Icc 0 (vStar / 2)) := by
    intro x hx
    simp [phiLam, Chi.profile_eq_zero_of_le 5 hx.2]
  have hrest := GtCore148.gt19_restrict hD.1 hρ hρr hdata
  rw [hT] at hrest
  have hsub : domainOfDependence (vStar / 2) \ {(vStar, vStar)} ⊆ D := by
    intro q hq
    exact (hT.symm ▸ hq : q ∈ D ∩ domainOfDependence (vStar / 2)).1
  have hsub0 : domainOfDependence (vStar / 2) \ {(vStar, vStar)} ⊆ D₀ := by
    intro q hq
    rw [hD₀Dom]
    have hqv : q.2 ≤ vStar := by have := hq.1.2.2; linarith
    have hqu : q.1 < vStar := by
      by_contra hn
      exact hq.2 (Prod.ext (by linarith [hq.1.2.1]) (by linarith [hq.1.2.1]))
    exact ⟨⟨hq.1.1, hq.1.2.1, hqv.trans hvr.le⟩, hqu⟩
  have hQ := hrest.2.2.2.2.2.1.2.1
  have hd := hD.1.2.2.2.2.2.1.2.2.2.1.differentiableOn (by norm_num) p (hsub hp)
  have hd0 := hD₀.1.2.2.2.2.2.1.2.2.2.1.differentiableOn (by norm_num) p (hsub0 hp)
  calc
    partialU D r p = partialU (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) r p :=
      (Model2.partialU_subset hsub hQ hp hd).symm
    _ = partialU (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) r0 p :=
      Calc.partialU_congr hr hp
    _ = partialU D₀ r0 p := Model2.partialU_subset hsub0 hQ hp hd0


/-- BP-CONE#m-limit-one, algebraic estimate:
the absolute mass deviation has the source bound in model coordinates. -/
theorem bpCone_massBound {Λ R : ℝ} (hΛ : Λ < 0) {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 3 Λ R φd D Ω2 r φ) {p : ℝ × ℝ} (hp : p ∈ D)
    (hdv : 0 < partialV D r p) :
    |hawkingMass Λ D Ω2 r p - 1| ≤
      4 * (Ω2 p)⁻¹ * |partialU D r p| * partialV D r p + (-Λ) * (r p)^2 := by
  have hΩ : 0 < (Ω2 p)⁻¹ := inv_pos.mpr (hd.2.2.2.2.2.1.2.2.2.2.2.1 p hp)
  have he : hawkingMass Λ D Ω2 r p - 1 =
      4 * (Ω2 p)⁻¹ * partialU D r p * partialV D r p + (-Λ) * (r p)^2 := by
    unfold hawkingMass
    ring
  rw [he]
  calc
    |_ + _| ≤ |4 * (Ω2 p)⁻¹ * partialU D r p * partialV D r p| + |(-Λ) * (r p)^2| :=
      abs_add_le _ _
    _ = _ := by
      simp only [abs_mul, abs_of_pos hΩ, abs_of_pos hdv,
        abs_of_nonneg (neg_nonneg.mpr hΛ.le), abs_of_nonneg (sq_nonneg (r p))]
      norm_num

/-- BP-CONE, transport from the common
background cone to any maximal member. Only the abstract background inputs
of the pending FrzBP root are used; both null derivatives and the mass are
transported with within-domain calculus. -/
theorem bpCone_reduced {Λ rIn vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * rIn)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hD₀Dom : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar})
    (hD₀ : IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (hnotrap : ∀ p ∈ D₀, 0 < partialV D₀ r0 p)
    (hblow : Tendsto (fun s => φ0Dev (s, s)) (𝓝[<] vStar) atTop)
    (hmass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u, vStar)) (𝓝[<] vStar) (𝓝 1))
    (lam : ℝ) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ rIn (phiLam φ₀ vStar lam) D Ω2 r φ) :
    ((∀ u ∈ Ico 0 vStar, 0 < r (u, vStar) ∧ r (u, vStar) ≤ (vStar - u) / 2) ∧
      Tendsto (fun u => r (u, vStar)) (𝓝[<] vStar) (𝓝 0)) ∧
    (∀ u ∈ Ico 0 vStar, partialU D r (u, vStar) < 0 ∧ 0 < partialV D r (u, vStar)) ∧
    (∀ u ∈ Ico 0 vStar, 1 ≤ hawkingMass Λ D Ω2 r (u, vStar)) ∧
    (∀ u ∈ Ico 0 vStar, hawkingMass Λ D Ω2 r (u, vStar) < 1 + (-Λ) * r (u, vStar)^2) := by
  have hline0 : ∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D₀ := by
    intro u hu
    rw [hD₀Dom]
    exact ⟨⟨hu.1, hu.2.le, hvStar.2.le⟩, hu.2⟩
  have hbg := bpCone_of_inputs hD₀.1 hΛ hvStar.1 hline0 hnotrap
    ⟨fun u hu => bpCone_massBound hΛ hD₀.1 (hline0 u hu) (hnotrap _ (hline0 u hu)), hmass⟩
  obtain ⟨⟨hT, hΩ, hr, -⟩, -, -, hline⟩ :=
    bpRed_background hΛ hvStar ⟨hD₀Dom, hD₀⟩ hblow lam hm
  have hpE : ∀ u ∈ Ico 0 vStar,
      (u, vStar) ∈ domainOfDependence (vStar / 2) \ {(vStar, vStar)} := by
    intro u hu
    exact ⟨⟨hu.1, hu.2.le, by linarith⟩, fun he => hu.2.ne (congrArg Prod.fst he)⟩
  have huEq : ∀ u ∈ Ico 0 vStar, partialU D r (u, vStar) = partialU D₀ r0 (u, vStar) :=
    fun u hu => bpRed_partialU hvStar.1 hvStar.2 hD₀Dom hD₀ lam hm hT hr (hpE u hu)
  have hvEq : ∀ u ∈ Ico 0 vStar, partialV D r (u, vStar) = partialV D₀ r0 (u, vStar) :=
    fun u hu => bpRed_partialV hvStar.1 hvStar.2 hD₀Dom hD₀ lam hm hT hr (hpE u hu)
  have hmEq : ∀ u ∈ Ico 0 vStar,
      hawkingMass Λ D Ω2 r (u, vStar) = hawkingMass Λ D₀ Ω0 r0 (u, vStar) := by
    intro u hu
    simp only [hawkingMass, hΩ (hpE u hu), hr (hpE u hu), huEq u hu, hvEq u hu]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro u hu
    rw [hr (hpE u hu)]
    exact hbg.1.1 u hu
  · apply hbg.1.2.congr'
    filter_upwards [Ioo_mem_nhdsLT hvStar.1] with u hu
    exact (hr (hpE u ⟨hu.1.le, hu.2⟩)).symm
  · intro u hu
    rw [huEq u hu, hvEq u hu]
    exact hbg.2.1 u hu
  · intro u hu
    rw [hmEq u hu]
    exact hbg.2.2.1 u hu
  · intro u hu
    rw [hmEq u hu, hr (hpE u hu)]
    exact hbg.2.2.2 u hu

end CriticalCollapse.Bpx292
