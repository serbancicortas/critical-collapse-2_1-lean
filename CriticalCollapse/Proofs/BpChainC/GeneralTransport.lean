module

public import CriticalCollapse.Proofs.BpChainC.GeneralData
public import CriticalCollapse.Proofs.Bpx292.Transport

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology Geom Bpx292

/-- BP-RED(a), and L.330-331: agreement of the
radius on the vertex-removed triangle gives agreement of the classical
within-domain incoming derivatives, including on its upper edge. -/
theorem bpRed_partialU {pExp : ℕ} {Λ rIn vStar : ℝ} {φ₀ : ℝ → ℝ}
    {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev Ω2 r φ : ℝ × ℝ → ℝ}
    (hv : 0 < vStar) (hvr : vStar < 2 * rIn)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar})
    (hD₀ : IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (lam : ℝ) (hD : IsMaximalDevelopment 3 Λ rIn (phiLam pExp φ₀ vStar lam) D Ω2 r φ)
    (hT : D ∩ domainOfDependence (vStar / 2) =
      domainOfDependence (vStar / 2) \ {(vStar, vStar)})
    (hr : EqOn r r0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}))
    {p : ℝ × ℝ} (hp : p ∈ domainOfDependence (vStar / 2) \ {(vStar, vStar)}) :
    partialU D r p = partialU D₀ r0 p := by
  have hρ : 0 < vStar / 2 := by linarith
  have hρr : vStar / 2 ≤ rIn := by linarith
  have hdata : EqOn (phiLam pExp φ₀ vStar lam) φ₀ (Icc 0 (vStar / 2)) := by
    intro x hx
    simp [phiLam, Chi.profile_eq_zero_of_le pExp hx.2]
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


/-- BP-RED(a), and L.330-331: agreement of the
radius on the vertex-removed triangle gives agreement of the classical
within-domain outgoing derivatives, including on its upper edge. -/
theorem bpRed_partialV {pExp : ℕ} {Λ rIn vStar : ℝ} {φ₀ : ℝ → ℝ}
    {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev Ω2 r φ : ℝ × ℝ → ℝ}
    (hv : 0 < vStar) (hvr : vStar < 2 * rIn)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar})
    (hD₀ : IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (lam : ℝ) (hD : IsMaximalDevelopment 3 Λ rIn (phiLam pExp φ₀ vStar lam) D Ω2 r φ)
    (hT : D ∩ domainOfDependence (vStar / 2) =
      domainOfDependence (vStar / 2) \ {(vStar, vStar)})
    (hr : EqOn r r0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}))
    {p : ℝ × ℝ} (hp : p ∈ domainOfDependence (vStar / 2) \ {(vStar, vStar)}) :
    partialV D r p = partialV D₀ r0 p := by
  have hρ : 0 < vStar / 2 := by linarith
  have hρr : vStar / 2 ≤ rIn := by linarith
  have hdata : EqOn (phiLam pExp φ₀ vStar lam) φ₀ (Icc 0 (vStar / 2)) := by
    intro x hx
    simp [phiLam, Chi.profile_eq_zero_of_le pExp hx.2]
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
    partialV D r p = partialV (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) r p :=
      (Model2.partialV_subset hsub hQ hp hd).symm
    _ = partialV (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) r0 p :=
      Calc.partialV_congr hr hp
    _ = partialV D₀ r0 p := Model2.partialV_subset hsub0 hQ hp hd0

end CriticalCollapse.BpChainC.General
