module

public import CriticalCollapse.Proofs.CovRootB.Cutoffs
public import CriticalCollapse.Proofs.CovRootB.Parametrization
public import CriticalCollapse.Model.IsMaximalDevelopment
public import CriticalCollapse.Model.SingularBoundary
public import CriticalCollapse.Proofs.Geom.FirstSingular

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set

/-- Graph node COV-CUT0 (COVERING L.232–238): the full common zero cutoff.
B0-MAIN is applied at this cutoff, while the strict gaps, two-sided data
regularity, nontrivial outgoing segment and b_Gamma != o are derived. -/
theorem covCut0_of_inputs {Λ u Vgamma Vflat V0 kappa c : ℝ} {r : ℝ → ℝ}
    {phiZero : ℝ → ℝ} (D : ℝ → Set (ℝ × ℝ)) (O rm psi : ℝ → ℝ × ℝ → ℝ)
    (hu : u < 0) (hkappa : 0 < kappa) (hgamma : Vgamma ≤ 0)
    (hflat : 0 < Vflat) (hwidth : Vflat < V0)
    (hB0_RPOS : |u| / 2 ≤ r 0)
    (hCOV_GAP : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ V0 →
      (kappa / 4) * (b - a) * |u| ^ (c^2 + 2) ≤ r b - r a ∧
      r b - r a ≤ kappa * (b - a) * |u| ^ (c^2 + 2))
    (hB0_DATA : ContDiffOn ℝ 3 phiZero (Icc 0 (r V0)))
    (hB0_MAIN : ∀ W ∈ Ioc 0 V0,
      IsMaximalDevelopment 3 Λ (r W) phiZero (D W) (O W) (rm W) (psi W) ∧
      (∀ (D' : Set (ℝ × ℝ)) (O' r' psi' : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (r W) phiZero D' O' r' psi' →
          D' = D W ∧ EqOn O' (O W) (D W) ∧ EqOn r' (rm W) (D W) ∧
          EqOn psi' (psi W) (D W)) ∧
      D W ≠ domainOfDependence (r W) ∧
      (∀ p ∈ D W, 0 < partialV (D W) (rm W) p) ∧
      Geom.IsFirstSingularPoint (r W) (D W) (2 * r 0, 2 * r 0) ∧
      closure (D W) \ D W = {(2 * r 0, 2 * r 0)} ∪
        ({2 * r 0} ×ˢ Ioc (2 * r 0) (2 * r W)) ∧
      singularBoundary (r W) (D W) = ∅) :
    Vflat ∈ Ioo Vgamma V0 ∧
    r Vflat < r V0 ∧
    (kappa / 4) * (V0 - Vflat) * |u| ^ (c^2 + 2) ≤ r V0 - r Vflat ∧
    ContDiffOn ℝ 3 phiZero (Icc 0 (r Vflat)) ∧ ContDiffAt ℝ 3 phiZero (r Vflat) ∧
    (IsMaximalDevelopment 3 Λ (r Vflat) phiZero (D Vflat) (O Vflat) (rm Vflat) (psi Vflat) ∧
      (∀ (D' : Set (ℝ × ℝ)) (O' r' psi' : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (r Vflat) phiZero D' O' r' psi' →
          D' = D Vflat ∧ EqOn O' (O Vflat) (D Vflat) ∧ EqOn r' (rm Vflat) (D Vflat) ∧
          EqOn psi' (psi Vflat) (D Vflat)) ∧
      D Vflat ≠ domainOfDependence (r Vflat) ∧
      (∀ p ∈ D Vflat, 0 < partialV (D Vflat) (rm Vflat) p) ∧
      Geom.IsFirstSingularPoint (r Vflat) (D Vflat) (2 * r 0, 2 * r 0) ∧
      closure (D Vflat) \ D Vflat = {(2 * r 0, 2 * r 0)} ∪
        ({2 * r 0} ×ˢ Ioc (2 * r 0) (2 * r Vflat)) ∧
      singularBoundary (r Vflat) (D Vflat) = ∅) ∧
    2 * r 0 < 2 * r Vflat ∧
    (kappa / 2) * Vflat * |u| ^ (c^2 + 2) ≤ 2 * r Vflat - 2 * r 0 ∧
    (2 * r 0, 2 * r 0) ≠ (2 * r Vflat, 2 * r Vflat) ∧
    ({2 * r 0} ×ˢ Ioc (2 * r 0) (2 * r Vflat)).Nonempty := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    covCut0_geometry_of_inputs hu hkappa hflat hwidth hB0_RPOS hCOV_GAP hB0_DATA
  exact ⟨⟨lt_of_le_of_lt hgamma hflat, hwidth⟩, h1, h2, h3, h4,
    hB0_MAIN Vflat ⟨hflat, hwidth.le⟩, h5, h6, h7, h8⟩

/-- Graph node COV-CUTm (COVERING L.283–298): all seven cutoff clauses.
The exterior domain and the closed-cone regularity/positive derivative are
BN-05 conclusions at the admissible COV-V6 width. The two error estimates
retain their original pairings. Radial inversion is proved from BN-05. -/
theorem covCutm_of_inputs {u uEps a Vsharp Vflat V0 tildeV0 kappa c eta Cd Cc eps : ℝ}
    {D : Set (ℝ × ℝ)} {r re scalar : ℝ → ℝ}
    (hu : u < 0) (huEps : u ≤ uEps) (hkappa : 0 < kappa) (hsharp : 0 < Vsharp)
    (hflat : Vflat = Vsharp / 2) (hwidth : Vsharp ≤ V0)
    (hsharpTilde : Vsharp ≤ tildeV0 / 2) (ha : a < Vsharp)
    (hrIn : 0 < r Vflat) (hCd : 0 < Cd) (hCc : 0 < Cc) (heps : 0 ≤ eps)
    (heps2 : eps ≤ kappa * Vsharp * |u| ^ (2 * eta) / (16 * Cd))
    (heps3 : eps ≤ kappa * Vflat * |u| ^ eta / (8 * Cc))
    (hCOV_GAP : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ V0 →
      (kappa / 4) * (b - a) * |u| ^ (c^2 + 2) ≤ r b - r a ∧
      r b - r a ≤ kappa * (b - a) * |u| ^ (c^2 + 2))
    (hBN05 : (Icc u uEps ×ˢ Icc 0 tildeV0) ⊆ D ∧
      ContDiffOn ℝ 4 re (Icc a Vsharp) ∧ ContDiffOn ℝ 3 scalar (Icc a Vsharp) ∧
      ∀ V ∈ Icc a Vsharp, 0 < derivWithin re (Icc a Vsharp) V)
    (hBN05_centre : re a = 0)
    (hBN05e : ∀ V ∈ Icc 0 Vsharp, |re V - r V| ≤ Cd * eps * |u| ^ (c^2 + 2 - 2 * eta))
    (hRadiusC0 : |re 0 - r 0| ≤ Cc * eps * |u| ^ (c^2 + 2 - eta)) :
    let mu := (kappa / 16) * Vsharp * |u| ^ (c^2 + 2)
    (u, Vsharp) ∈ D ∧
    (∀ V ∈ Icc 0 Vsharp, |re V - r V| ≤ Cd * eps * |u| ^ (c^2 + 2 - 2 * eta)) ∧
    0 < mu ∧ 2 * mu ≤ r Vsharp - r Vflat ∧
    r Vflat + mu ≤ re Vsharp ∧ 2 * mu ≤ r V0 - r Vflat ∧
    2 * re 0 < 2 * r Vflat ∧
    ContDiffOn ℝ 4 re (Icc a Vsharp) ∧ StrictMonoOn re (Icc a Vsharp) ∧
    BijOn re (Icc a Vsharp) (Icc 0 (re Vsharp)) ∧
    Icc 0 (r Vflat + mu) ⊆ Icc 0 (re Vsharp) ∧
    ContDiffOn ℝ 4 (Function.invFunOn re (Icc a Vsharp)) (Icc 0 (re Vsharp)) ∧
    ContDiffOn ℝ 3 (fun rho => scalar (Function.invFunOn re (Icc a Vsharp) rho)) (Icc 0 (r Vflat)) ∧
    r Vflat ∈ interior (Icc 0 (re Vsharp)) := by
  obtain ⟨hmu, hgap, hmargin, hroom, hW⟩ :=
    covCutm_margins_of_inputs hu hkappa hsharp hflat hwidth hCd hCc heps heps2 heps3
      hCOV_GAP (hBN05e Vsharp ⟨hsharp.le, le_rfl⟩) hRadiusC0
  have hparam := covCutm_parametrization_of_inputs ha hrIn hmu hBN05.2 hBN05_centre hmargin
  exact ⟨hBN05.1 ⟨⟨le_rfl, huEps⟩, hsharp.le, by linarith⟩,
    hBN05e, hmu, hgap, hmargin, hroom, hW, hparam⟩

end CriticalCollapse.CovRootB
