module

public import CriticalCollapse.Proofs.CovRootB.Background
public import CriticalCollapse.Proofs.CovRootB.Kappa
public import CriticalCollapse.Proofs.CovRootB.CutoffAssembly
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.B0.Mono
public import CriticalCollapse.Model.IsDoubleNullSolution
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set Elem B0

section Background
variable {n : ℕ} (hn : 4 ≤ n) {Λ kappa CE uIn V0 : ℝ}
    {O r phi Ominus rminus phiminus : ℝ × ℝ → ℝ}
    (hkappa : 0 < kappa) (hCE : 0 < CE)
    (hsmall : |uIn| ≤ min (1 / 2) ((kappa / (4 * CE)) ^ (1 / (2 - b0alpha n))))
    (hB0IN51 :
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) O r phi ∧
      EqOn O Ominus (coneC0minus uIn) ∧ EqOn r rminus (coneC0minus uIn) ∧
      EqOn phi phiminus (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        CE⁻¹ * |Real.log (-p.1)| ≤ |phi p| ∧ |phi p| ≤ CE * |Real.log (-p.1)| ∧
        CE⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) phi p| ∧
        |partialU (regionExt uIn V0) phi p| ≤ CE * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] phi) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) phi))) p| ≤
              CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - kappa / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ CE ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        CE⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ O p ∧ O p ≤ CE * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) O p| ≤ CE * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (O q))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (O q))))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))

include hn hkappa hCE hsmall hB0IN51 in
/-- Graph node COV-CUTplus (COVERING L.242–248): discharge the radial-gap
predecessor from the original full B0-IN51 conclusion on the fixed background.
The complete B0-RPOS conclusion is retained: positivity off the centre
and both exterior radius inequalities, throughout the restricted background. -/
theorem covCutplus_fullSource_of_inputs {u Vflat : ℝ}
    {phiZero : ℝ → ℝ} (hu : u ∈ Ico uIn 0) 
    (hflat : 0 < Vflat) (hwidth : Vflat ≤ V0)
    (hB0_RPOS :
      (∀ p ∈ b0P n u V0, p.2 ≠ b0VGamma n p.1 → 0 < r p) ∧
      ∀ p ∈ regionExt u V0,
        r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2)
     :
    (0 < |u| / 2 ∧ |u| / 2 ≤ r (u, 0) ∧ r (u, 0) < r (u, Vflat) ∧
      (kappa / 4) * Vflat * |u| ^ ((b0c n)^2 + 2) ≤ r (u, Vflat) - r (u, 0)) ∧
    (r (u, 0) < r (u, Vflat) ∧ r (u, Vflat) ≤ r (u, V0)) ∧
    Function.support (fun x : ℝ => if x ∈ Icc 0 (r (u, Vflat)) then Chi.profile 5 (r (u, 0)) x else 0)
      ⊆ Icc (r (u, 0)) (r (u, Vflat)) ∧
    (∀ lam : ℝ, 0 ≤ lam → ∀ v ∈ Icc 0 (2 * r (u, Vflat)),
      (BpTheta2.coneData (r (u, Vflat)) (BpTheta2.family phiZero (r (u, 0)) lam)).radius v =
        (BpTheta2.coneData (r (u, Vflat)) phiZero).radius v) ∧
    (∀ lam : ℝ, 0 ≤ lam →
      (BpTheta2.coneData (r (u, Vflat)) (BpTheta2.family phiZero (r (u, 0)) lam)).radius '' Icc 0 (2 * r (u, Vflat)) =
        Icc 0 (r (u, Vflat))) := by
  have hp := hB0_RPOS.2 (u, 0) ⟨le_rfl, hu.2, le_rfl, hflat.le.trans hwidth⟩
  exact covCutplus_fromBackground_of_inputs hn hkappa hCE hsmall hB0IN51
    hu hflat hwidth hp.2.1

include hn hkappa hCE hsmall hB0IN51 in
/-- Graph node COV-CUT0 (COVERING L.232–238): discharge the radial-gap
predecessor from the original full B0-IN51 conclusion on the fixed background.
The named B0-RPOS, B0-DATA and B0-MAIN premises retain their complete
source conclusions; B0-MAIN ranges over every admissible cutoff. In particular,
the data identity, origin derivative, regularity, central boundary nonemptiness
and full-domain field regularity are not discarded from those premises. -/
theorem covCut0_fullSource_of_inputs {u Vflat : ℝ}
    {phiZero : ℝ → ℝ} (inverseF : ℝ → ℝ) (D : ℝ → Set (ℝ × ℝ)) (Om rm psi : ℝ → ℝ × ℝ → ℝ)
    (hu : u ∈ Ico uIn 0)
    (hflat : 0 < Vflat) (hwidth : Vflat < V0)
    (hB0_RPOS :
      (∀ p ∈ b0P n u V0, p.2 ≠ b0VGamma n p.1 → 0 < r p) ∧
      ∀ p ∈ regionExt u V0,
        r (p.1, 0) ≤ r p ∧ |p.1| / 2 ≤ r (p.1, 0) ∧ 0 < |p.1| / 2)
    (hB0_DATA :
      (∀ W ∈ Ioc 0 V0,
        (∀ rho ∈ Icc 0 (r (u, W)), phiZero rho = phi (u, inverseF (2 * rho))) ∧
        ContDiffOn ℝ 3 phiZero (Icc 0 (r (u, W))) ∧
        (W < V0 → r (u, W) ∈ interior (Icc 0 (r (u, V0))) ∧
          ContDiffAt ℝ 3 phiZero (r (u, W)))) ∧
      derivWithin phiZero (Icc 0 (r (u, V0))) 0 = b0c n / |u|)
    (hB0_MAIN : ∀ W ∈ Ioc 0 V0,
      0 < r (u, W) ∧ ContDiffOn ℝ 3 phiZero (Icc 0 (r (u, W))) ∧
      D W = domainOfDependence (r (u, W)) ∩ {p | p.1 < 2 * r (u, 0)} ∧
      IsMaximalDevelopment 3 Λ (r (u, W)) phiZero (D W) (Om W) (rm W) (psi W) ∧
      (∀ (D' : Set (ℝ × ℝ)) (O' r' psi' : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (r (u, W)) phiZero D' O' r' psi' →
          D' = D W ∧ EqOn O' (Om W) (D W) ∧ EqOn r' (rm W) (D W) ∧
          EqOn psi' (psi W) (D W)) ∧
      D W ≠ domainOfDependence (r (u, W)) ∧
      (∀ p ∈ D W, 0 < partialV (D W) (rm W) p) ∧
      Geom.IsFirstSingularPoint (r (u, W)) (D W) (2 * r (u, 0), 2 * r (u, 0)) ∧
      closure (D W) \ D W = {(2 * r (u, 0), 2 * r (u, 0))} ∪
        ({2 * r (u, 0)} ×ˢ Ioc (2 * r (u, 0)) (2 * r (u, W))) ∧
      singularBoundary (r (u, W)) (D W) = ∅ ∧
      (centralSingularBoundary (D W)).Nonempty ∧
      (2 * r (u, 0), 2 * r (u, 0)) ≠ (2 * r (u, W), 2 * r (u, W)) ∧
      ContDiffOn ℝ 3 (Om W) (D W) ∧ ContDiffOn ℝ 4 (rm W) (D W) ∧
      ContDiffOn ℝ 3 (psi W) (D W)) :
    Vflat ∈ Ioo (b0VGamma n u) V0 ∧
    r (u, Vflat) < r (u, V0) ∧
    (kappa / 4) * (V0 - Vflat) * |u| ^ ((b0c n)^2 + 2) ≤ r (u, V0) - r (u, Vflat) ∧
    ContDiffOn ℝ 3 phiZero (Icc 0 (r (u, Vflat))) ∧ ContDiffAt ℝ 3 phiZero (r (u, Vflat)) ∧
    (0 < r (u, Vflat) ∧ ContDiffOn ℝ 3 phiZero (Icc 0 (r (u, Vflat))) ∧
      D Vflat = domainOfDependence (r (u, Vflat)) ∩ {p | p.1 < 2 * r (u, 0)} ∧
      IsMaximalDevelopment 3 Λ (r (u, Vflat)) phiZero (D Vflat) (Om Vflat) (rm Vflat) (psi Vflat) ∧
      (∀ (D' : Set (ℝ × ℝ)) (O' r' psi' : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (r (u, Vflat)) phiZero D' O' r' psi' →
          D' = D Vflat ∧ EqOn O' (Om Vflat) (D Vflat) ∧ EqOn r' (rm Vflat) (D Vflat) ∧
          EqOn psi' (psi Vflat) (D Vflat)) ∧
      D Vflat ≠ domainOfDependence (r (u, Vflat)) ∧
      (∀ p ∈ D Vflat, 0 < partialV (D Vflat) (rm Vflat) p) ∧
      Geom.IsFirstSingularPoint (r (u, Vflat)) (D Vflat) (2 * r (u, 0), 2 * r (u, 0)) ∧
      closure (D Vflat) \ D Vflat = {(2 * r (u, 0), 2 * r (u, 0))} ∪
        ({2 * r (u, 0)} ×ˢ Ioc (2 * r (u, 0)) (2 * r (u, Vflat))) ∧
      singularBoundary (r (u, Vflat)) (D Vflat) = ∅ ∧
      (centralSingularBoundary (D Vflat)).Nonempty ∧
      (2 * r (u, 0), 2 * r (u, 0)) ≠ (2 * r (u, Vflat), 2 * r (u, Vflat)) ∧
      ContDiffOn ℝ 3 (Om Vflat) (D Vflat) ∧ ContDiffOn ℝ 4 (rm Vflat) (D Vflat) ∧
      ContDiffOn ℝ 3 (psi Vflat) (D Vflat)) ∧
    2 * r (u, 0) < 2 * r (u, Vflat) ∧
    (kappa / 2) * Vflat * |u| ^ ((b0c n)^2 + 2) ≤ 2 * r (u, Vflat) - 2 * r (u, 0) ∧
    (2 * r (u, 0), 2 * r (u, 0)) ≠ (2 * r (u, Vflat), 2 * r (u, Vflat)) ∧
    ({2 * r (u, 0)} ×ˢ Ioc (2 * r (u, 0)) (2 * r (u, Vflat))).Nonempty := by
  have hp := hB0_RPOS.2 (u, 0) ⟨le_rfl, hu.2, le_rfl, hflat.le.trans hwidth.le⟩
  have hm : ∀ W ∈ Ioc 0 V0,
      IsMaximalDevelopment 3 Λ (r (u, W)) phiZero (D W) (Om W) (rm W) (psi W) ∧
      (∀ (D' : Set (ℝ × ℝ)) (O' r' psi' : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (r (u, W)) phiZero D' O' r' psi' →
          D' = D W ∧ EqOn O' (Om W) (D W) ∧ EqOn r' (rm W) (D W) ∧ EqOn psi' (psi W) (D W)) ∧
      D W ≠ domainOfDependence (r (u, W)) ∧
      (∀ p ∈ D W, 0 < partialV (D W) (rm W) p) ∧
      Geom.IsFirstSingularPoint (r (u, W)) (D W) (2 * r (u, 0), 2 * r (u, 0)) ∧
      closure (D W) \ D W = {(2 * r (u, 0), 2 * r (u, 0))} ∪
        ({2 * r (u, 0)} ×ˢ Ioc (2 * r (u, 0)) (2 * r (u, W))) ∧
      singularBoundary (r (u, W)) (D W) = ∅ := by
    intro W hW
    obtain ⟨_, _, _, hm, ha, hd, hpos, hs, hb, he, _⟩ := hB0_MAIN W hW
    exact ⟨hm, ha, hd, hpos, hs, hb, he⟩
  have h := covCut0_fromBackground_of_inputs hn hkappa hCE hsmall hB0IN51
    D Om rm psi hu hflat hwidth hp.2.1
    (hB0_DATA.1 V0 ⟨hflat.trans hwidth, le_rfl⟩).2.1 hm
  obtain ⟨h1, h2, h3, h4, h5, _, h7, h8, h9, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, hB0_MAIN Vflat ⟨hflat, hwidth.le⟩, h7, h8, h9, h10⟩

end Background
end CriticalCollapse.CovRootB
