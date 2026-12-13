module

public import CriticalCollapse.Proofs.CovRootB.SourceCutoffs
public import CriticalCollapse.Proofs.CovRootB.AuditNegativeCutoff
public import CriticalCollapse.Proofs.CovRootB.AuditEpsilon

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

variable {k1 V6 Vsharp Vflat radius0 : ℝ} {rhoStar vStar radialSlice : ℝ → ℝ}
    (hD6_CUTOFFS :
      k1 = min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) ∧
      V6 = V0 ∧ Vsharp = min (k1 * V0 / 2) V6 ∧ Vsharp = k1 * V0 / 2 ∧
      Vflat = Vsharp / 2 ∧ Vflat ∈ Ioo 0 V0 ∧
      radius0 = r (uIn, Vflat) ∧ 0 < radius0 ∧
      ∀ u ∈ Ico uIn 0,
        rhoStar u = r (u, 0) ∧ vStar u = 2 * rhoStar u ∧
        radialSlice u = r (u, Vflat))

include hn hkappa hCE hsmall hB0IN51 hD6_CUTOFFS in
/-- Graph node COV-KAPPA (COVERING L.254–277): the full D6 cutoff
conclusion identifies the lower constant and all fixed widths and radii.
The outgoing map is the actual source integral on the extended interval.
The numerical background bound is D6's standing SOURCE_HYPOTHESES choice. -/
theorem covKappa_sourceCutoffs_of_inputs
    (huIn : uIn < 0) (huIn1 : -1 < uIn) (hV0 : 0 < V0) :
    ∀ ep ∈ Ioc 0 (min 1 (Elem.eps1 uIn)), ∀ V ∈ Icc 0 V0,
      k1 ≤ derivWithin (outgoingCoordinate uIn V0 (b0c n) O r ep) (Icc 0 V0) V ∧
      derivWithin (outgoingCoordinate uIn V0 (b0c n) O r ep) (Icc 0 V0) V ≤
        max 1 (2 * kappa * CE) * (2 : ℝ) ^ (-(b0c n ^ 2 + 2)) := by
  rw [hD6_CUTOFFS.1]
  exact covKappa_integralCoordinate_of_inputs hn hkappa hCE hsmall hB0IN51
    huIn huIn1 hV0

include hn hkappa hCE hsmall hB0IN51 hD6_CUTOFFS in
/-- Graph node COV-CUTplus (COVERING L.242–248): discharge the radial-gap
predecessor from the original full B0-IN51 conclusion on the fixed background.
The complete D6-CUTOFFS conclusion supplies the fixed cutoff.
The complete B0-RPOS conclusion is retained: positivity off the centre
and both exterior radius inequalities, throughout the restricted background. -/
theorem covCutplus_sourceCutoffs_of_inputs {u : ℝ}
    {phiZero : ℝ → ℝ} (hu : u ∈ Ico uIn 0) 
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
  obtain ⟨_, _, _, _, _, hflatBounds, _, _, _⟩ := hD6_CUTOFFS
  have hflat : 0 < Vflat := hflatBounds.1
  have hwidth : Vflat ≤ V0 := hflatBounds.2.le
  have hp := hB0_RPOS.2 (u, 0) ⟨le_rfl, hu.2, le_rfl, hflat.le.trans hwidth⟩
  exact covCutplus_fromBackground_of_inputs hn hkappa hCE hsmall hB0IN51
    hu hflat hwidth hp.2.1

include hn hkappa hCE hsmall hB0IN51 hD6_CUTOFFS in
/-- Graph node COV-CUT0 (COVERING L.232–238): discharge the radial-gap
predecessor from the original full B0-IN51 conclusion on the fixed background.
The named B0-RPOS, B0-DATA and B0-MAIN premises retain their complete
source conclusions; B0-MAIN ranges over every admissible cutoff. In particular,
the data identity, origin derivative, regularity, central boundary nonemptiness
and full-domain field regularity are not discarded from those premises. -/
theorem covCut0_sourceCutoffs_of_inputs {u : ℝ}
    {phiZero : ℝ → ℝ} (inverseF : ℝ → ℝ) (D : ℝ → Set (ℝ × ℝ)) (Om rm psi : ℝ → ℝ × ℝ → ℝ)
    (hu : u ∈ Ico uIn 0)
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
  obtain ⟨_, _, _, _, _, hflatBounds, _, _, _⟩ := hD6_CUTOFFS
  have hflat : 0 < Vflat := hflatBounds.1
  have hwidth : Vflat < V0 := hflatBounds.2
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

include hn hkappa hCE hsmall hB0IN51 hD6_CUTOFFS in
/-- Graph node COV-CUTm (COVERING L.283–298). BN-05 is taken with its
complete (a),(b),(c) source conclusion on the single backward solution,
including the prescribed data, all regular-centre clauses, positivity and
the epsilon-uniform initial-cone lower bound in both charts. BN-05e retains
both scalar convergence through order two and the radius difference.
The Remark 6.1 input retains all four C1 estimates on the whole C0 segment.
The complete D6-CUTOFFS and BN-DEF conclusions couple the fixed
widths and induced family to the epsilon minimum; both numerical margins
and the cone endpoint bound are derived inside the proof. -/
theorem covCutm_sourceCutoffs_of_inputs
    {u eta Cd Cc epsStar ep epsFam epsMG : ℝ}
    (centre : ℝ → ℝ → ℝ) (Oe re scalar : ℝ → ℝ × ℝ → ℝ)
    (dataO dataR dataScalar : ℝ → ℝ × ℝ → ℝ) (a0 : ℝ → ℝ)
    (paperRadius : ℝ → ℝ × ℝ → ℝ) (paperDomain : ℝ → Set (ℝ × ℝ))
    (phiZero : ℝ → ℝ)
    (hu : u ∈ Ico uIn 0) (hep : ep ∈ Ioo 0 epsFam)
    (hcentre : centre ep u ≤ 0)
    (hrIn : 0 < r (u, Vflat)) (hCd : 0 < Cd) (hCc : 0 < Cc)
    (hΛ : Λ < 0) (negativeDatum : ℝ → ℝ → ℝ)
    (xi : ℝ → ℝ → ℝ) (inverseF : ℝ → ℝ) (sourceCutoffs : Set ℝ)
    (hBN_DEF :
      epsFam = epsilon (Elem.eps1 u)
        (kappa * Vsharp * |u| ^ (2 * eta) / (16 * Cd))
        (kappa * Vflat * |u| ^ eta / (8 * Cc)) epsStar epsMG
        (1 / Real.logb 2 (1 / R1fu287.r1fU_UF Λ hΛ (b0c n)
          (by have h := (b0Par_c_sq_mem n hn).1.1; linarith)
          (b0Par_c_sq_mem n hn).1.2)) ∧ 0 < epsFam ∧
      (∀ lam ∈ Ioo (-epsFam) 0, ∀ rho ∈ Icc 0 (r (u, Vflat)),
        negativeDatum (-lam) rho = scalar (-lam) (u, xi (-lam) rho)) ∧
      (∀ rho ∈ Icc 0 (r (u, Vflat)), phiZero rho = phi (u, inverseF (2 * rho))) ∧
      ∀ cutoff ∈ sourceCutoffs, epsFam ≤ cutoff)
    (hBN05 : ∃ c0 > 0, ∀ e ∈ Ioo 0 epsStar,
      let De := backwardRegion u (Elem.uEps e) Vsharp (centre e)
      IsDoubleNullSolution 3 Λ De (Oe e) (re e) (scalar e) ∧
      (∀ p ∈ De ∩ {p | p.1 = Elem.uEps e},
        Oe e p = dataO e p ∧ re e p = dataR e p ∧ scalar e p = dataScalar e p) ∧
      (∀ p ∈ De ∩ {p | p.2 = centre e p.1},
        re e p = 0 ∧ Oe e p = 1 ∧ partialV De (re e) p = 1 / 2 ∧
        hawkingMass Λ De (Oe e) (re e) p = 0 ∧ scalar e p = (1 - e) * a0 p.1) ∧
      (∀ p ∈ De, 0 < partialV De (re e) p) ∧
      (∀ p ∈ De, p.2 ≠ centre e p.1 → 0 < re e p) ∧
      (∀ V ∈ Icc (centre e u) Vsharp,
        c0 ≤ derivWithin (fun W => re e (u, W)) (Icc (centre e u) Vsharp) V) ∧
      ∀ p ∈ paperDomain e ∩ {p | p.1 = u},
        c0 * k1 ≤ partialV (paperDomain e) (paperRadius e) p)
    (hBN05e :
      (∃ C > 0, ∀ e ∈ Ioo 0 epsStar, ∀ i ≤ 2,
        ∀ rho ∈ Icc 0 (re e (u, Vsharp)),
          |iteratedDerivWithin i
            (fun rho => scalar e (u,
              Function.invFunOn (fun W => re e (u, W)) (Icc (centre e u) Vsharp) rho))
            (Icc 0 (re e (u, Vsharp))) rho -
            iteratedDerivWithin i phiZero (Icc 0 (r (u, V0))) rho| ≤ C * e) ∧
      ∀ e ∈ Ioo 0 epsStar, ∀ V ∈ Icc 0 Vsharp,
        |re e (u, V) - r (u, V)| ≤ Cd * e * |u| ^ (b0c n ^ 2 + 2 - 2 * eta))
    (hP_rDoubleNullDifferenceOnC0 : ∀ e ∈ Ioo 0 epsStar,
      let De := backwardRegion u (Elem.uEps e) Vsharp (centre e)
      ∀ t ∈ Icc u (Elem.uEps e),
        |re e (t, 0) - r (t, 0)| ≤ Cc * e * |t| ^ (b0c n ^ 2 + 2 - eta) ∧
        |partialV De (re e) (t, 0) - partialV (regionExt uIn V0) r (t, 0)| ≤
          Cc * e * |t| ^ (b0c n ^ 2 + 2 - eta) ∧
        |partialV De (scalar e) (t, 0) -
          (1 - e) * partialV (regionExt uIn V0) phi (t, 0)| ≤
          Cc * e * |t| ^ (b0c n ^ 2 + 1 - eta) ∧
        |partialV De (fun p => Oe e p / partialV De (re e) p) (t, 0) -
          partialV (regionExt uIn V0)
            (fun p => O p / partialV (regionExt uIn V0) r p) (t, 0)| ≤
          Cc * e * |t| ^ (b0c n ^ 2 - 1 - eta)) :
    let a := centre ep u
    let reSlice := fun V => re ep (u, V)
    let scalarSlice := fun V => scalar ep (u, V)
    let mu := (kappa / 16) * Vsharp * |u| ^ (b0c n ^ 2 + 2)
    (u, Vsharp) ∈ backwardRegion u (Elem.uEps ep) Vsharp (centre ep) ∧
    (∀ V ∈ Icc 0 Vsharp,
      |reSlice V - r (u, V)| ≤ Cd * ep * |u| ^ (b0c n ^ 2 + 2 - 2 * eta)) ∧
    0 < mu ∧ 2 * mu ≤ r (u, Vsharp) - r (u, Vflat) ∧
    r (u, Vflat) + mu ≤ reSlice Vsharp ∧ 2 * mu ≤ r (u, V0) - r (u, Vflat) ∧
    2 * reSlice 0 < 2 * r (u, Vflat) ∧
    ContDiffOn ℝ 4 reSlice (Icc a Vsharp) ∧ StrictMonoOn reSlice (Icc a Vsharp) ∧
    BijOn reSlice (Icc a Vsharp) (Icc 0 (reSlice Vsharp)) ∧
    Icc 0 (r (u, Vflat) + mu) ⊆ Icc 0 (reSlice Vsharp) ∧
    ContDiffOn ℝ 4 (Function.invFunOn reSlice (Icc a Vsharp)) (Icc 0 (reSlice Vsharp)) ∧
    ContDiffOn ℝ 3 (fun rho => scalarSlice (Function.invFunOn reSlice (Icc a Vsharp) rho))
      (Icc 0 (r (u, Vflat))) ∧
    r (u, Vflat) ∈ interior (Icc 0 (reSlice Vsharp)) := by
  have hfam1 : epsFam ≤ Elem.eps1 u := by
    rw [hBN_DEF.1]
    simp only [epsilon]
    exact min_le_of_right_le (by simp)
  have hfam2 : epsFam ≤ kappa * Vsharp * |u| ^ (2 * eta) / (16 * Cd) := by
    rw [hBN_DEF.1]
    simp only [epsilon]
    exact min_le_of_right_le (by simp)
  have hfam3 : epsFam ≤ kappa * Vflat * |u| ^ eta / (8 * Cc) := by
    rw [hBN_DEF.1]
    simp only [epsilon]
    exact min_le_of_right_le (by simp)
  have hfamStar : epsFam ≤ epsStar := by
    rw [hBN_DEF.1]
    simp only [epsilon]
    exact min_le_of_right_le (by simp)
  have heps2 := hep.2.le.trans hfam2
  have heps3 := hep.2.le.trans hfam3
  have hu1 : -1 < u := by
    have hb := hsmall.trans (min_le_left _ _)
    have hlu := neg_abs_le uIn
    linarith [hu.1]
  have huep := (covKappa_closedCone hu.2 hu1 hep.1 (hep.2.le.trans hfam1)).1
  have hep : ep ∈ Ioo 0 epsStar := ⟨hep.1, hep.2.trans_le hfamStar⟩
  obtain ⟨_, hv6, hsmin, _, hflat, hflatBounds, _, _, _⟩ := hD6_CUTOFFS
  have hsharp : 0 < Vsharp := by linarith [hflatBounds.1]
  have hwidth : Vsharp ≤ V0 := by rw [hsmin, hv6]; exact min_le_right _ _
  dsimp only
  obtain ⟨c0, hc0, hB⟩ := hBN05
  obtain ⟨hsol, _, hnormal, _, _, hpositive, _⟩ := hB ep hep
  have hmaps : MapsTo (fun V : ℝ => (u, V)) (Icc (centre ep u) Vsharp)
      (backwardRegion u (Elem.uEps ep) Vsharp (centre ep)) := by
    intro V hV
    exact ⟨le_rfl, huep, hV⟩
  have hpath : ContDiffOn ℝ 4 (fun V : ℝ => ((u, V) : ℝ × ℝ))
      (Icc (centre ep u) Vsharp) := by fun_prop
  have hregR : ContDiffOn ℝ 4 (fun V => re ep (u, V)) (Icc (centre ep u) Vsharp) :=
    hsol.2.2.2.1.comp hpath hmaps
  have hregPhi : ContDiffOn ℝ 3 (fun V => scalar ep (u, V)) (Icc (centre ep u) Vsharp) :=
    hsol.2.2.2.2.1.comp (hpath.of_le (by norm_num)) hmaps
  have ha : centre ep u < Vsharp := hcentre.trans_lt hsharp
  have hcenterPoint := hnormal (u, centre ep u)
    ⟨⟨le_rfl, huep, le_rfl, ha.le⟩, rfl⟩
  have hgap : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ V0 →
      kappa / 4 * (b - a) * |u| ^ (b0c n ^ 2 + 2) ≤ r (u, b) - r (u, a) ∧
      r (u, b) - r (u, a) ≤ kappa * (b - a) * |u| ^ (b0c n ^ 2 + 2) := by
    intro a b ha hab hb
    exact covBackground_gap_of_inputs hn hkappa hCE hsmall hB0IN51 a b ha hab hb u hu
  obtain ⟨hmu, hgapSharp, hmargin, hroom, hW⟩ :=
    covCutm_margins_of_inputs (re := fun V => re ep (u, V))
      hu.2 hkappa hsharp hflat hwidth hCd hCc hep.1.le
      heps2 heps3 hgap (hBN05e.2 ep hep Vsharp ⟨hsharp.le, le_rfl⟩)
      ((hP_rDoubleNullDifferenceOnC0 ep hep u ⟨le_rfl, huep⟩).1)
  have hparam := covCutm_parametrization_of_inputs ha hrIn hmu
    ⟨hregR, hregPhi, fun V hV => hc0.trans_le (hpositive V hV)⟩ hcenterPoint.1 hmargin
  exact ⟨⟨le_rfl, huep, ha.le, le_rfl⟩, hBN05e.2 ep hep,
    hmu, hgapSharp, hmargin, hroom, hW, hparam⟩

end Background
end CriticalCollapse.CovRootB
