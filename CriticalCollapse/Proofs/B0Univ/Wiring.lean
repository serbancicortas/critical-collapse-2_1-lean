module

public import CriticalCollapse.Proofs.B0Univ.Background
public import CriticalCollapse.Proofs.B0Univ.Exterior
public import CriticalCollapse.Proofs.CovRootB.IntegralCoordinate
public import CriticalCollapse.Proofs.CovRootB.SourceCovering
public import CriticalCollapse.Proofs.CovRootB.AuditGeometry
public import CriticalCollapse.Proofs.CovRootB.SourceRoot
public import CriticalCollapse.Proofs.Bpx292.Development

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0Univ

open Set Filter Topology B0 B0x287 B0ChainB Elem P51x289
open scoped ContDiff

/-- Graph node COV-KAPPA (COVERING L.254–268): both endpoint-valid
Jacobian bounds on the extension constructed from each supplied incoming
background. The source extension, coefficient and D6 threshold are constructed. -/
theorem covKappa_on_source_exterior (n : ℕ) (hn : 4 ≤ n) (Λ kappa C_H : ℝ)
    (hΛ : Λ < 0) (hkappa : 0 < kappa) (hCH : 1 ≤ C_H) :
    ∃ U Vstar CE : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < CE ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∀ B : ExteriorBackground 3 n Λ kappa C_H uIn,
    ∃ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) O r phi ∧
      EqOn O B.lapse (coneC0minus uIn) ∧ EqOn r B.radius (coneC0minus uIn) ∧
      EqOn phi B.scalar (coneC0minus uIn) ∧
      ∀ ep ∈ Ioc 0 (min 1 (Elem.eps1 uIn)), ∀ V ∈ Icc 0 V0,
        min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) ≤
          derivWithin (CovRootB.outgoingCoordinate uIn V0 (b0c n) O r ep) (Icc 0 V0) V ∧
        derivWithin (CovRootB.outgoingCoordinate uIn V0 (b0c n) O r ep) (Icc 0 V0) V ≤
          max 1 (2 * kappa * CE) * (2 : ℝ) ^ (-(b0c n ^ 2 + 2)) := by
  obtain ⟨U, Vstar, CE, hU, hVs, hCE, hUk, hIn51⟩ :=
    b0In51_consumer_on_any_background n hn Λ kappa C_H hΛ hkappa hCH
  refine ⟨U, Vstar, CE, hU, hVs, hCE, ?_⟩
  intro uIn V0 hu huIn hV0 hV B
  obtain ⟨O, r, phi, h⟩ := hIn51 uIn V0 hu huIn hV0 hV B
  have hsmall := hu.trans hUk
  have huIn1 : -1 < uIn := by
    have ha := hsmall.trans (min_le_left _ _)
    rw [abs_of_neg huIn] at ha
    linarith
  exact ⟨O, r, phi, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    CovRootB.covKappa_integralCoordinate_of_inputs hn hkappa hCE hsmall h huIn huIn1 hV0⟩

/-- Graph node COV-KAPPA (COVERING L.254–268): the same bounds for every
supplied realization of the source exterior limit, with the full IN51
contract proved for those fields. -/
theorem covKappa_on_any_source_limit (n : ℕ) (hn : 4 ≤ n) (Λ kappa C_H : ℝ)
    (hΛ : Λ < 0) (hkappa : 0 < kappa) (hCH : 1 ≤ C_H) :
    ∃ U Vstar CE : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < CE ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∀ (B : ExteriorBackground 3 n Λ kappa C_H uIn) (F : ExteriorAuxiliaryFamily B V0)
      (O r phi : ℝ × ℝ → ℝ),
    localCkLimit 3 uIn V0 F.lapse O →
    localCkLimit 4 uIn V0 F.radius r →
    localCkLimit 3 uIn V0 F.scalar phi →
    ∀ ep ∈ Ioc 0 (min 1 (Elem.eps1 uIn)), ∀ V ∈ Icc 0 V0,
      min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) ≤
        derivWithin (CovRootB.outgoingCoordinate uIn V0 (b0c n) O r ep) (Icc 0 V0) V ∧
      derivWithin (CovRootB.outgoingCoordinate uIn V0 (b0c n) O r ep) (Icc 0 V0) V ≤
        max 1 (2 * kappa * CE) * (2 : ℝ) ^ (-(b0c n ^ 2 + 2)) := by
  obtain ⟨U, Vstar, CE, hU, hVs, hCE, hUk, hIn51⟩ :=
    b0In51_on_any_source_limit n hn Λ kappa C_H hΛ hkappa hCH
  refine ⟨U, Vstar, CE, hU, hVs, hCE, ?_⟩
  intro uIn V0 hu huIn hV0 hV B F O r phi hO hr hp
  have h := hIn51 uIn V0 hu huIn hV0 hV B F O r phi hO hr hp
  have hsmall := hu.trans hUk
  have huIn1 : -1 < uIn := by
    have ha := hsmall.trans (min_le_left _ _)
    rw [abs_of_neg huIn] at ha
    linarith
  exact CovRootB.covKappa_integralCoordinate_of_inputs hn hkappa hCE hsmall h huIn huIn1 hV0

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

variable
    (hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) O r phi ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n O) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => phi (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) O r (u, b0VGamma n u) = 0 ∧
        phi (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)

include hn hkappa hCE hsmall hB0IN51 hB0SOL in
/-- Graph node COV-CUTplus (COVERING L.242–248): obtain the full
positivity predecessor on each restricted cone from the supplied background. -/
theorem covCutplus_on_any_background (hΛ : Λ < 0) (hV0 : 0 < V0) :
    let k1 := min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
    let Vsharp := min (k1 * V0 / 2) V0
    let Vflat := Vsharp / 2
    ∀ {u : ℝ}
    {phiZero : ℝ → ℝ} (_hu : u ∈ Ico uIn 0),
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
  dsimp only
  intro u phiZero hu
  have hex := B0ChainB.b0Extpos_of_inputs hn kappa CE hkappa hCE hsmall hB0IN51
  exact CovRootB.covCutplus_atSourceCutoffs_of_inputs hn hkappa hCE hsmall hB0IN51 hV0
    (phiZero := phiZero) hu (b0Rpos_on_any_background hn hΛ hV0 hB0SOL hex hu)

include hn hkappa hCE hsmall hB0IN51 hB0SOL in
/-- Graph node COV-CUT0 (COVERING L.232–238): discharge the full RPOS,
DATA and MAIN binders for the same source background and the supplied
representatives of its datum, inverse and gauge fields. -/
theorem covCut0_on_any_background (hΛ : Λ < 0) (hV0 : 0 < V0) :
    let k1 := min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
    let Vsharp := min (k1 * V0 / 2) V0
    let Vflat := Vsharp / 2
    ∀ {u : ℝ}
    {phiZero : ℝ → ℝ} (inverseF : ℝ → ℝ) (D : ℝ → Set (ℝ × ℝ)) (Om rm psi : ℝ → ℝ × ℝ → ℝ)
    (_hu : u ∈ Ico uIn 0)
    (_hDatum : EqOn phiZero (initialScalar n u V0 r phi) (Icc 0 (r (u, V0))))
    (_hInverse : EqOn inverseF (Function.invFunOn (gaugeF u r) (Icc (b0VGamma n u) V0))
      (Icc 0 (2 * r (u, V0))))
    (_hGauge : ∀ W ∈ Ioc 0 V0,
      D W = gaugeD (r (u, W)) (2 * r (u, 0)) ∧
      EqOn (Om W) (gaugeLapse n u V0 O r) (D W) ∧
      EqOn (rm W) (gaugeRadius n u V0 r) (D W) ∧
      EqOn (psi W) (gaugeScalar n u V0 r phi) (D W)),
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
  dsimp only
  intro u phiZero inverseF D Om rm psi hu hDatum hInverse hGauge
  have hex := B0ChainB.b0Extpos_of_inputs hn kappa CE hkappa hCE hsmall hB0IN51
  have hRpos := b0Rpos_on_any_background hn hΛ hV0 hB0SOL hex hu
  have hData := b0Data_on_any_background hn hΛ hV0 hB0SOL hex hu hDatum hInverse
  have hMain := b0Main_on_any_background hn hΛ hV0 hB0SOL hex hu
    (radius := fun W => r (u, W)) (fun _ _ => rfl) hDatum hGauge
  refine CovRootB.covCut0_atSourceCutoffs_of_inputs hn hkappa hCE hsmall hB0IN51 hV0
    inverseF D Om rm psi hu hRpos ⟨?_, hData.2⟩ ?_
  · intro W hW
    obtain ⟨hIdentity, hReg, _, hInterior, _⟩ := hData.1 W hW
    exact ⟨hIdentity, hReg, hInterior⟩
  intro W hW
  obtain ⟨hpos, hreg, hD, hmax, hall, hproper, hexp, hfirst, hbd, hsing,
    hcentral, hne, hO, hr, hphi, _⟩ := hMain W hW
  exact ⟨hpos, hreg, hD, hmax, hall, hproper, hexp, hfirst, hbd, hsing,
    hcentral, hne, hO, hr, hphi⟩

include hn hB0SOL in
/-- Graph node COV-ROOT#locally-naked (COVERING L.342): every maximal
development of the supplied source-induced datum is locally naked. The
complete all-cutoff MAIN predecessor is derived on the same gauge fields. -/
theorem covRoot_locallyNaked_on_any_background (hΛ : Λ < 0) (hV0 : 0 < V0)
    {κ : ℝ}
    (hB0EXTPOS : ∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))
    {u : ℝ} (hu : u ∈ Ico uIn 0)
    (radius phiZero : ℝ → ℝ)
    (hRadius : EqOn radius (fun W => r (u, W)) (Icc 0 V0))
    (hDatum : EqOn phiZero (initialScalar n u V0 r phi) (Icc 0 (r (u, V0))))
    {W : ℝ} (hW : W ∈ Ioc 0 V0) :
    ∀ (D' : Set (ℝ × ℝ)) (O' r' psi' : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ (radius W) phiZero D' O' r' psi' →
      IsLocallyNaked (radius W) D' r' := by
  let D := fun W => gaugeD (r (u, W)) (2 * r (u, 0))
  let Om := fun _ : ℝ => gaugeLapse n u V0 O r
  let rm := fun _ : ℝ => gaugeRadius n u V0 r
  let psi := fun _ : ℝ => gaugeScalar n u V0 r phi
  have hMain := b0Main_on_any_background hn hΛ hV0 hB0SOL hB0EXTPOS hu
    (D := D) (Om := Om) (rm := rm) (psi := psi) hRadius hDatum
    (fun _ _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
  refine CovRootB.covRoot_locallyNaked_fullSource_of_inputs radius phiZero D Om rm psi ?_ hW
  intro W hW
  obtain ⟨hpos, hreg, hD, hmax, hall, hproper, hexp, hfirst, hbd, hsing,
    hcentral, hne, hO, hr, hphi, _⟩ := hMain W hW
  exact ⟨hpos, hreg, hD, hmax, hall, hproper, hexp, hfirst, hbd, hsing,
    hcentral, hne, hO, hr, hphi⟩


end Background

/-- Graph node COV-CUTplus (COVERING L.242–248): all positive-cutoff conclusions
on every supplied global solution realizing the source exterior limit.
The IN51 and RPOS contracts are derived at the supplied fields. -/
theorem covCutplus_on_any_source_limit
    (n : ℕ) (hn : 4 ≤ n) (Λ kappa C_H : ℝ)
    (hΛ : Λ < 0) (hkappa : 0 < kappa) (hCH : 1 ≤ C_H) :
    ∃ U Vstar CE : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < CE ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∀ (B : ExteriorBackground 3 n Λ kappa C_H uIn) (F : ExteriorAuxiliaryFamily B V0)
      (O r phi : ℝ × ℝ → ℝ),
    localCkLimit 3 uIn V0 F.lapse O →
    localCkLimit 4 uIn V0 F.radius r →
    localCkLimit 3 uIn V0 F.scalar phi →
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) O r phi ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n O) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => phi (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) O r (u, b0VGamma n u) = 0 ∧
        phi (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) →
    let k1 := min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
    let Vsharp := min (k1 * V0 / 2) V0
    let Vflat := Vsharp / 2
    ∀ {u : ℝ}
    {phiZero : ℝ → ℝ} (_hu : u ∈ Ico uIn 0),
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
  obtain ⟨U, Vstar, CE, hU, hVs, hCE, hUk, hIn51⟩ :=
    b0In51_on_any_source_limit n hn Λ kappa C_H hΛ hkappa hCH
  refine ⟨U, Vstar, CE, hU, hVs, hCE, ?_⟩
  intro uIn V0 hu huIn hV0 hV B F O r phi hO hr hp hSOL
  have h := hIn51 uIn V0 hu huIn hV0 hV B F O r phi hO hr hp
  dsimp only
  intro u phiZero huCut
  exact covCutplus_on_any_background hn hkappa hCE (hu.trans hUk) h hSOL hΛ hV0
    (u := u) (phiZero := phiZero) huCut

/-- Graph node COV-CUT0 (COVERING L.232–238): all zero-cutoff conclusions on the
supplied source-limit background, with the datum, inverse and development maps
identified on their physical domains. IN51, RPOS, DATA and MAIN are derived. -/
theorem covCut0_on_any_source_limit
    (n : ℕ) (hn : 4 ≤ n) (Λ kappa C_H : ℝ)
    (hΛ : Λ < 0) (hkappa : 0 < kappa) (hCH : 1 ≤ C_H) :
    ∃ U Vstar CE : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < CE ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∀ (B : ExteriorBackground 3 n Λ kappa C_H uIn) (F : ExteriorAuxiliaryFamily B V0)
      (O r phi : ℝ × ℝ → ℝ),
    localCkLimit 3 uIn V0 F.lapse O →
    localCkLimit 4 uIn V0 F.radius r →
    localCkLimit 3 uIn V0 F.scalar phi →
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) O r phi ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n O) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => phi (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) O r (u, b0VGamma n u) = 0 ∧
        phi (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) →
    let k1 := min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
    let Vsharp := min (k1 * V0 / 2) V0
    let Vflat := Vsharp / 2
    ∀ {u : ℝ}
    {phiZero : ℝ → ℝ} (inverseF : ℝ → ℝ) (D : ℝ → Set (ℝ × ℝ)) (Om rm psi : ℝ → ℝ × ℝ → ℝ)
    (_hu : u ∈ Ico uIn 0)
    (_hDatum : EqOn phiZero (initialScalar n u V0 r phi) (Icc 0 (r (u, V0))))
    (_hInverse : EqOn inverseF (Function.invFunOn (gaugeF u r) (Icc (b0VGamma n u) V0))
      (Icc 0 (2 * r (u, V0))))
    (_hGauge : ∀ W ∈ Ioc 0 V0,
      D W = gaugeD (r (u, W)) (2 * r (u, 0)) ∧
      EqOn (Om W) (gaugeLapse n u V0 O r) (D W) ∧
      EqOn (rm W) (gaugeRadius n u V0 r) (D W) ∧
      EqOn (psi W) (gaugeScalar n u V0 r phi) (D W)),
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
  obtain ⟨U, Vstar, CE, hU, hVs, hCE, hUk, hIn51⟩ :=
    b0In51_on_any_source_limit n hn Λ kappa C_H hΛ hkappa hCH
  refine ⟨U, Vstar, CE, hU, hVs, hCE, ?_⟩
  intro uIn V0 hu huIn hV0 hV B F O r phi hO hr hp hSOL
  have h := hIn51 uIn V0 hu huIn hV0 hV B F O r phi hO hr hp
  dsimp only
  intro u phiZero inverseF D Om rm psi huCut hDatum hInverse hGauge
  exact covCut0_on_any_background hn hkappa hCE (hu.trans hUk) h hSOL hΛ hV0
    (u := u) (phiZero := phiZero) inverseF D Om rm psi huCut hDatum hInverse hGauge

/-- Graph node COV-ROOT (COVERING L.335–346): all six source clauses with
B0-IN51, B0-RPOS, B0-MAIN and BP-EXIST-lam derived on the supplied
background realizing the source exterior limit.
The remaining branch and covering gauge inputs keep their full source contracts. -/
theorem covRoot_on_any_source_limit_of_inputs
    (n : ℕ) (hn : 4 ≤ n) (Λ kappa C_H : ℝ)
    (hΛ : Λ < 0) (hkappa : 0 < kappa) (hCH : 1 ≤ C_H) :
    ∃ U Vstar CE : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < CE ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∀ (B : ExteriorBackground 3 n Λ kappa C_H uIn) (F : ExteriorAuxiliaryFamily B V0)
      (O r phi : ℝ × ℝ → ℝ),
    localCkLimit 3 uIn V0 F.lapse O →
    localCkLimit 4 uIn V0 F.radius r →
    localCkLimit 3 uIn V0 F.scalar phi →
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) O r phi ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n O) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => phi (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) O r (u, b0VGamma n u) = 0 ∧
        phi (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) →
    ∀ {eta Cd Cc epsMG : ℝ}
    (eps epsStar : ℝ → ℝ)
    (negativeDatum : ℝ → ℝ → ℝ → ℝ) (phiZero : ℝ → ℝ → ℝ)
    (scalar : ℝ → ℝ → ℝ × ℝ → ℝ) (xi : ℝ → ℝ → ℝ → ℝ)
    (inverseF inversef : ℝ → ℝ → ℝ) (sourceCutoffs : ℝ → Set ℝ)
    (D0 : ℝ → ℝ → Set (ℝ × ℝ)) (O0 r0 psi0 : ℝ → ℝ → ℝ × ℝ → ℝ)
    (hDatum : ∀ u ∈ Ioo uIn 0,
      EqOn (phiZero u) (initialScalar n u V0 r phi) (Icc 0 (r (u, V0))))
    (hGauge : ∀ u ∈ Ioo uIn 0, ∀ W ∈ Ioc 0 V0,
      D0 u W = gaugeD (r (u, W)) (2 * r (u, 0)) ∧
      EqOn (O0 u W) (gaugeLapse n u V0 O r) (D0 u W) ∧
      EqOn (r0 u W) (gaugeRadius n u V0 r) (D0 u W) ∧
      EqOn (psi0 u W) (gaugeScalar n u V0 r phi) (D0 u W)),
    let k1 := min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2))
    let Vsharp := min (k1 * V0 / 2) V0
    let Vflat := Vsharp / 2
    ∀ (hBN_DEF : ∀ u ∈ Ioo uIn 0,
      eps u = CovRootB.epsilon (Elem.eps1 u)
        (kappa * Vsharp * |u| ^ (2 * eta) / (16 * Cd))
        (kappa * Vflat * |u| ^ eta / (8 * Cc)) (epsStar u) epsMG
        (1 / Real.logb 2 (1 / R1fu287.r1fU_UF Λ hΛ (b0c n)
          (by have h := (b0Par_c_sq_mem n hn).1.1; linarith)
          (b0Par_c_sq_mem n hn).1.2)) ∧ 0 < eps u ∧
      (∀ lam ∈ Ioo (-eps u) 0, ∀ rho ∈ Icc 0 (r (u, Vflat)),
        negativeDatum u (-lam) rho = scalar u (-lam) (u, xi u (-lam) rho)) ∧
      (∀ rho ∈ Icc 0 (r (u, Vflat)), phiZero u rho = phi (u, inverseF u (2 * rho))) ∧
      ∀ cutoff ∈ sourceCutoffs u, eps u ≤ cutoff)
    (hBN_REG : ∀ u ∈ Ioo uIn 0,
      (∀ lam ∈ Ioc (-eps u) 0,
        ContDiffOn ℝ 3 (CovRootB.family (negativeDatum u) (phiZero u) (r (u, 0)) lam) (Icc 0 (r (u, Vflat)))) ∧
      (∃ M : ℝ, ∀ lam ∈ Ioc (-eps u) 0, ∀ k ≤ 3, ∀ x ∈ Icc 0 (r (u, Vflat)),
        |iteratedDerivWithin k (CovRootB.family (negativeDatum u) (phiZero u) (r (u, 0)) lam)
          (Icc 0 (r (u, Vflat))) x| ≤ M) ∧
      (∀ lam₀ ∈ Ioo (-eps u) 0, ∀ k ≤ 2,
        TendstoUniformlyOn
          (fun lam => iteratedDerivWithin k (CovRootB.family (negativeDatum u) (phiZero u) (r (u, 0)) lam)
            (Icc 0 (r (u, Vflat))))
          (iteratedDerivWithin k (CovRootB.family (negativeDatum u) (phiZero u) (r (u, 0)) lam₀) (Icc 0 (r (u, Vflat))))
          (𝓝[Ioc (-eps u) 0] lam₀) (Icc 0 (r (u, Vflat)))) ∧
      (∀ k ≤ 2,
        TendstoUniformlyOn
          (fun lam => iteratedDerivWithin k (CovRootB.family (negativeDatum u) (phiZero u) (r (u, 0)) lam)
            (Icc 0 (r (u, Vflat))))
          (iteratedDerivWithin k (CovRootB.family (negativeDatum u) (phiZero u) (r (u, 0)) 0) (Icc 0 (r (u, Vflat))))
          (𝓝[Ioc (-eps u) 0] 0) (Icc 0 (r (u, Vflat)))))
    (hCOV_GAUGE : ∀ u ∈ Ioo uIn 0,
      let F := fun V => 2 * r (u, V)
      let f := fun t => F (b0VGamma n t)
      let Psi := fun p : ℝ × ℝ => (f p.1, F p.2)
      let Pin := b0P n u Vflat
      let I := Icc (b0VGamma n u) Vflat
      DoubleNull.IsIncrDiffeoOn 4 F (inverseF u) I (Icc 0 (2 * r (u, Vflat))) ∧
      DoubleNull.IsIncrDiffeoOn 4 f (inversef u) (Ico u 0) (Ico 0 (2 * r (u, 0))) ∧
      ContDiffOn ℝ ⊤ f (Ico u 0) ∧ ContDiffOn ℝ ⊤ (inversef u) (Ico 0 (2 * r (u, 0))) ∧
      (∀ t ∈ Ico u 0, 1 ≤ derivWithin f (Ico u 0) t) ∧
      derivWithin f (Ico u 0) u = 1 ∧
      D0 u Vflat = domainOfDependence (r (u, Vflat)) ∩ {p | p.1 < 2 * r (u, 0)} ∧
      Psi '' Pin = D0 u Vflat ∧
      Psi '' ({u} ×ˢ I) = initialCone (r (u, Vflat)) ∧
      (∀ v ∈ Icc 0 (2 * r (u, Vflat)), r0 u Vflat (0, v) = v / 2) ∧
      Psi '' (Pin ∩ {p | p.2 = b0VGamma n p.1}) = D0 u Vflat ∩ centerLine ∧
      Psi (0, 0) = (2 * r (u, 0), 2 * r (u, 0)) ∧
      Psi '' (Pin ∩ {p | p.2 = 0}) = D0 u Vflat ∩ {p | p.2 = 2 * r (u, 0)} ∧
      Psi '' ({0} ×ˢ Icc 0 Vflat) = {2 * r (u, 0)} ×ˢ Icc (2 * r (u, 0)) (2 * r (u, Vflat)) ∧
      (∀ p ∈ D0 u Vflat,
        O0 u Vflat p = O ((inversef u) p.1, (inverseF u) p.2) /
          (derivWithin f (Ico u 0) ((inversef u) p.1) *
            derivWithin F I ((inverseF u) p.2)) ∧
        r0 u Vflat p = r ((inversef u) p.1, (inverseF u) p.2) ∧
        psi0 u Vflat p = phi ((inversef u) p.1, (inverseF u) p.2)) ∧
      ContDiffOn ℝ 3 (O0 u Vflat) (D0 u Vflat) ∧ ContDiffOn ℝ 4 (r0 u Vflat) (D0 u Vflat) ∧
      ContDiffOn ℝ 3 (psi0 u Vflat) (D0 u Vflat) ∧
      ∀ t ∈ Ico u 0,
        (∫ σ in f t..(2 * r (u, 0)), Real.sqrt (O0 u Vflat (σ, σ))) = |t| ∧
        psi0 u Vflat (f t, f t) = -Real.sqrt ((2 * n - 1) / (2 * n)) * Real.log (-t) ∧
        psi0 u Vflat (f t, f t) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
          Real.log (∫ σ in f t..(2 * r (u, 0)), Real.sqrt (O0 u Vflat (σ, σ))))
    (hBN13 : ∀ u ∈ Ioo uIn 0, ∀ lam ∈ Ioo (-eps u) 0,
      (∃ (D : Set (ℝ × ℝ)) (Om rm psim : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (r (u, Vflat))
          (CovRootB.family (negativeDatum u) (phiZero u) (r (u, 0)) lam) D Om rm psim) ∧
      ∀ (D : Set (ℝ × ℝ)) (Om rm psim : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (r (u, Vflat))
          (CovRootB.family (negativeDatum u) (phiZero u) (r (u, 0)) lam) D Om rm psim →
        D = domainOfDependence (r (u, Vflat)))
    (hCOV_ROOT_trappedSpacelike : ∀ u ∈ Ioo uIn 0, ∀ lam ∈ Ioo 0 (eps u),
      ∀ (D : Set (ℝ × ℝ)) (Om rm psim : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (r (u, Vflat))
          (CovRootB.family (negativeDatum u) (phiZero u) (r (u, 0)) lam) D Om rm psim →
        HasTrappedCircle D rm ∧ HasSpacelikeOnlySingularity (r (u, Vflat)) D rm),
    ∃ r₀ > 0, ∀ rIn ∈ Ioo 0 r₀, ∃ ε > 0, ∃ φ : ℝ → ℝ → ℝ,
      DataFamilyRegularity ε rIn φ ∧
      (∀ lam ∈ Ioo (-ε) ε, ∃ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ) ∧
      (∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ 0) D Ω2 r ψ → IsLocallyNaked rIn D r) ∧
      (∀ lam ∈ Ioo (-ε) 0, ∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ → ¬ FormsSingularity rIn D) ∧
      (∀ lam ∈ Ioo 0 ε, ∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ →
            HasTrappedCircle D r ∧ HasSpacelikeOnlySingularity rIn D r) ∧
      (∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ 0) D Ω2 r ψ →
            ∃ b ∈ centerEndpoint D, ∀ s : ℝ, (s, s) ∈ D →
              ψ (s, s) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
                Real.log (∫ σ in s..b.1, Real.sqrt (Ω2 (σ, σ)))) := by
  obtain ⟨U, Vstar, CE, hU, hVs, hCE, hUk, hIn51⟩ :=
    b0In51_on_any_source_limit n hn Λ kappa C_H hΛ hkappa hCH
  refine ⟨U, Vstar, CE, hU, hVs, hCE, ?_⟩
  intro uIn V0 hu huIn hV0 hV B F O r phi hO hr hp hB0SOL
  have hB0IN51 := hIn51 uIn V0 hu huIn hV0 hV B F O r phi hO hr hp
  have hsmall := hu.trans hUk
  intro eta Cd Cc epsMG eps epsStar negativeDatum phiZero scalar xi inverseF inversef
    sourceCutoffs D0 O0 r0 psi0 hDatum hGauge
  dsimp only
  intro hBN_DEF hBN_REG hCOV_GAUGE hBN13 hCOV_ROOT_trappedSpacelike
  have hex := B0ChainB.b0Extpos_of_inputs hn kappa CE hkappa hCE hsmall hB0IN51
  have hRpos := b0Rpos_on_any_background hn hΛ hV0 hB0SOL hex ⟨le_rfl, huIn⟩
  have hMain (u : ℝ) (hu : u ∈ Ioo uIn 0) :=
    b0Main_on_any_background hn hΛ hV0 hB0SOL hex ⟨hu.1.le, hu.2⟩
      (radius := fun W => r (u, W)) (fun _ _ => rfl) (hDatum u hu) (hGauge u hu)
  refine CovRootB.covRoot_atSourceCutoffs_of_inputs hn hkappa hCE hsmall hB0IN51
    hΛ huIn hV0 eps epsStar negativeDatum phiZero scalar xi inverseF inversef sourceCutoffs
    D0 O0 r0 psi0 hRpos hBN_DEF hBN_REG ?_ hCOV_GAUGE hBN13 ?_
    hCOV_ROOT_trappedSpacelike
  · intro u hu W hW
    obtain ⟨hpos, hreg, hD, hmax, hall, hproper, hexp, hfirst, hbd, hsing,
      hcentral, hne, hO, hr, hphi, _⟩ := hMain u hu W hW
    exact ⟨hpos, hreg, hD, hmax, hall, hproper, hexp, hfirst, hbd, hsing,
      hcentral, hne, hO, hr, hphi⟩
  · intro u hu lam
    have hFlat := (CovRootB.covFixedWidths (n := n) hkappa hCE hV0).2.2.2.2.2
    obtain ⟨hpos, hreg, hD, hmax, _, _, _, hfirst, _, _, _, hne, _⟩ :=
      hMain u hu _ ⟨hFlat.1, hFlat.2.le⟩
    have hzero : (0, 0) ∈ D0 u _ := hmax.1.2.2.2.2.1 ⟨rfl, le_rfl, by linarith⟩
    rw [hD] at hzero
    have hv : 0 < 2 * r (u, 0) := hzero.2
    have hcut := lt_of_le_of_ne hfirst.1.1.2.2 (fun he => hne (Prod.ext he he))
    have hfam : Bpx292.phiLam (phiZero u) (2 * r (u, 0)) lam =
        BpTheta2.family (phiZero u) (r (u, 0)) lam := by
      unfold Bpx292.phiLam BpTheta2.family
      rw [show 2 * r (u, 0) / 2 = r (u, 0) by ring]
    simpa only [hfam] using Bpx292.bpExistLam_background hv hcut hreg hmax.1 hD lam

end CriticalCollapse.B0Univ
