module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripCoveredScalar
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPastCover
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPastEnergyIdentities
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPastEnergyContinuity

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set MeasureTheory NCData Elem Geom DoubleNull

/-- RR-64-B1, RR64B-CLOSE §§3.1–3.4. The actual perturbed scalar error
obeys both exact moving-curve energy identities on the already covered
mixed past, with the physical radius and matching traces of that
development. -/
theorem firstStrip_coveredEnergy {c Λ eps uIn : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hIn : uIn < uEps eps)
    (ha₀ : 3/4 ≤ (cEps c eps)^2) (ha : (cEps c eps)^2 < 1)
    {P D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hOpen : ∃ O, IsOpen O ∧ D = O ∩ P) (hPast : IsBPast P D) :
    let t := uEps eps
    let d := cEps c eps
    let b := 1-d^2
    let m := 1/(2*b)
    let S := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
    let B := S ∩ D
    let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
    let T := F '' B
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let θC := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
      partialV D φ (uCurve d Λ v,v)/partialV D r (uCurve d Λ v,v)
    let φC := fun u => φ (u,vCurve d Λ u)
    let Φ := phiA d Λ θC φC ∘ w
    let ψ := fun q => φ (w q)-Φ q
    let rW := r ∘ w
    let φW := φ ∘ w
    let J := fun q : ℝ × ℝ => 2*m*|q.2|^(2*m-1)
    let κ := m*(4:ℝ)^(-2*d^2)*|Λ| *(d^2+2)⁻¹
    let C := fun q : ℝ × ℝ => |q.1|⁻¹*J q+κ*|q.1|^(d^2+1)
    let Fa := fun q : ℝ × ℝ =>
      2*partialU T (partialV T Φ) q-|q.1|⁻¹*partialV T Φ q+C q*partialU T Φ q
    let β := 2-alphaC d
    let K := (curveCoeffEps c Λ eps)^b
    let VC := fun x : ℝ => -(K*|x|^β)
    let uC := fun W : ℝ => -(|W|/K)^(1/β)
    let f := partialU T ψ
    let g := partialV T ψ
    let G := fun q => -Fa q-(partialU T rW q/rW q+|q.1|⁻¹)*partialV T φW q-
      (partialV T rW q/rW q-2*J q*dvRA d Λ (w q)/|q.1|)*partialU T φW q
    S ⊆ P →
    (∀ u ∈ Icc uIn t, (u,vCurve d Λ u) ∈ D ∧
      0 < r (u,vCurve d Λ u) ∧ 0 < partialV D r (u,vCurve d Λ u)) →
    (∀ q ∈ B, 0 < r q) →
    ∀ p ∈ T,
      ((∫ W in VC p.1..p.2, g (p.1,W)^2-g (uC W,W)^2) =
        ∫ W in VC p.1..p.2, ∫ u in p.1..uC W,
          -|u|⁻¹*g (u,W)^2+C (u,W)*f (u,W)*g (u,W)-G (u,W)*g (u,W)) ∧
      ((∫ u in p.1..uC p.2, |u|^(d^2)*(f (u,p.2)^2-f (u,VC u)^2)) =
        ∫ u in p.1..uC p.2, ∫ W in VC u..p.2,
          |u|^(d^2)*(-C (u,W)*f (u,W)^2+|u|⁻¹*f (u,W)*g (u,W)+G (u,W)*f (u,W))) := by
  intro t d b m S B F T w θC φC Φ ψ rW φW J κ C Fa β K VC uC f g G
    hSP hCurve hRad
  obtain ⟨_,hT,hCl,_,hψ⟩ :=
    firstStrip_coveredScalarRegularity hΛ he hIn ha₀ ha hSol hOpen hSP hCurve
  obtain ⟨_,_,_,_,hWave⟩ :=
    firstStrip_coveredWave hΛ he hIn ha₀ ha hSol hOpen hSP hCurve hRad
  have ht := uEps_neg he
  have hc := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hβ := (Riid288.curveC_exponents ha₀ ha).2.1
  obtain ⟨hK,_⟩ := firstStripPower_coefficient_uniform hΛ ha₀ ha
  let E := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ t ∧ VC p.1 ≤ p.2 ∧ p.2 ≤ VC t}
  have hE : F '' S = E := firstStripPower_eq_realFirstStrip hΛ hc ha ht
  have hTE : T ⊆ E := hE ▸ image_mono inter_subset_left
  exact firstStrip_pastEnergyIdentities (m := m) (a := d^2) (κ := κ)
    ht hK hβ hTE hT hCl (firstStrip_powerPastStable hΛ he ha₀ ha hPast hSP) hψ hWave

/-- RR-64-B1, RII-MAIN-GAPS §6.2. The actual normalized scalar
energies are continuous on the covered physical strip. Their
gradients and moving integration regions use its power image. -/
theorem firstStrip_coveredEnergyContinuity {c Λ eps uIn : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hIn : uIn < uEps eps)
    (ha₀ : 3/4 ≤ (cEps c eps)^2) (ha : (cEps c eps)^2 < 1)
    {P D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hOpen : ∃ O, IsOpen O ∧ D = O ∩ P) (hPast : IsBPast P D)
    (δ₁ δ₂ : ℝ) :
    let t := uEps eps
    let d := cEps c eps
    let b := 1-d^2
    let S := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
    let B := S ∩ D
    let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
    let T := F '' B
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let θC := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
      partialV D φ (uCurve d Λ v,v)/partialV D r (uCurve d Λ v,v)
    let φC := fun u => φ (u,vCurve d Λ u)
    let Φ := phiA d Λ θC φC ∘ w
    let ψ := fun q => φ (w q)-Φ q
    let β := 2-alphaC d
    let K := (curveCoeffEps c Λ eps)^b
    let VC := fun x : ℝ => -(K*|x|^β)
    let uC := fun W : ℝ => -(|W|/K)^(1/β)
    let f := partialU T ψ
    let g := partialV T ψ
    let Q := fun q : ℝ × ℝ =>
      {z : ℝ × ℝ | z.1 ∈ Icc q.1 (uC q.2) ∧ VC z.1 ≤ z.2 ∧ z.2 ≤ q.2}
    let A₁ := fun p : ℝ × ℝ =>
      ((∫ W in VC p.1..p.2, (g (p.1,W))^2) +
        (∫ q in Q p, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)))/|p.1|^δ₁
    let A₂ := fun p : ℝ × ℝ =>
      (∫ x in p.1..uC p.2, |x|^(d^2)*(f (x,p.2))^2)/|p.1|^δ₂
    S ⊆ P →
    (∀ u ∈ Icc uIn t, (u,vCurve d Λ u) ∈ D ∧
      0 < r (u,vCurve d Λ u) ∧ 0 < partialV D r (u,vCurve d Λ u)) →
    ContinuousOn (A₁ ∘ F) B ∧ ContinuousOn (A₂ ∘ F) B := by
  intro t d b S B F T w θC φC Φ ψ β K VC uC f g Q A₁ A₂ hSP hCurve
  obtain ⟨_,hT,_,_,hψ⟩ :=
    firstStrip_coveredScalarRegularity hΛ he hIn ha₀ ha hSol hOpen hSP hCurve
  have hTE : T ⊆ F '' S := image_mono inter_subset_left
  have hPastT := firstStrip_powerPastStable hΛ he ha₀ ha hPast hSP
  have hf : ContinuousOn f T := (contDiffOn_partialU (n := 1) hψ hT).continuousOn
  have hg : ContinuousOn g T := (contDiffOn_partialV (n := 1) hψ hT).continuousOn
  have hEnergy : ContinuousOn A₁ T ∧ ContinuousOn A₂ T :=
    firstStrip_pastEnergyContinuity (c := c) (uIn := uIn)
      (T := T) (f := f) (g := g) hΛ he ha₀ ha δ₁ δ₂ hTE hPastT hf hg
  have hb : 0 < b := sub_pos.mpr ha
  have hF : Continuous F := continuous_fst.prodMk
    (continuous_snd.neg.rpow_const (fun _ => Or.inr hb.le)).neg
  have hMap : MapsTo F B T := mapsTo_image F B
  have hFC : ContinuousOn F B := hF.continuousOn
  constructor
  · exact ContinuousOn.comp (s := B) (t := T) (f := F) (g := A₁) hEnergy.1 hFC hMap
  · exact ContinuousOn.comp (s := B) (t := T) (f := F) (g := A₂) hEnergy.2 hFC hMap

end CriticalCollapse.EpsChainB
