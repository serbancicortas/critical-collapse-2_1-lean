module

public import CriticalCollapse.Proofs.Rij276.WaveDifference
public import CriticalCollapse.Proofs.GarfProv.Bridge
public import CriticalCollapse.Proofs.RrChainC.Bondi
public import CriticalCollapse.Proofs.RrChainA.SignedRegionILapseSource

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter DoubleNull Elem GammaCe Gt36 NCData Ri211 RrChainA RrChainC Rrx294
open scoped Topology

set_option autoImplicit false

/-- I-3, the wave equation for the scalar error in the frozen Region I
coordinates. The source consists of the radius error and the Garfinkle scalar. -/
theorem rrF1RI_scalarForcing {G : Set (ℝ × ℝ)} {Λ ce : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ G Ω r φ)
    (hG : G ⊆ GarfExact.D0) :
    let rError := fun p => r p-garfinkleR p
    let φError := fun p => φ p-garfinklePhi ce p
    ∀ p ∈ G, p.1 < p.2 →
      2*r p*partialU G (partialV G φError) p+
          partialU G r p*partialV G φError p+partialV G r p*partialU G φError p =
        -(rError p/(2*garfinkleR p)+partialU G rError p)*partialV G (garfinklePhi ce) p+
          (rError p/(2*garfinkleR p)-partialV G rError p)*partialU G (garfinklePhi ce) p := by
  intro rError φError p hp hOff
  have hGarf := GarfExact.garfExact_solution ce 2 le_rfl
  have hPhi := (GarfProv.phi_eq ce).mono hG
  have hError : EqOn φError (fun q => φ q-GarfExact.phi ce q) G :=
    fun q hq => congrArg (φ q - ·) (hPhi hq)
  have hErrorV : EqOn (partialV G φError)
      (partialV G (fun q => φ q-GarfExact.phi ce q)) G :=
    fun _ hq => partialV_congr hError hq
  have hGarfV := Model2.partialV_subset hG hs.2.1 hp
    (hGarf.2.2.2.2.1.differentiableOn (by norm_num) p (hG hp))
  have hGarfU := Model2.partialU_subset hG hs.2.1 hp
    (hGarf.2.2.2.2.1.differentiableOn (by norm_num) p (hG hp))
  have hrU : partialU G garfinkleR p = -(1/2) := by
    change partialU G GarfExact.radius p = -(1/2)
    simpa [GarfExact.Jet] using partialU_eq_of_hasFDerivWithinAt
      (GarfExact.garfExact_radius_jet p).hasFDerivWithinAt (hs.2.1 p hp)
  have hrV : partialV G garfinkleR p = 1/2 := by
    change partialV G GarfExact.radius p = 1/2
    simpa [GarfExact.Jet] using partialV_eq_of_hasFDerivWithinAt
      (GarfExact.garfExact_radius_jet p).hasFDerivWithinAt (hs.2.1 p hp)
  have dr := hs.2.2.2.1.differentiableOn (by norm_num) p hp
  have drG : DifferentiableWithinAt ℝ garfinkleR G p :=
    (GarfExact.garfExact_radius_jet p).hasFDerivWithinAt.differentiableWithinAt
  have h := Rij276.rr63aC1_differenceWave (c := ce) (LocRi191.gtContU_solution_two hs) hG hp hOff
  rw [partialU_congr hErrorV hp, hErrorV hp, partialU_congr hError hp, h]
  unfold Rij276.scalarForcing
  rw [partialU_congr hPhi hp, partialV_congr hPhi hp, hGarfU, hGarfV]
  change _ = -((r p-garfinkleR p)/(2*garfinkleR p)+
    partialU G (fun q => r q-garfinkleR q) p)*_+
    ((r p-garfinkleR p)/(2*garfinkleR p)-partialV G (fun q => r q-garfinkleR q) p)*_
  rw [partialU_sub (hs.2.1 p hp) dr drG, partialV_sub (hs.2.1 p hp) dr drG, hrU, hrV]
  simp only [garfinkleR, GarfExact.radius]
  ring

/-- I-5 and I-8, cancellation on the Region I carrier for every
radial iterate. The exponential Jacobian is nonzero everywhere. -/
theorem rrF1RI_bondiCancellation {G : Set (ℝ × ℝ)} {Ω r : ℝ × ℝ → ℝ}
    (H : ℝ → ℝ) :
    let J := fun p : ℝ × ℝ => Real.exp (-H p.2)
    (∀ p ∈ G, (J p*Ω p)/(J p*partialV G r p) = bondiGamma G Ω r p) ∧
    ∀ (f : ℝ × ℝ → ℝ) (k : ℕ),
      EqOn ((radialOperatorInChart G J r)^[k] f) ((radialOperator G r)^[k] f) G := by
  intro J
  have hJ (p : ℝ × ℝ) : J p ≠ 0 := (Real.exp_pos _).ne'
  exact ⟨fun p _ => (rrF1Ch_bondiQuotients (ru := 0) (hJ p)).1,
    fun _ k => rrF1Ch_radialIterates (fun p _ => hJ p) k⟩

/-- Sharp failure of the uncorrected lapse bound at the inherited
RR-F1-L1 cone cutoff and any smaller cone cutoff. -/
theorem rrF1RI_uncorrectedLapseSharpness {n : ℕ} {Λ U : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hU : U ≤ (rrF1L1_source hn hΛ).choose_spec.2.choose) :
    ∀ N > 0, ∀ᶠ eps : ℝ in 𝓝[>] 0, ∀ c uIn : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) → uIn ∈ Ico (-U) 0 →
      let a := uEps eps
      let z := epsilonSeam c Λ eps
      let ce := cEps c eps
      ∀ D : NonCollapsingSolutionData a z eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
        N*D.radiusEps (a,z)*|a|^(ce^2+1/2)*|z|^(-ce^2-1/2) <
          |derivWithin (fun v => Real.log (D.OmegaEpsSq (a,v))-
            Real.log (garfinkleGamma ce (a,v)/2)) (Icc a z) z| := by
  intro N hN
  filter_upwards [(rrF1L1_source hn hΛ).choose_spec.2.choose_spec.2.choose_spec.2.2.2 N hN]
    with eps hSharp
  intro c uIn hc hu
  exact hSharp c uIn hc hu.2 (by rw [abs_of_neg hu.2]; linarith only [hu.1, hU])

end CriticalCollapse.Cond
