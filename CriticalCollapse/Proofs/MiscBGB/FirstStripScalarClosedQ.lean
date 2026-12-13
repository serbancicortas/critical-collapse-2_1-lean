module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarTransportRegularity
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarNormalized
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarForcing

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set NCData MeasureTheory

/-- IIF-PHI Q estimate on a closed characteristic (II-F-CLOSE section 4.4).
The actual frozen scalar difference supplies the unknown. Its continuity,
reflected derivative, normalized integrating factor and forcing equation
are proved from the two solutions. Inputs are only the explicit analytic
coefficient, energy and matching-data rows; they are not named complete
graph predecessors. The coefficient is independent of the segment. -/
theorem iifPhi_Q_on_closed_characteristic {n : ℕ} (hn : 4 ≤ n)
    {Lambda eps u w b U a theta Z H M D0 K L Db : ℝ}
    {D : Set (ℝ × ℝ)} {O r phi Oe re phie : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Lambda D O r phi)
    (hse : IsDoubleNullSolution 2 Lambda D Oe re phie)
    (hDense : D ⊆ closure (interior D))
    (hneg : ∀ p ∈ D, p.2 < 0)
    (hr : ∀ p ∈ D, r p ≠ 0) (hre : ∀ p ∈ D, re p ≠ 0)
    (hmu : ∀ p ∈ D, vEpsFactor n eps p.2 ≠ 0)
    (ha : a = 1-1/(2*(n:ℝ)))
    (hw : 0 < w) (hwb : w ≤ b) (hb : b ≤ 1)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ theta)
    (he : 0 ≤ eps) (he1 : eps ≤ 1)
    (hZ : 0 ≤ Z) (hM : 0 ≤ M) (hK : 0 ≤ K) (hL : 0 ≤ L) (hDb : 0 ≤ Db)
    (hWidth : b ≤ Z*U^((a+2)/(2*(n:ℝ))))
    (hLog : (1+Real.log (1/U))+1-Real.log b ≤ H*U^(-theta))
    (hSegment : ∀ t ∈ Icc w b, (u,-t) ∈ D)
    (hRadius : ∀ t ∈ Icc w b, U/4 ≤ re (u,-t) ∧ re (u,-t) ≤ 5*U/4) :
    let P := differenceV D n eps phie (fun p => (1-eps)*phi p)
    let Q := differenceU D phie (fun p => (1-eps)*phi p)
    let Ae := fun p => partialU D re p/re p
    let Ab := fun p => partialU D r p/r p
    let Bc := fun p => partialV D re p/re p
    let Bb := fun p => partialV D r p/r p
    (hFlux : (∫ t in w..b, (P (u,-t))^2) ≤ M*eps^2*U^(a*(a+1)+a-1-4*theta)) →
    (hData : |Q (u,-b)| ≤ D0*eps*U^((a-1)/2-2*theta)) →
    (hCoefficients : ∀ t ∈ Icc w b,
      let p := (u,-t)
      let ell := 1+Real.log (1/U)-Real.log t
      |Ae p*(vEpsFactor n eps p.2)⁻¹| ≤ L*U⁻¹ ∧
      |Ae p*(vEpsFactor n eps p.2)⁻¹-Ab p| ≤ K*eps*U⁻¹*ell ∧
      |Bc p-Bb p| ≤ K*eps*U⁻¹*(U^(a+2)+t^(2*n-1))*ell ∧
      |partialU D phi p| ≤ Db*U⁻¹ ∧
      |partialV D phi p| ≤ Db*(t^(n-1)*U^(-1/2:ℝ)+U^(a+1))) →
    |Q (u,-w)| ≤ (Real.sqrt 5*D0+(Real.sqrt 5/2*L)*(Real.sqrt Z*Real.sqrt M)+
      (Real.sqrt 5/2*(K*Db))*(Z^n*H+2*(Z*H)+Z^(2*n)*H))*
        eps*U^((a-1)/2-2*theta) := by
  intro P Q Ae Ab Bc Bb hFlux hData hCoefficients
  let H0 := fun p => -Ae p*(vEpsFactor n eps p.2)⁻¹*P p-(1-eps)*
    ((Ae p*(vEpsFactor n eps p.2)⁻¹-Ab p)*partialV D phi p+(Bc p-Bb p)*partialU D phi p)
  let F := fun t => -H0 (u,-t)
  obtain ⟨hR,hQ,hP,hF,hDR,hDQ,hEq⟩ := firstStrip_scalar_outgoing_transport
    hs hse hDense hneg hr hre hmu hwb hSegment
  apply iifPhi_Q_from_sqrt_transport hn ha hw hwb hb hU hU1 ht he hZ hM
    (mul_nonneg hK hDb) hL hWidth hLog hRadius hR hQ hP hF hDR hDQ
    (fun t htI => hEq t ⟨htI.1.le,htI.2.le⟩) hFlux hData
  intro t htI
  obtain ⟨hA,hC,hD,hPhiU,hPhiV⟩ := hCoefficients t htI
  have ht0 : 0 < t := hw.trans_le htI.1
  have ht1 : t ≤ 1 := htI.2.trans hb
  have hell : 0 ≤ 1+Real.log (1/U)-Real.log t := by
    have h₁ := Real.log_nonneg ((one_le_div hU).2 hU1)
    have h₂ := Real.log_nonpos ht0.le ht1
    linarith only [h₁,h₂]
  have hProfiles := iifPhi_Q_force_profiles hU he he1 (by positivity : 0 ≤ t^(2*n-1))
    hell hK hA hC hD hPhiU hPhiV (P := P (u,-t)) (F := H0 (u,-t)) (by dsimp [H0]; ring)
  simpa only [abs_neg] using hProfiles

end CriticalCollapse.MiscBGB
