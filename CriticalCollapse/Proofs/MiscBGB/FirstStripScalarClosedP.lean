module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarTransportRegularity
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarIncoming
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarForcing

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set NCData MeasureTheory

/-- IIF-PHI radius factors (II-F-CLOSE section 4.2).
The actual quarter-radius range gives uniform square-root endpoint
factors for both orientations of the characteristic integral. -/
theorem firstStrip_quarter_radius_sqrt {U r : ℝ} (hU : 0 < U)
    (hr : U/4 ≤ r) (hr' : r ≤ 5*U/4) :
    (1/2:ℝ)*U^(1/2:ℝ) ≤ Real.sqrt r ∧ Real.sqrt r ≤ 2*U^(1/2:ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  constructor
  · have hh := Real.sqrt_le_sqrt (show U ≤ 4*r by linarith only [hr])
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at hh
    norm_num only [show Real.sqrt (4:ℝ) = 2 by norm_num] at hh
    linarith only [hh]
  · have hh := Real.sqrt_le_sqrt (show r ≤ 4*U by linarith only [hr',hU])
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at hh
    norm_num only [show Real.sqrt (4:ℝ) = 2 by norm_num] at hh
    exact hh

/-- IIF-PHI P estimate on a closed characteristic (II-F-CLOSE section 4.5).
The weighted transport derivative, continuity and integrability are
consequences of the solution equations. The analytic coefficient rows,
Q bound and matching datum produce the refined outgoing-logarithm
estimate; none is presented as a complete graph predecessor. -/
theorem iifPhi_P_on_closed_characteristic
    {n : ℕ} {Lambda eps V s U a theta W Y ell Z g G A B D0 : ℝ}
    {D : Set (ℝ × ℝ)} {O r phi Oe re phie : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Lambda D O r phi)
    (hse : IsDoubleNullSolution 2 Lambda D Oe re phie)
    (hDense : D ⊆ closure (interior D))
    (hneg : ∀ p ∈ D, p.2 < 0)
    (hr : ∀ p ∈ D, r p ≠ 0) (hre : ∀ p ∈ D, 0 < re p)
    (hmu : ∀ p ∈ D, vEpsFactor n eps p.2 ≠ 0)
    (hs0 : 0 < s) (hsU : s ≤ U) (hU1 : U ≤ 1)
    (ha : 7/8 ≤ a) (ht : 0 ≤ theta) (ht8 : theta ≤ 1/8)
    (he : 0 ≤ eps) (he1 : eps ≤ 1) (hEll : 1 ≤ ell)
    (hZ : 0 ≤ Z) (hW : 0 ≤ W) (hY : 0 ≤ Y)
    (hg : 0 ≤ g) (hG : 1/2+theta ≤ G)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD0 : 0 ≤ D0)
    (hWidthUpper : Y ≤ W*Z*U^g) (hWidthLower : Y ≤ W*Z*s^G)
    (hSegment : ∀ x ∈ Icc s U, (-x,V) ∈ D)
    (hRadius : ∀ x ∈ Icc s U, x/4 ≤ re (-x,V) ∧ re (-x,V) ≤ 5*x/4) :
    let q := (a-1)/2-2*theta
    let P := differenceV D n eps phie (fun p => (1-eps)*phi p)
    let Q := differenceU D phie (fun p => (1-eps)*phi p)
    let Ae := fun p => partialU D re p/re p
    let Be := fun p => vEpsFactor n eps p.2*partialV D re p/re p
    let Ab := fun p => partialU D r p/r p
    let Bb := fun p => partialV D r p/r p
    (hData : |P (-s,V)| ≤ D0*eps*(s^(a+1-2*theta)+ell*W*s^(-1/2:ℝ))) →
    (hCoefficients : ∀ x ∈ Icc s U,
      let p := (-x,V)
      |Be p| ≤ A*(x^(a+1)+Y*x^(-1:ℝ)) ∧
      |Ae p-Ab p| ≤ A*eps*x^(a-theta) ∧
      |Be p-Bb p| ≤ A*eps*(x^(a+1-theta)+Y*x^(-1-theta)) ∧
      |Q p| ≤ B*eps*x^q ∧
      |partialV D phi p| ≤ A*(W*x^(-1/2:ℝ)+x^(a+1)) ∧
      |partialU D phi p| ≤ A*x^(-1:ℝ)) →
    |P (-U,V)| ≤ 2*(2*D0+(A*B+A*A)*
      ((a+5/2+q)⁻¹+Z*(q+1/2)⁻¹+(a+1-theta)⁻¹+
        (2*a+5/2-theta)⁻¹+(a+3/2-theta)⁻¹+Z*(1/2+theta)⁻¹))*
      eps*(U^(a+1-2*theta)+ell*W*U^(-1/2:ℝ)) := by
  intro q P Q Ae Be Ab Bb hData hCoefficients
  let F := fun x => -(Real.sqrt (re (-x,V))/2)*
    (-Be (-x,V)*Q (-x,V)+(-(1-eps))*
      ((Ae (-x,V)-Ab (-x,V))*partialV D phi (-x,V)+
        (Be (-x,V)-Bb (-x,V))*partialU D phi (-x,V)))
  obtain ⟨hCont,hFCont,hDeriv⟩ := firstStrip_scalar_incoming_transport hs hse hDense hneg hr hre hmu hsU hSegment
  have hsRange := firstStrip_quarter_radius_sqrt hs0 (hRadius s ⟨le_rfl,hsU⟩).1
    (hRadius s ⟨le_rfl,hsU⟩).2
  have hURange := firstStrip_quarter_radius_sqrt (hs0.trans_le hsU) (hRadius U ⟨hsU,le_rfl⟩).1
    (hRadius U ⟨hsU,le_rfl⟩).2
  have hResult := iifPhi_P_incoming_variation hs0 hsU hU1 ha ht ht8 he hEll hZ hW hY hg hG
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) ≤ 2) hD0
    (by positivity : 0 ≤ A*B+A*A) hWidthUpper hWidthLower hURange.1 hsRange.2
    hCont hDeriv (hFCont.intervalIntegrable_of_Icc hsU) hData
  have hBound : ∀ x ∈ Icc s U,
      |F x| ≤ (A*B+A*A)*eps*
        ((x^(a+3/2+q)+Y*x^(q-1/2))+
          (W*x^(a-theta)+x^(2*a+3/2-theta)+x^(a+1/2-theta)+Y*x^(-(3/2)-theta))) := by
    intro x hx
    have hx0 := hs0.trans_le hx.1
    obtain ⟨hBe,hAe,hBdiff,hQ,hPhiV,hPhiU⟩ := hCoefficients x hx
    have hRange := firstStrip_quarter_radius_sqrt hx0 (hRadius x hx).1 (hRadius x hx).2
    have hNorm : Real.sqrt (re (-x,V))/2 ≤ 1*x^(1/2:ℝ) := by linarith only [hRange.2]
    have hProfiles := iifPhi_P_force_profiles hx0 he he1 hW hY hA hB (by norm_num : (0:ℝ) ≤ 1)
      (by positivity : 0 ≤ Real.sqrt (re (-x,V))/2) hNorm hBe hAe hBdiff hQ hPhiV hPhiU rfl
    simpa only [F,sub_eq_add_neg,neg_mul,abs_neg,one_mul] using hProfiles
  simpa only [one_div,inv_inv] using hResult hBound

end CriticalCollapse.MiscBGB
