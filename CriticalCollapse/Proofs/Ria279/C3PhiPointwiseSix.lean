module

public import CriticalCollapse.Proofs.Ria279.C3PhiGOneIdentitySix
public import CriticalCollapse.Proofs.Ria279.C3PhiGroupsIdentitySix
public import CriticalCollapse.Proofs.Ria279.C3PhiWaveIdentitySix
public import CriticalCollapse.Proofs.Ria279.C3PhiSqrtJetsSix
public import CriticalCollapse.Proofs.Ria279.C3PhiHBoundsSix
public import CriticalCollapse.Proofs.Ria279.C3PhiGOneFive
public import CriticalCollapse.Proofs.Ria279.C3PhiGTwoFive
public import CriticalCollapse.Proofs.Ria279.C3PhiGThreeFive

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull Cont180 GarfExact Rij276

/-- Graph node RIB-C3PHI, Lemma P-G2 (RI-GAPS-B L276–303):
the actual twice differentiated weighted source has its singular weight
under precisely the listed pointwise source inputs. -/
theorem ribC3phi_PG2_pointwise6 {D : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) (hcl : ∀ q ∈ D, q ∈ closure (interior D))
    {p : ℝ × ℝ} (hp : p ∈ D) (hlt : p.1 < p.2) (hrp : 0 < r p)
    {U V X Z C0 C1 C2 CF CA CO COV COVV M J C3 : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U)
    (hRU : r p ≤ U) (hX : 0 ≤ X) (hZ : 0 ≤ Z)
    (hZT : Z ≤ X/V) (hsmall1 : (r p)^2*X ≤ 1) (hsmall2 : r p*U*Z*V ≤ 1)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hCF : 0 ≤ CF) (hCA : 0 ≤ CA) (hCO : 0 ≤ CO)
    (hCOV : 0 ≤ COV) (hCOVV : 0 ≤ COVV) (hM : 0 ≤ M) (hJ : 0 ≤ J) (hC3 : 0 ≤ C3)
    (hF : |scalarForcing D r c p| ≤ C0*(r p)^2*Z)
    (hFv : |partialV D (scalarForcing D r c) p| ≤ C1*r p*X/V)
    (hFvv : |partialV D (partialV D (scalarForcing D r c)) p| ≤ C2*X*U/V^2)
    (hf1 : |φ p-phi c p| ≤ CF*(r p)^3*Z) (hf2 : |φ p-phi c p| ≤ CF*(r p)^2*Z*V)
    (hfv : |partialV D (fun q => φ q-phi c q) p| ≤ CA*(r p)^2*Z)
    (hfvv : |partialV D (partialV D (fun q => φ q-phi c q)) p| ≤ CA*r p*X/V)
    (hO : |Ω p| ≤ CO*X) (hOv : |partialV D Ω p| ≤ COV*X/V)
    (hOvv : |partialV D (partialV D Ω) p| ≤ COVV*X/V^2)
    (hru : |partialU D r p| ≤ 1) (hrv : |partialV D r p| ≤ 1)
    (hruv : |partialU D (partialV D r) p| ≤ M*r p*X)
    (hrvv : |partialV D (partialV D r) p| ≤ J*r p*X*U/V)
    (hruvv : |partialU D (partialV D (partialV D r)) p| ≤ J*X*U/V)
    (hrvvv : |partialV D (partialV D (partialV D r)) p| ≤ C3*X*(U/V)^2) :
    let CS := J+1
    let CH1 := M+J+2
    let CH2 := 6*J+2*M*J+C3+3*M+4
    let Q1 := C2+C1+C0+C0*J
    let Q2 := 3*CA*CO+2*CA*COV+2*CF*CS*CO+2*CF*COV+CF*COVV
    let Q3 := CA+4*CA*CH1+2*CF*CH2
    |partialV D (partialV D (partialU D (partialV D
      (fun q => Real.sqrt (r q)*(φ q-phi c q))))) p| ≤
      (Q1+(|Λ|/4)*Q2+Q3)*X*U/(Real.sqrt (r p)*V^2) := by
  intro CS CH1 CH2 Q1 Q2 Q3
  let S := fun q => Real.sqrt (r q)
  let f := fun q => φ q-phi c q
  let H := fun q => partialU D r q*partialV D r q/(S q)^3
  have hS : 0 < S p := Real.sqrt_pos.mpr hrp
  have hsq : (S p)^2 = r p := Real.sq_sqrt hrp.le
  have h4 : (S p)^4 = (r p)^2 := by rw [show (S p)^4 = ((S p)^2)^2 by ring,hsq]
  have h6 : (S p)^6 = (r p)^3 := by rw [show (S p)^6 = ((S p)^2)^3 by ring,hsq]
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hf : ContDiffOn ℝ 2 f D := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  have hSl : ContDiffWithinAt ℝ 2 S D p := (hr2 p hp).sqrt hrp.ne'
  have hHl : ContDiffWithinAt ℝ 2 H D p :=
    (((contDiffOn_partialU (n := 2) hs.2.2.2.1 hs.2.1) p hp).mul
      ((contDiffOn_partialV (n := 2) hs.2.2.2.1 hs.2.1) p hp)).div (hSl.pow 3) (pow_ne_zero 3 hS.ne')
  have eH1 := ribC3phi_H_first5 hs.2.1 hr2 hp (hcl p hp) hrp
  have eH2 := ribC3phi_H_second5 hs.2.1 hs.2.2.2.1 hcl hp hrp
  have bH := ribC3phi_H_bounds6 hS hU hV hX hM hJ hru hrv
    (by simpa only [hsq] using hruv) (by simpa only [hsq] using hrvv) rfl eH1 hVU
  have bH2 := ribC3phi_H_second_bound5 hS hU hV hVU hX hM hJ hC3
    (by simpa only [h4] using hsmall1) hru hrv
    (by simpa only [hsq] using hruv) (by simpa only [hsq] using hrvv) hruvv hrvvv eH2
  have eS := ribC3phi_sqrtJets6 hs.2.1 hr2 hp hrp
  have bS := ribC3phi_sqrtBounds6 hS hU hV hX hJ hrv
    (by simpa only [hsq] using hrvv) eS.1 eS.2
  have hFl := ribF2_forcing_regular (c := c) hs hD0 hp
    ((garfExact_radius_sign (hD0 hp)).2.1.mpr hlt).ne'
  have b1 := ribC3phi_G1_bound5 hS hU hV hVU (by simpa only [hsq] using hRU) hX hZ hZT
    (by simpa only [h4] using hsmall1) (by simpa only [hsq] using hsmall2) hC0 hC1 hC2 hJ
    (by simpa only [h4] using hF) (by simpa only [hsq] using hFv) hFvv hrv
    (by simpa only [hsq] using hrvv) (ribC3phi_G1_identity6 hs.2.1 hr2 hp hrp hFl)
  have b2 := ribC3phi_G2_bound5 hS hU hV hVU (by simpa only [hsq] using hRU) hX hZ hZT
    (by simpa only [h4] using hsmall1) (by simpa only [hsq] using hsmall2)
    hCF hCA hCO hCOV hCOVV (show 0 ≤ CS by dsimp only [CS]; positivity)
    (by simpa only [h6] using hf1) (by simpa only [h4] using hf2)
    (by simpa only [h4] using hfv) (by simpa only [hsq] using hfvv) hO hOv hOvv bS.1 bS.2
    (ribC3phi_G2_identity6 hs.2.1 hp (hf p hp) hSl (hs.2.2.1 p hp))
  have b3 := ribC3phi_G3_bound5 hS hU hV hVU (by simpa only [hsq] using hRU) hX hZ hZT
    (by simpa only [h4] using hsmall1) (by simpa only [hsq] using hsmall2)
    hCF hCA (show (0:ℝ) ≤ 1 by norm_num)
    (show 0 ≤ CH1 by dsimp only [CH1]; positivity) (show 0 ≤ CH2 by dsimp only [CH2]; positivity)
    (by simpa only [h6] using hf1) (by simpa only [h4] using hf2)
    (by simpa only [h4] using hfv) (by simpa only [hsq] using hfvv)
    (by simpa only [one_div] using bH.1) bH.2 bH2
    (ribC3phi_G3_identity6 hs.2.1 hp (hf p hp) hHl)
  rw [ribC3phi_waveGroups6 hs hD0 hp hlt hrp]
  have e1 := abs_add_le
    (partialV D (partialV D (fun q => scalarForcing D r c q/(2*S q))) p+
      (Λ/4)*partialV D (partialV D (fun q => f q*S q*Ω q)) p)
    (partialV D (partialV D (fun q => -(f q*H q)/4)) p)
  have e2 := abs_add_le (partialV D (partialV D (fun q => scalarForcing D r c q/(2*S q))) p)
    ((Λ/4)*partialV D (partialV D (fun q => f q*S q*Ω q)) p)
  rw [abs_mul,abs_div] at e2
  norm_num only [] at e2
  have b2' := mul_le_mul_of_nonneg_left b2 (show 0 ≤ |Λ|/4 by positivity)
  change |partialV D (partialV D (fun q => scalarForcing D r c q/(2*S q))) p| ≤ Q1*X*U/(S p*V^2) at b1
  change |partialV D (partialV D (fun q => f q*S q*Ω q)) p| ≤ Q2*X*U/(S p*V^2) at b2
  have b3' : |partialV D (partialV D (fun q => -(f q*H q)/4)) p| ≤ Q3*X*U/(S p*V^2) := by
    simpa only [mul_one] using b3
  change (|Λ|/4)*|partialV D (partialV D (fun q => f q*S q*Ω q)) p| ≤
    (|Λ|/4)*(Q2*X*U/(S p*V^2)) at b2'
  dsimp only [S,f,H] at e1 e2 b1 b2' b3'
  dsimp only [S]
  have hh := (e1.trans (add_le_add e2 le_rfl)).trans (add_le_add (add_le_add b1 b2') b3')
  convert hh using 1
  ring

end CriticalCollapse.Ria279
