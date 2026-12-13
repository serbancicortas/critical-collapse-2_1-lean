module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedSourceKernel
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedJetBounds
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedEnvelope
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedFieldCalculus
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.ActualRadiusError
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedCoefficient
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedPolynomial
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedKernel
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.ScalarThirdClosed
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio2.RadiusThird

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set RiiOwnerC

/-- Actual source bound for the cancelled third-lapse transport at paper
L.1801--1813. Every jet and the small top coefficient are obtained internally
from full source exports. U,C precede both signs, time, fields and point. -/
theorem combinedThird_actual_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let P := regionIIV n c Λ uIn
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      ∀ p ∈ P,
        let X := |p.1|; let Y := |p.2|; let m := |uCurve c Λ (-|p.2|^(2*n))|;
        let beta := (6*(n:ℝ)-1)/(4*(n:ℝ)^2);
        |partialU P ((partialV P)^[3] (fun q => Real.log (O q)+2*c*Φ q)) p| ≤
          C*(X^(3*c^2+2)+Y^((n:ℝ)-2)*m^(-1/2:ℝ)+
            X^(-3/2:ℝ)*Y^((n:ℝ)-2)+X^(beta-3/2)*Y^((n:ℝ)-3)) := by
  obtain ⟨U0,hU0,C0,hC0,H0⟩ := RiiOwnerB.riiC0BAndC0X_of_centerData n hn Λ hΛ A hA
  obtain ⟨Ud,hUd,Cd,hCd,Hd⟩ := Prio2.duPhi_contract n hn Λ hΛ A hA
  obtain ⟨Uv,hUv,Cv,hCv,Hv⟩ := Prio2.lapseV_contract n hn Λ hΛ A hA
  obtain ⟨Ul,hUl,Cl,hCl,Hl⟩ := Prio2.mainPropositionRegionII_lapseSecondDerivatives n hn Λ hΛ A hA
  obtain ⟨Ur,hUr,Cr,hCr,Hr⟩ := Prio2.radiusSecond_contract n hn Λ hΛ A hA
  obtain ⟨U1,hU1,C1,hC1,H1⟩ := Prio2.scalarFirst_contract n hn Λ hΛ A hA
  obtain ⟨U2,hU2,C2,hC2,H2⟩ := Prio2.scalarSecond_contract n hn Λ hΛ A hA
  obtain ⟨U3,hU3,C3,hC3,H3⟩ := Prio2.mainPropositionRegionII_rThirdDerivatives n hn Λ hΛ A hA
  obtain ⟨Us,hUs,Cs,hCs,Hs⟩ := dV3Phi n hn Λ hΛ A hA
  obtain ⟨Ue,hUe,Ce,hCe,He⟩ := actual_radius_error n hn Λ hΛ A hA
  obtain ⟨Ug,hUg,Hg⟩ := Prio2.actual_chart_smooth n hn Λ hΛ
  obtain ⟨K,hK,HK⟩ := regionII_monomial_geometry n hn Λ hΛ
  obtain ⟨B,hB,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15⟩ := combinedThird_envelope C0 Cd Cv Cl Cr C1 C2 C3 Cs Ce 4 (1+Cd) (Cd+4*(C0+Ce)) (C2*(1/4:ℝ)^(-1/2:ℝ)) (Cs*(1/4:ℝ)^(-1/2:ℝ)) |Λ/2|
  let C := B^4*76*(1+K)^(4*(n:ℝ))
  have hC : 0 < C := by
    have : 0 < B := by linarith only [hB]
    dsimp [C]
    positivity
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,U0,Ud,Uv,Ul,Ur,U1,U2,U3,Us,Ue,Ug] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData hCurve P O Φ p hp X Y m beta
  let R : ℝ × ℝ → ℝ := fun q => r (Eiib299.chartW n q)
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have h0 := H0 c hc uIn hu0 Ω r φ hSol hData hCurve
  have hud : uIn ∈ Ico (-Ud) 0 := ⟨by linarith [huIn.1,HU Ud (by simp)],huIn.2⟩
  have hd := Hd c hc uIn hud Ω r φ hSol hData hCurve
  have huv : uIn ∈ Ico (-Uv) 0 := ⟨by linarith [huIn.1,HU Uv (by simp)],huIn.2⟩
  have hv := Hv c hc uIn huv Ω r φ hSol hData hCurve
  have hul : uIn ∈ Ico (-Ul) 0 := ⟨by linarith [huIn.1,HU Ul (by simp)],huIn.2⟩
  have hl := Hl c hc uIn hul Ω r φ hSol hData hCurve
  have hur : uIn ∈ Ico (-Ur) 0 := ⟨by linarith [huIn.1,HU Ur (by simp)],huIn.2⟩
  have hr := Hr c hc uIn hur Ω r φ hSol hData hCurve
  have hu1 : uIn ∈ Ico (-U1) 0 := ⟨by linarith [huIn.1,HU U1 (by simp)],huIn.2⟩
  have h1 := H1 c hc uIn hu1 Ω r φ hSol hData hCurve
  have hu2 : uIn ∈ Ico (-U2) 0 := ⟨by linarith [huIn.1,HU U2 (by simp)],huIn.2⟩
  have h2 := H2 c hc uIn hu2 Ω r φ hSol hData hCurve
  have hu3 : uIn ∈ Ico (-U3) 0 := ⟨by linarith [huIn.1,HU U3 (by simp)],huIn.2⟩
  have h3 := H3 c hc uIn hu3 Ω r φ hSol hData hCurve
  have hus : uIn ∈ Ico (-Us) 0 := ⟨by linarith [huIn.1,HU Us (by simp)],huIn.2⟩
  have hs := Hs c hc uIn hus Ω r φ hSol hData hCurve
  have hue : uIn ∈ Ico (-Ue) 0 := ⟨by linarith [huIn.1,HU Ue (by simp)],huIn.2⟩
  have he := He c hc uIn hue Ω r φ hSol hData hCurve
  have hug : uIn ∈ Ico (-Ug) 0 := ⟨by linarith [huIn.1,HU Ug (by simp)],huIn.2⟩
  have hg := Hg c hc uIn hug Ω r φ hSol hData
  have huOne : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,HU 1 (by simp)],huIn.2⟩
  have hsub : P ⊆ (fun p : ℝ × ℝ => (p.1,coordV n p.2)) ''
      (regionI c Λ uIn ∪ regionII c Λ uIn) := by
    rintro q ⟨z,hz,rfl⟩; exact ⟨z,Or.inr hz,rfl⟩
  have h4 := Model2.isDoubleNullSolution_mono (solution_all_orders hg.1 hg.2 4 (by norm_num))
    hsub (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  have hcalc := RiiOwnerB.regionIIV_calculus hn hc (uIn:=uIn) hΛ
  obtain ⟨hX,hX1,hY,hm,hmX,hcurve⟩ := HK c hc uIn huOne p hp
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hcn : |c| ≤ 1 := by
    have hh : c^2 < 1 := by rw [hc]; exact (div_lt_one (by positivity)).2 (by linarith)
    exact abs_le.2 ⟨by nlinarith only [hh],by nlinarith only [hh]⟩
  have hbeta : beta=2-alphaC c := (Energy2.two_sub_alpha_eq n (by omega) c hc).symm
  have hbetale : beta ≤ 1 := by
    dsimp only [beta]
    rw [div_le_iff₀ (by positivity : 0 < 4*(n:ℝ)^2)]
    nlinarith [sq_nonneg ((n:ℝ)-4)]
  have hrad := h0.1.1 p hp
  have hrpos : 0 < R p := hrad.1.2.2
  have hlo : (1/4:ℝ)*X ≤ R p := by simpa only [div_eq_mul_inv,one_mul,mul_comm] using hrad.1.1
  have hpu : |partialU P Φ p| ≤ B*X^(-1:ℝ) :=
    (RiiOwnerB.duPhi_bound_of_asymptotic hX hX1 hcn
      (by linarith [(SmallB151.two_sub_alphaC_mem n hn c hc).1]) hCd.le (hd.2.1 p hp)).trans
      (mul_le_mul_of_nonneg_right b11 (by positivity))
  have hsmall : |partialU P Φ p+c*partialU P R p/R p| ≤ B*X^(beta-1) := by
    have hh := combinedThird_smallCoefficient hX hX1 (by norm_num : (0:ℝ)<1/4)
      hCe.le hC0.le hCd.le hcn (by nlinarith only [sq_nonneg c,hbetale] : beta-1 ≤ c^2)
      (by linarith only [hbetale] : beta-1 ≤ 1) hlo (he p hp) hrad.2.2.2.2.1
      (by simpa only [hbeta,show 2-alphaC c-1=1-alphaC c by ring] using hd.2.1 p hp)
    norm_num only [inv_div,div_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right b12 (by positivity))
  have hinv : |(R p)⁻¹| ≤ B*X^(-1:ℝ) := by
    rw [abs_of_pos (inv_pos.mpr hrpos),Real.rpow_neg_one]
    have hh := inv_anti₀ (by positivity : 0 < (1/4:ℝ)*X) hlo
    norm_num only [mul_inv_rev,inv_div,div_one] at hh
    apply hh.trans
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right b10 (inv_nonneg.mpr hX.le)
  have hO : |O p| ≤ B*X^(c^2) := by
    rw [abs_of_pos (h4.2.2.2.2.2.1 p hp)]
    exact hrad.2.2.2.1.2.trans (mul_le_mul_of_nonneg_right b0 (by positivity))
  have hlv : |partialV P (fun q => Real.log (O q)) p| ≤
      B*(X^(c^2+1)+Y^((n:ℝ)-1)*m^(-1/2:ℝ)) := by
    have hh := (le_add_of_nonneg_right (abs_nonneg _)).trans (hv.2.1 p hp).2
    rw [← Real.rpow_natCast Y (n-1),Nat.cast_sub (by omega : 1 ≤ n)] at hh
    norm_num only [Nat.cast_one] at hh
    have hh' : |partialV P (fun q => Real.log (O q)) p| ≤
        Cv*(X^(c^2+1)+Y^((n:ℝ)-1)*m^(-1/2:ℝ)) := by
      simpa only [neg_div] using hh
    exact hh'.trans (mul_le_mul_of_nonneg_right b2 (by positivity))
  have hlvv : |partialV P (partialV P (fun q => Real.log (O q))) p| ≤
      B*(X^(2*c^2+2)+Y^((n:ℝ)-2)*m^(-1/2:ℝ)) :=
    (hl.2.1 p hp).2.2.trans (mul_le_mul_of_nonneg_right b3 (by positivity))
  have hB0 : 0 ≤ B := by linarith only [hB]
  have hovv : |partialV P (partialV P O) p| ≤ B^3*
      (X^(c^2)*(X^(2*c^2+2)+Y^((n:ℝ)-2)*m^(-1/2:ℝ)+
        (X^(c^2+1)+Y^((n:ℝ)-1)*m^(-1/2:ℝ))^2)) := by
    rw [lapse_second_from_log h4.2.1 (h4.2.2.1.of_le (by norm_num)) h4.2.2.2.2.2.1 hp]
    exact combinedThird_lapseJet_bound hB (by positivity) (by positivity) (by positivity) hO hlv hlvv
  have hpv : |partialV P Φ p| ≤ B*(X^(c^2+1)+Y^((n:ℝ)-1)*X^(-1/2:ℝ)) := by
    have hh := (h1.2.1 p hp).2.1.trans (mul_le_mul_of_nonneg_right b5 (by positivity))
    convert hh using 1; ring
  have hpuv : |partialU P (partialV P Φ) p| ≤ B*(X^(c^2)+Y^((n:ℝ)-1)*X^(-3/2:ℝ)) := by
    have hh := (h1.2.1 p hp).2.2.trans (mul_le_mul_of_nonneg_right b5 (by positivity))
    convert hh using 1; ring
  have hpuvv : |partialU P (partialV P (partialV P Φ)) p| ≤
      B*(X^(2*c^2+1)+Y^((n:ℝ)-2)*X^(-3/2:ℝ)) := by
    have hh := (h2.2.1 p hp).2.2.2.trans (mul_le_mul_of_nonneg_right b6 (by positivity))
    convert hh using 1; ring
  have hpvv : |partialV P (partialV P Φ) p| ≤
      B*(X^(2*c^2+2)+Y^((n:ℝ)-2)*X^(-1/2:ℝ)) := by
    exact (combinedThird_unweight_second hX (by norm_num : (0:ℝ)<1/4) hlo
      (h2.2.1 p hp).2.2.1).trans (mul_le_mul_of_nonneg_right b13 (by positivity))
  have hpvvv : |partialV P (partialV P (partialV P Φ)) p| ≤ B*
      (X^(3*c^2+3)+Y^((n:ℝ)-3)*X^(-1/2:ℝ)+Y^((n:ℝ)-2)*m^(-1/2:ℝ)*X^(c^2+1)) := by
    exact (combinedThird_unweight_third hX (by norm_num : (0:ℝ)<1/4) hlo
      (hs.1 p hp).2).trans (mul_le_mul_of_nonneg_right b14 (by positivity))
  have hrv : |partialV P R p| ≤ B*(X^(c^2+2)+Y^(2*(n:ℝ)-1)) := by
    rw [abs_of_pos ((by positivity : 0 < C0⁻¹*(X^(c^2+2)+Y^(2*(n:ℝ)-1))).trans_le hrad.2.2.1.1)]
    exact hrad.2.2.1.2.trans (mul_le_mul_of_nonneg_right b0 (by positivity))
  have hrvv : |partialV P (partialV P R) p| ≤ B*
      (X^(2*c^2+3)+Y^((n:ℝ)-1)*m^(-1/2:ℝ)*X^(c^2+2)+Y^(2*(n:ℝ)-2)) := by
    have hh := (hr.2.1 p hp).1.trans (mul_le_mul_of_nonneg_right b4 (by positivity))
    convert hh using 1; ring
  have hrvvv : |partialV P (partialV P (partialV P R)) p| ≤ B*
      (X^(3*c^2+4)+Y^((n:ℝ)-2)*m^(-1/2:ℝ)*X^(c^2+2)+Y^(2*(n:ℝ)-3)) := by
    have hh := (h3.2.1 p hp).2.2.trans (mul_le_mul_of_nonneg_right b7 (by positivity))
    convert hh using 1; ring
  have hruv : |partialU P (partialV P R) p| ≤ B*X^(c^2+1) :=
    hrad.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right b0 (by positivity))
  have hruvv : |partialU P (partialV P (partialV P R)) p| ≤ B*
      (X^(2*c^2+2)+Y^((n:ℝ)-1)*m^(-1/2:ℝ)*X^(c^2+1)) := by
    have hh := (h3.2.1 p hp).2.1.trans (mul_le_mul_of_nonneg_right b7 (by positivity))
    rw [← Real.rpow_natCast Y (n-1),Nat.cast_sub (by omega : 1 ≤ n)] at hh
    norm_num only [Nat.cast_one] at hh
    simpa only [neg_div] using hh
  have Hkernel := combinedThird_source_kernel (n:ℝ) hnR hc hcn
    hX hX1 hY hm hmX hK hcurve hB b15 hovv hinv hsmall hpu hpv hpvv hpvvv hpuv hpuvv
    hrv hrvv hrvvv hruv hruvv
  rw [lapseThird_combined_source h4 hcalc.2 hp hrpos.ne']
  convert Hkernel using 1 <;> simp only [div_eq_mul_inv] <;> ring

end CriticalCollapse.B0ChainARecovery.Prio3
