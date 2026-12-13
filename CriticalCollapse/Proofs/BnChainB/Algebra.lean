module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.BnChainB

open Set

/-- The source G = d_u d_xi phi away from r=0,
BNCD-CLOSE §3.6-3.7, with the factor 2 in the frozen scalar equation. -/
noncomputable def scalarWaveSource (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  -(partialU D r p*partialV D φ p+partialV D r p*partialU D φ p)/(2*r p)

/-- Graph node BNCD-ALG, mixed order one (BNCD-CLOSE §3.7).
These are the source identities for the frozen within-domain partials. -/
theorem bncdALG_first_identities {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ) {p : ℝ × ℝ}
    (hp : p ∈ D) (hr : r p ≠ 0) :
    partialU D (partialV D r) p = (Λ/2)*Ω p*r p ∧
    partialU D (partialV D φ) p = scalarWaveSource D r φ p ∧
    partialU D (partialV D (fun q => Real.log (Ω q))) p =
      -partialU D φ p*partialV D φ p+(Λ/2)*Ω p := by
  obtain ⟨hφ,hrEq,hΩ,_,_⟩ := hsol.2.2.2.2.2.2 p hp
  refine ⟨by linarith,?_,by linarith⟩
  unfold scalarWaveSource
  apply (eq_div_iff (mul_ne_zero (by norm_num) hr)).mpr
  linarith

/-- Graph node BNCD-ALG, lapse exponential rule (BNCD-CLOSE §3.7).
A positive lapse has derivative Omega times the derivative of its log. -/
theorem bncdALG_lapse_derivative {D : Set (ℝ × ℝ)} {Ω : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hΩ : ContDiffOn ℝ 1 Ω D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpos : 0 < Ω p) :
    partialV D Ω p = Ω p*partialV D (fun q => Real.log (Ω q)) p ∧
    partialU D Ω p = Ω p*partialU D (fun q => Real.log (Ω q)) p := by
  have he := fderivWithin.log (hΩ.differentiableOn (by norm_num) p hp) hpos.ne' (hD p hp)
  constructor
  · unfold partialV
    rw [he]
    simp only [smul_apply, smul_eq_mul]
    field_simp
  · unfold partialU
    rw [he]
    simp only [smul_apply, smul_eq_mul]
    field_simp

/-- Graph node BNCD-ALG, differentiated radius equation
(BNCD-CLOSE §3.7, k=2). Schwarz is used at exactly order three. -/
theorem bncdALG_radius_second {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialV D (partialV D r)) p =
      (Λ/2)*Ω p*(r p*partialV D (fun q => Real.log (Ω q)) p+partialV D r p) := by
  rcases hsol with ⟨_,hD,hΩ,hr,_,hpos,heq⟩
  have hΩ1 : ContDiffOn ℝ 1 Ω D := hΩ.of_le (by norm_num)
  have hr1 : ContDiffOn ℝ 1 r D := hr.of_le (by norm_num)
  have hr3 : ContDiffOn ℝ 3 r D := hr.of_le (by norm_num)
  have hv2 : ContDiffOn ℝ 2 (partialV D r) D := Calc.contDiffOn_partialV hD hr3
  have huv1 : ContDiffOn ℝ 1 (partialU D (partialV D r)) D :=
    Calc.contDiffOn_partialU hD hv2
  have hEq : EqOn (fun q => 2*partialU D (partialV D r) q)
      (fun q => Λ*Ω q*r q) D := fun q hq => (heq q hq).2.1
  have hder := Calc.partialV_congr hEq hp
  have dΩ := hΩ1.differentiableOn (by norm_num) p hp
  have dr := hr1.differentiableOn (by norm_num) p hp
  have duv := huv1.differentiableOn (by norm_num) p hp
  have hleft : partialV D (fun q => 2*partialU D (partialV D r) q) p =
      2*partialV D (partialU D (partialV D r)) p := by
    simp [partialV,fderivWithin_const_mul (hD p hp) duv]
  have hright : partialV D (fun q => Λ*Ω q*r q) p =
      Λ*(partialV D Ω p*r p+Ω p*partialV D r p) := by
    have hprod := DoubleNull.partialV_mul (hD p hp) dΩ dr
    have he : (fun q => Λ*Ω q*r q) = (fun q => Λ*(Ω q*r q)) := by
      funext q; ring
    rw [he]
    rw [DoubleNull.partialV_mul (f := fun _ : ℝ × ℝ => Λ)
      (g := fun q => Ω q*r q) (hD p hp)
      (differentiableWithinAt_const (c := Λ)) (dΩ.mul dr),hprod]
    have hc : partialV D (fun _ : ℝ × ℝ => Λ) p = 0 := by simp [partialV]
    rw [hc]
    ring
  rw [hleft,hright,Calc.partialV_partialU_comm hD hcl hv2 hp,
    (bncdALG_lapse_derivative hD hΩ1 hp (hpos p hp)).1] at hder
  linarith

/-- Graph node BNCD-ALG, differentiated log-lapse equation
(BNCD-CLOSE §3.7, k=2). Only C3 scalar and lapse regularity is used. -/
theorem bncdALG_log_lapse_second {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D)
    (hrp : r p ≠ 0) :
    partialU D (partialV D (partialV D (fun q => Real.log (Ω q)))) p =
      -scalarWaveSource D r φ p*partialV D φ p-
        partialU D φ p*partialV D (partialV D φ) p+
        (Λ/2)*Ω p*partialV D (fun q => Real.log (Ω q)) p := by
  have hD := hsol.2.1
  have hΩ := hsol.2.2.1
  have hφ := hsol.2.2.2.2.1
  have hpos := hsol.2.2.2.2.2.1
  have hell : ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) D :=
    hΩ.log (fun q hq => (hpos q hq).ne')
  have hvell2 : ContDiffOn ℝ 2 (partialV D (fun q => Real.log (Ω q))) D :=
    Calc.contDiffOn_partialV hD hell
  have huφ1 : ContDiffOn ℝ 1 (partialU D φ) D :=
    (Calc.contDiffOn_partialU hD hφ).of_le (by norm_num)
  have hvφ1 : ContDiffOn ℝ 1 (partialV D φ) D :=
    (Calc.contDiffOn_partialV hD hφ).of_le (by norm_num)
  have dU := huφ1.differentiableOn (by norm_num) p hp
  have dV := hvφ1.differentiableOn (by norm_num) p hp
  have dΩ := (hΩ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableOn
    (by norm_num) p hp
  have hEq : EqOn (partialU D (partialV D (fun q => Real.log (Ω q))))
      (fun q => -(partialU D φ q*partialV D φ q)+(Λ/2)*Ω q) D := by
    intro q hq
    have he := (hsol.2.2.2.2.2.2 q hq).2.2.1
    linarith
  have hder := Calc.partialV_congr hEq hp
  have hcalc : partialV D
      (fun q => -(partialU D φ q*partialV D φ q)+(Λ/2)*Ω q) p =
      -(partialV D (partialU D φ) p*partialV D φ p+
        partialU D φ p*partialV D (partialV D φ) p)+(Λ/2)*partialV D Ω p := by
    rw [DoubleNull.partialV_add
      (f := fun q => -(partialU D φ q*partialV D φ q))
      (g := fun q => (Λ/2)*Ω q)
      (hD p hp) ((dU.mul dV).neg) (dΩ.const_mul (Λ/2))]
    have hn : partialV D (fun q => -(partialU D φ q*partialV D φ q)) p =
        -partialV D (fun q => partialU D φ q*partialV D φ q) p := by
      simp [partialV,fderivWithin_fun_neg (hD p hp)]
    rw [hn,DoubleNull.partialV_mul (hD p hp) dU dV]
    have hc : partialV D (fun q => (Λ/2)*Ω q) p = (Λ/2)*partialV D Ω p := by
      simp [partialV,fderivWithin_const_mul (hD p hp) dΩ (Λ/2)]
    rw [hc]
  rw [hcalc,Calc.partialV_partialU_comm hD hcl hvell2 hp,
    Calc.partialV_partialU_comm hD hcl (hφ.of_le (by norm_num)) hp,
    (bncdALG_first_identities hsol hp hrp).2.1,
    (bncdALG_lapse_derivative hD (hΩ.of_le (by norm_num)) hp (hpos p hp)).1] at hder
  linarith

/-- Graph node BNCD-ALG, differentiated scalar equation
(BNCD-CLOSE §3.7, k=2). Differentiating the undivided frozen wave
identity avoids imposing positivity in a neighbourhood as a premise. -/
theorem bncdALG_scalar_second {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D)) {p : ℝ × ℝ} (hp : p ∈ D)
    (hrp : r p ≠ 0) :
    partialU D (partialV D (partialV D φ)) p =
      -((Λ/2)*Ω p*r p*partialV D φ p+
        partialU D r p*partialV D (partialV D φ) p+
        partialV D (partialV D r) p*partialU D φ p+
        partialV D r p*scalarWaveSource D r φ p)/(2*r p)+
      partialV D r p*(partialU D r p*partialV D φ p+
        partialV D r p*partialU D φ p)/(2*(r p)^2) := by
  have hD := hsol.2.1
  have hr := hsol.2.2.2.1
  have hφ := hsol.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hφ2 : ContDiffOn ℝ 2 φ D := hφ.of_le (by norm_num)
  have hvφ2 : ContDiffOn ℝ 2 (partialV D φ) D := Calc.contDiffOn_partialV hD hφ
  have hUVφ1 : ContDiffOn ℝ 1 (partialU D (partialV D φ)) D :=
    Calc.contDiffOn_partialU hD hvφ2
  have dR := (hr.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).differentiableOn
    (by norm_num) p hp
  have dUR := (Calc.contDiffOn_partialU hD hr2).differentiableOn (by norm_num) p hp
  have dVR := (Calc.contDiffOn_partialV hD hr2).differentiableOn (by norm_num) p hp
  have dUP := (Calc.contDiffOn_partialU hD hφ2).differentiableOn (by norm_num) p hp
  have dVP := (Calc.contDiffOn_partialV hD hφ2).differentiableOn (by norm_num) p hp
  have dUVP := hUVφ1.differentiableOn (by norm_num) p hp
  have hEq : EqOn (fun q => 2*r q*partialU D (partialV D φ) q)
      (fun q => -(partialU D r q*partialV D φ q)-partialV D r q*partialU D φ q) D :=
    fun q hq => (hsol.2.2.2.2.2.2 q hq).1
  have hd := Calc.partialV_congr hEq hp
  have hleft : partialV D (fun q => 2*r q*partialU D (partialV D φ) q) p =
      2*partialV D r p*partialU D (partialV D φ) p+
        2*r p*partialV D (partialU D (partialV D φ)) p := by
    rw [DoubleNull.partialV_mul (f := fun q => 2*r q)
      (g := partialU D (partialV D φ)) (hD p hp) (dR.const_mul 2) dUVP]
    have hc : partialV D (fun q => 2*r q) p = 2*partialV D r p := by
      simp [partialV,fderivWithin_const_mul (hD p hp) dR 2]
    rw [hc]
  have hright : partialV D
      (fun q => -(partialU D r q*partialV D φ q)-partialV D r q*partialU D φ q) p =
      -(partialV D (partialU D r) p*partialV D φ p+
        partialU D r p*partialV D (partialV D φ) p)-
      (partialV D (partialV D r) p*partialU D φ p+
        partialV D r p*partialV D (partialU D φ) p) := by
    rw [DoubleNull.partialV_sub
      (f := fun q => -(partialU D r q*partialV D φ q))
      (g := fun q => partialV D r q*partialU D φ q)
      (hD p hp) ((dUR.mul dVP).neg) (dVR.mul dUP)]
    have hn : partialV D (fun q => -(partialU D r q*partialV D φ q)) p =
        -partialV D (fun q => partialU D r q*partialV D φ q) p := by
      simp [partialV,fderivWithin_fun_neg (hD p hp)]
    rw [hn,DoubleNull.partialV_mul (hD p hp) dUR dVP,
      DoubleNull.partialV_mul (hD p hp) dVR dUP]
  rw [hleft,hright,Calc.partialV_partialU_comm hD hcl hvφ2 hp,
    Calc.partialV_partialU_comm hD hcl hr2 hp,
    Calc.partialV_partialU_comm hD hcl hφ2 hp,
    (bncdALG_first_identities hsol hp hrp).1,
    (bncdALG_first_identities hsol hp hrp).2.1] at hd
  have hG : 2*r p*scalarWaveSource D r φ p =
      -(partialU D r p*partialV D φ p+partialV D r p*partialU D φ p) := by
    unfold scalarWaveSource
    field_simp
  field_simp
  linear_combination 2*r p*hd-2*partialV D r p*hG

/-- Graph node BNCD-ALG, pure second lapse derivative used for the
exponential mixed identities (BNCD-CLOSE §3.7). -/
theorem bncdALG_lapse_second {D : Set (ℝ × ℝ)} {Ω : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hΩ : ContDiffOn ℝ 2 Ω D)
    (hpos : ∀ p ∈ D, 0 < Ω p) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D Ω) p = Ω p*
      ((partialV D (fun q => Real.log (Ω q)) p)^2+
        partialV D (partialV D (fun q => Real.log (Ω q))) p) := by
  have hell : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hΩ.log (fun q hq => (hpos q hq).ne')
  have hΩ1 : ContDiffOn ℝ 1 Ω D := hΩ.of_le (by norm_num)
  have hvell1 : ContDiffOn ℝ 1 (partialV D (fun q => Real.log (Ω q))) D :=
    Calc.contDiffOn_partialV hD hell
  have he : EqOn (partialV D Ω)
      (fun q => Ω q*partialV D (fun z => Real.log (Ω z)) q) D :=
    fun q hq => (bncdALG_lapse_derivative hD hΩ1 hq (hpos q hq)).1
  rw [Calc.partialV_congr he hp,DoubleNull.partialV_mul (hD p hp)
    (hΩ1.differentiableOn (by norm_num) p hp)
    (hvell1.differentiableOn (by norm_num) p hp),he hp]
  ring

/-- Graph node BNCD-ALG, mixed derivatives of the positive lapse
(BNCD-CLOSE §3.7, k=1,2). These complete the source exponential-polynomial
identities. There is no fourth lapse derivative. -/
theorem bncdALG_lapse_mixed {D : Set (ℝ × ℝ)} {Ω : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hΩ : ContDiffOn ℝ 3 Ω D)
    (hpos : ∀ p ∈ D, 0 < Ω p) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialV D Ω) p = Ω p*
      (partialU D (fun q => Real.log (Ω q)) p*partialV D (fun q => Real.log (Ω q)) p+
        partialU D (partialV D (fun q => Real.log (Ω q))) p) ∧
    partialU D (partialV D (partialV D Ω)) p = Ω p*
      (partialU D (fun q => Real.log (Ω q)) p*
        ((partialV D (fun q => Real.log (Ω q)) p)^2+
          partialV D (partialV D (fun q => Real.log (Ω q))) p)+
      2*partialV D (fun q => Real.log (Ω q)) p*
        partialU D (partialV D (fun q => Real.log (Ω q))) p+
      partialU D (partialV D (partialV D (fun q => Real.log (Ω q)))) p) := by
  have hell : ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) D :=
    hΩ.log (fun q hq => (hpos q hq).ne')
  have hΩ1 : ContDiffOn ℝ 1 Ω D := hΩ.of_le (by norm_num)
  have hvell2 : ContDiffOn ℝ 2 (partialV D (fun q => Real.log (Ω q))) D :=
    Calc.contDiffOn_partialV hD hell
  have hvell1 : ContDiffOn ℝ 1 (partialV D (fun q => Real.log (Ω q))) D :=
    hvell2.of_le (by norm_num)
  have hvvell1 : ContDiffOn ℝ 1 (partialV D (partialV D (fun q => Real.log (Ω q)))) D :=
    Calc.contDiffOn_partialV hD hvell2
  have dΩ := hΩ1.differentiableOn (by norm_num) p hp
  have dvell := hvell1.differentiableOn (by norm_num) p hp
  have dvvell := hvvell1.differentiableOn (by norm_num) p hp
  have he1 : EqOn (partialV D Ω)
      (fun q => Ω q*partialV D (fun z => Real.log (Ω z)) q) D :=
    fun q hq => (bncdALG_lapse_derivative hD hΩ1 hq (hpos q hq)).1
  have he2 : EqOn (partialV D (partialV D Ω))
      (fun q => Ω q*((partialV D (fun z => Real.log (Ω z)) q)^2+
        partialV D (partialV D (fun z => Real.log (Ω z))) q)) D :=
    fun q hq => bncdALG_lapse_second hD (hΩ.of_le (by norm_num)) hpos hq
  constructor
  · rw [Calc.partialU_congr he1 hp,DoubleNull.partialU_mul (hD p hp) dΩ dvell,
      (bncdALG_lapse_derivative hD hΩ1 hp (hpos p hp)).2]
    ring
  · rw [Calc.partialU_congr he2 hp,DoubleNull.partialU_mul
      (f := Ω) (g := fun q => (partialV D (fun z => Real.log (Ω z)) q)^2+
        partialV D (partialV D (fun z => Real.log (Ω z))) q)
      (hD p hp) dΩ ((dvell.pow 2).add dvvell),
      DoubleNull.partialU_add
        (f := fun q => (partialV D (fun z => Real.log (Ω z)) q)^2)
        (g := partialV D (partialV D (fun z => Real.log (Ω z))))
        (hD p hp) (dvell.pow 2) dvvell,
      DoubleNull.partialU_sq (hD p hp) dvell,
      (bncdALG_lapse_derivative hD hΩ1 hp (hpos p hp)).2]
    ring

end CriticalCollapse.BnChainB
