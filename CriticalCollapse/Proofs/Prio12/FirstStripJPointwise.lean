module

public import CriticalCollapse.Proofs.Riixi300.RiiXi

@[expose] public section

namespace CriticalCollapse.Prio12
open Set DoubleNull Riixi300

/-- RR-64-B1 (RR-64-B §3.3, L.1582–1596). The exact normalized
lapse equation yields the pointwise I majorant on a covered real-index
curved past. One coefficient works before choosing the perturbed index
or either cone scale. The closed matching curve supplies the two leading
cancellations and its radius error. -/
theorem rr64b1_realJPointwise {Λ A CP Kmax : ℝ}
    (hΛ : Λ < 0) (hA : 0 < A) (hCP : 0 < CP) :
    ∃ C > 0, ∀ {d uIn u v : ℝ}, 3/4 ≤ d^2 → d^2 < 1 →
      Riid288.curveK d Λ ≤ Kmax → (u,v) ∈ regionII d Λ uIn →
      u < uCurve d Λ v →
      ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
      let E := regionIIBootXi d Λ uIn u v
      let a := d^2
      let α := alphaC d
      let γ := Model2.renormLapse D Ω r
      let θ := Model2.renormDvPhi D r φ
      let γC := fun s => γ (s,vCurve d Λ s)
      let ξ := fun p : ℝ × ℝ => γ p/γC p.1
      let I := fun p : ℝ × ℝ =>
        (ξ p-1)*|p.1|^(1-α)-(a+α)/|p.1|-
          partialU E (fun q => Real.log (ξ q)) p
      E ⊆ D → IsDoubleNullSolution 2 Λ D Ω r φ →
      (∀ p ∈ E, 0 < r p) → (∀ p ∈ E, 0 < partialV D r p) →
      (∀ p ∈ E, |p.1| ≤ 1 ∧ A*|p.1|^(2-α) ≤ 1/4 ∧
        |r p-|p.1|/2| ≤ CP*|p.1|^(a+2) ∧
        γ p ≤ CP*(|p.2|^a*|p.1|^(-a)+|p.1|^2)⁻¹) →
      (∀ p ∈ E, let z := (p.1,vCurve d Λ p.1)
        abs (θ z^2*partialV D r z-a / |z.2|) ≤ A*(|p.1|^(2-α)*|z.2|^(-1:ℝ)) ∧
        |Real.log (γC p.1/(4*|Λ|⁻¹*|p.1|^(-α)))| ≤ A*|p.1|^(2-α) ∧
        |r z-(z.2-p.1)/2| ≤ A*|p.1|^3) →
      ContinuousOn I E ∧
      ∀ p ∈ E, |I p| ≤ C*(|p.1|^(1-α)+
        ∫ y in vCurve d Λ p.1..p.2,
          (γ (p.1,y)*partialV D r (p.1,y)+|partialU D φ (p.1,y)*partialV D φ (p.1,y)|)) := by
  let T := CP*|Λ|/2+1
  let R := max CP (Kmax/2+A)
  let S := 3*A+2*A*T+4*R*T
  let C := max S (max (|Λ|/2) 1)
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨C,lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
    ((le_max_right _ _).trans (le_max_right _ _)),?_⟩
  intro d uIn u v ha ha1 hKmax hCorner hWide D Ω r φ E a α γ θ γC ξ I hSub hSol hr hrv hInterior hCurve
  have hd : d ≠ 0 := sq_pos_iff.mp (by nlinarith only [ha])
  let K := Riid288.curveK d Λ
  have hK : 0 < K := Riid288.curveK_pos d hΛ
  have hXi := Riixi300.riiXi_exact_equations hd hΛ hCorner hWide D Ω r φ hSub hSol hr hrv
  obtain ⟨_,_,_,hPos,_,_,_,hξ⟩ :=
    regionIIBootXi_xi_contDiffOn hd hΛ hCorner D Ω r φ hSub hSol hrv
  have hUnique := (regionIIBootXi_calculus hd hΛ hCorner hWide).1
  have hLog : ContDiffOn ℝ 1 (fun p => Real.log (ξ p)) E :=
    hξ.log (fun p hp => (hPos p hp).ne')
  have hPowers (e : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1|^e) E :=
    continuousOn_fst.abs.rpow_const (fun _ hp => Or.inl (abs_ne_zero.mpr hp.1.2.1.ne))
  have hInv : ContinuousOn (fun p : ℝ × ℝ => |p.1|⁻¹) E :=
    continuousOn_fst.abs.inv₀ (fun _ hp => abs_ne_zero.mpr hp.1.2.1.ne)
  refine ⟨?_,?_⟩
  · have hDeriv := (contDiffOn_partialU (n := 0) hLog hUnique).continuousOn
    have hξC : ContinuousOn ξ E := hξ.continuousOn
    refine ((((hξC.sub (continuousOn_const (c := (1:ℝ)))).mul (hPowers (1-α))).sub
      (hInv.const_mul (a+α))).sub hDeriv).congr ?_
    intro p hp
    change I p = (ξ p-1)*|p.1|^(1-α)-(a+α)*|p.1|⁻¹-
      partialU E (fun q => Real.log (ξ q)) p
    dsimp only [I]
    rw [div_eq_mul_inv]
  intro p hp
  let z := (p.1,vCurve d Λ p.1)
  let k := K*(a+2)*|p.1|^(a+1)
  have hx := abs_pos.mpr hp.1.2.1.ne
  have hk : 0 < k := by dsimp [k,a]; positivity
  have hY : vCurve d Λ p.1 = -(K*|p.1|^(a+2)) :=
    Riid288.vCurve_eq (sq_pos_of_ne_zero hd) p.1
  have hKratio : k*|-(K*|p.1|^(a+2))|⁻¹ = (a+2)*|p.1|⁻¹ := by
    have hpow : |p.1|^(a+2) = |p.1|^(a+1)*|p.1| := by
      rw [show a+2 = (a+1)+1 by ring,Real.rpow_add hx,Real.rpow_one]
    rw [abs_neg,abs_of_pos (mul_pos hK (Real.rpow_pos_of_pos hx _)),hpow]
    dsimp only [k]
    field_simp [hK.ne',hx.ne',(Real.rpow_pos_of_pos hx (a+1)).ne']
  have hkA : k*(a/|-(K*|p.1|^(a+2))|) = (a+a*(a+1))/|p.1| := by
    rw [← hY]
    exact vCurve_deriv_mul_csq_div hd hΛ hp.1.2.1
  obtain ⟨hU,hSmall,hR,hGamma⟩ := hInterior p hp
  obtain ⟨hTheta,hGammaC,hRC⟩ := hCurve p hp
  change abs (θ z^2*partialV D r z-a/|vCurve d Λ p.1|) ≤
    A*(|p.1|^(2-α)*|vCurve d Λ p.1|^(-1:ℝ)) at hTheta
  change |r z-(vCurve d Λ p.1-p.1)/2| ≤ _ at hRC
  rw [hY] at hTheta hRC
  obtain ⟨hγ,hγC,_,_,_,hEq,_⟩ := hXi p hp
  have hPoint := (riiXi_point_bounds ha ha1 hA hCP hK (abs_pos.mpr hΛ.ne)
    hp.1.2.1 hU hk hγ hγC hSmall hKratio hkA hTheta hGammaC hR hRC hGamma).2.2
  have hSC : A*(a+2)+(2*A*T+4*max CP (K/2+A)*T) ≤ C := by
    apply le_trans _ (le_max_left _ _)
    dsimp only [S,R]
    have hRcap : max CP (K/2+A) ≤ max CP (Kmax/2+A) :=
      max_le_max le_rfl (by linarith only [hKmax])
    nlinarith only [mul_le_mul_of_nonneg_right hRcap hT.le,
      mul_le_mul_of_nonneg_left (show a+2 ≤ 3 by linarith only [ha1]) hA.le]
  have hErr := hPoint.trans (mul_le_mul_of_nonneg_right hSC (by positivity))
  obtain ⟨hBulk,hBulk0⟩ := riiXi_integral_error_bound hd hΛ hCorner D Ω r φ hSub hSol hrv p hp
  have hBulk' := hBulk.trans (mul_le_mul_of_nonneg_right (le_max_right S _) hBulk0)
  let Aerr := k*(θ z^2*partialV D r z)-(a+α)/|p.1|
  let Berr := (ξ p-1)*|p.1|^(1-α)-|Λ|/2*γC p.1*(r p*ξ p-r z)
  let Cerr := ∫ y in vCurve d Λ p.1..p.2,
    ((Λ/2)*γ (p.1,y)*partialV D r (p.1,y)-partialU D φ (p.1,y)*partialV D φ (p.1,y))
  have hAB : |Aerr|+|Berr| ≤ C*|p.1|^(1-α) := hErr
  have hIeq : I p = Aerr+Berr-Cerr := by
    change (ξ p-1)*|p.1|^(1-α)-(a+α)/|p.1|-
      partialU E (fun q => Real.log (ξ q)) p = _
    rw [hEq]
    dsimp only [Aerr,Berr,Cerr,k,z,K,α,a,ξ,γC]
    ring
  rw [hIeq,mul_add]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans hAB) hBulk')

end CriticalCollapse.Prio12
