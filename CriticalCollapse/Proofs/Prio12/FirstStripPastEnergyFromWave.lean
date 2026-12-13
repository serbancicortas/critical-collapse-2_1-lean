module

public import CriticalCollapse.Proofs.Prio12.FirstStripPastEnergyImprovement
public import CriticalCollapse.Proofs.Prio12.FirstStripWave

@[expose] public section

namespace CriticalCollapse.Prio12
open Set MeasureTheory DoubleNull EpsChainB

/-- RR-64-B1, RR64B-CLOSE §§3.2–3.4. The local half-size scalar energies
follow from the frozen wave equation in the negative power chart.
The coefficient and residual continuity and the scalar splitting
are derived on the covered chart. -/
theorem rr64b1_pastEnergyFromWave
    (n Kmax C : ℝ) (hn : 4 ≤ n) (hKmax : 1 ≤ Kmax) (hC : 0 ≤ C) :
    ∃ U > 0, ∀ {d Λ m K uIn t : ℝ}, n-0.02 ≤ m → m ≤ n → 0 < K → K ≤ Kmax →
      t < 0 → RiiEps.squareParameter m = d^2 → n*|Λ| ≤ C → 2*m ≤ C →
      let a := RiiEps.squareParameter m
      let α := RiiEps.alphaParameter m
      let β := 2-α
      let δ₁ := RiiEps.energyOne m
      let δ₂ := RiiEps.energyTwo m
      let VC := fun u : ℝ => -(K*|u|^β)
      let uC := fun W : ℝ => -(|W|/K)^(1/β)
      let E := {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ VC t}
      ∀ {T L : Set (ℝ × ℝ)} {Ω r φ Φ : ℝ × ℝ → ℝ},
      let ψ := fun q => φ q-Φ q
      let f := partialU T ψ
      let g := partialV T ψ
      let fa := partialU T Φ
      let ga := partialV T Φ
      let κ := m*(4:ℝ)^(-2*a)*|Λ| *(a+2)⁻¹
      let J := fun q : ℝ × ℝ => 2*m*|q.2|^(2*m-1)
      let B := fun q : ℝ × ℝ => |q.1|⁻¹*J q+κ*|q.1|^(a+1)
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart (2*m) q.2)
      let R := fun q : ℝ × ℝ => partialU T r q/r q+|q.1|⁻¹
      let S := fun q : ℝ × ℝ => partialV T r q/r q-2*J q*dvRA d Λ (w q)/|q.1|
      let F := fun q => 2*partialU T ga q-|q.1|⁻¹*ga q+B q*fa q
      let Q := fun p : ℝ × ℝ =>
        {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
      T ⊆ E → T ⊆ closure (interior T) →
      (∀ p ∈ T, Q p ⊆ T) →
      L ⊆ T → (∀ p ∈ L, Q p ⊆ L) →
      IsDoubleNullSolution 2 Λ T Ω r φ → (∀ p ∈ T, 0 < r p) → ContDiffOn ℝ 2 Φ T →
      (∀ p ∈ L,
        (∫ W in VC p.1..p.2, (g (p.1,W))^2) +
          (∫ q in Q p, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)) ≤ |p.1|^δ₁ ∧
        (∫ x in p.1..uC p.2, |x|^a*(f (x,p.2))^2) ≤ |p.1|^δ₂) →
      ∀ p ∈ L, |p.1| ≤ U →
      (∀ q ∈ Q p, |fa q| ≤ C*|q.1|⁻¹ ∧
        |ga q| ≤ C*(|q.1|^(-(1/2:ℝ))*|q.2|^(m-1)) ∧
        |R q| ≤ C*|q.1|^a ∧
        |S q| ≤ C*(|q.1|^(1-α)*(|q.2|^(2*m-1)+|q.1|^(a+2)))) →
      (∫ q in Q p, |F q*g q| ∂(volume.prod volume)) ≤ C*|p.1|^(δ₁/2+1+(4*m-1)/(8*m^2)) →
      (∫ q in Q p, |q.1|^a*|F q*f q| ∂(volume.prod volume)) ≤ C*|p.1|^(δ₂/2+a+2-α) →
      (∫ W in VC p.1..p.2, (g (uC W,W))^2) ≤ C*|p.1|^(2+(4*m-1)/(4*m^2)) →
      (∫ u in p.1..uC p.2, |u|^a*(f (u,VC u))^2) ≤ C*|p.1|^((5*m-1)/(2*m^2)) →
      (∫ W in VC p.1..p.2, (g (p.1,W))^2) +
        (∫ q in Q p, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)) ≤ (1/2)*|p.1|^δ₁ ∧
      (∫ x in p.1..uC p.2, |x|^a*(f (x,p.2))^2) ≤ (1/2)*|p.1|^δ₂ := by
  obtain ⟨U,hU,H⟩ := rr64b1_pastEnergyImprovement n Kmax C hn hKmax hC
  refine ⟨U,hU,?_⟩
  intro d Λ m K uIn t hml hmn hK hKK ht haEq hΛC hmC a α β δ₁ δ₂ VC uC E T L Ω r φ Φ
    ψ f g fa ga κ J B w R S F Q hTE hCl hPast hLT hPastL hSol hRad hΦ hEnergy
    p hp hpU hCoeff hRes₁ hRes₂ hFlux₁ hFlux₂
  have hm := RiiEps.real_parameter_lower hn hml
  have hm₀ : 0 < m := by linarith only [hm]
  have ha₀ : 0 ≤ a := by
    change 0 ≤ RiiEps.squareParameter m
    rw [haEq]
    exact sq_nonneg d
  have ha₁ : a < 1 := by
    change 1-1/(2*m) < 1
    linarith only [one_div_pos.mpr (show 0 < 2*m by positivity)]
  have hIndex : 2*m*(1-d^2) = 1 := by
    rw [← haEq]
    unfold RiiEps.squareParameter
    field_simp
    ring
  have hβ : 0 < β := by
    change 0 < 2-a*(a+1)
    nlinarith only [mul_pos (sub_pos.mpr ha₁) (show 0 < a+2 by linarith only [ha₀])]
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hκC : κ ≤ C := by
    have hfour : (4 : ℝ)^(-2*a) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [ha₀])
    have hainv : (a+2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [ha₀])
    calc
      κ ≤ n*1*|Λ| *1 := by dsimp only [κ]; gcongr
      _ = n*|Λ| := by ring
      _ ≤ C := hΛC
  have hNeg (q : ℝ × ℝ) (hq : q ∈ T) : q.1 < 0 ∧ q.2 < 0 :=
    ⟨(hTE hq).2.1.trans_lt ht, (hTE hq).2.2.2.trans_lt
      (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) β)))⟩
  have hT := hSol.2.1
  have hr : ContDiffOn ℝ 2 r T := hSol.2.2.2.1.of_le (by norm_num)
  have hφ := hSol.2.2.2.2.1
  have hInv : ContinuousOn (fun q : ℝ × ℝ => |q.1|⁻¹) T :=
    continuousOn_fst.abs.inv₀ (fun q hq => abs_ne_zero.mpr (hNeg q hq).1.ne)
  have hUpow (e : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.1|^e) T :=
    continuousOn_fst.abs.rpow_const (fun q hq => Or.inl (abs_ne_zero.mpr (hNeg q hq).1.ne))
  have hJ : ContinuousOn J T :=
    (continuousOn_snd.abs.rpow_const (fun q hq => Or.inl (abs_ne_zero.mpr (hNeg q hq).2.ne))).const_mul _
  have hB : ContinuousOn B T := (hInv.mul hJ).add ((hUpow _).const_mul _)
  have hR : ContinuousOn R T :=
    (((contDiffOn_partialU (n := 1) hr hT).continuousOn).div hr.continuousOn
      (fun q hq => (hRad q hq).ne')).add hInv
  have hS : ContinuousOn S T := by
    refine (((contDiffOn_partialV (n := 1) hr hT).continuousOn.div hr.continuousOn
      (fun q hq => (hRad q hq).ne')).sub hB).congr ?_
    intro q hq
    have h := strip2B_realFirstStripWaveCoefficient (Λ := Λ) (hNeg q hq).1 (hNeg q hq).2 hIndex
    dsimp only [S,B,J,w,κ]
    rw [h]
    rw [show a = d^2 from haEq]
    rfl
  have hga := contDiffOn_partialV (n := 1) hΦ hT
  have hfa := contDiffOn_partialU (n := 1) hΦ hT
  have hF : ContinuousOn F T :=
    (((contDiffOn_partialU (n := 0) hga hT).continuousOn.const_mul _).sub
      (hInv.mul hga.continuousOn)).add (hB.mul hfa.continuousOn)
  have hWave0 := strip2B_realFirstStripErrorWave hIndex hSol hΦ hNeg
    (fun q hq => (hRad q hq).ne')
  have hWave (q : ℝ × ℝ) (hq : q ∈ T) :
      2*partialU T g q-|q.1|⁻¹*g q+B q*f q =
        -(F q+R q*(g q+ga q)+S q*(f q+fa q)) := by
    have hu : f q = partialU T φ q-fa q := partialU_sub (hT q hq)
      (hφ.differentiableOn (by norm_num) q hq) (hΦ.differentiableOn (by norm_num) q hq)
    have hv : g q = partialV T φ q-ga q := partialV_sub (hT q hq)
      (hφ.differentiableOn (by norm_num) q hq) (hΦ.differentiableOn (by norm_num) q hq)
    have hW := hWave0.2 q hq
    change 2*partialU T g q-|q.1|⁻¹*g q+
      (|q.1|⁻¹*J q+m*(4:ℝ)^(-2*d^2)*|Λ| *(d^2+2)⁻¹*|q.1|^(d^2+1))*f q =
      -(2*partialU T ga q-|q.1|⁻¹*ga q+
        (|q.1|⁻¹*J q+m*(4:ℝ)^(-2*d^2)*|Λ| *(d^2+2)⁻¹*|q.1|^(d^2+1))*fa q)-
        R q*partialV T φ q-S q*partialU T φ q at hW
    rw [← show a = d^2 from haEq] at hW
    change 2*partialU T g q-|q.1|⁻¹*g q+B q*f q =
      -F q-R q*partialV T φ q-S q*partialU T φ q at hW
    rw [hW,hu,hv]
    ring
  have hQT := (hPastL p hp).trans hLT
  exact H hml hmn hK hKK ht hκ hκC hmC hTE hT hCl hPast hLT hPastL
    hWave0.1 hΦ hWave hEnergy p hp hpU (hR.mono hQT) (hS.mono hQT) (hF.mono hQT)
    hCoeff hRes₁ hRes₂ hFlux₁ hFlux₂

end CriticalCollapse.Prio12
