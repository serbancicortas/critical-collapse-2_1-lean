module

public import CriticalCollapse.Proofs.RrChainC.StripActualScalarPast
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.5–2.6, 2.10): transfer
the actual A1 and A2 improvement to the derivatives of the ambient
solution, using just the local closed rectangle. On a collapsed
rectangle the corresponding characteristic trace makes both energies zero. -/
theorem strip2B_scalarPastRestriction {n : ℕ} (hn : 4 ≤ n)
    {eta Λ K C CI CO M1 M2 m1 m2 : ℝ}
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (hK : 1 ≤ K) (hC : 0 ≤ C) (hCI : 0 ≤ CI) (hCO : 0 ≤ CO)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hm1 : 0 < m1) (hm2 : 0 < m2) :
    let x := (n : ℝ)⁻¹
    let a := 1-x/2
    let q := (n : ℝ)-1
    let rho := (6*x-x^2)/4
    let d1 := 2+x/2-x^2/8-2*eta
    let d2 := (5*x-x^2)/4-2*eta
    ∃ U0 > 0, U0 ≤ 1 ∧ ∀ {T U W V : ℝ}, 0 < T → T ≤ U → U ≤ U0 → 0 < W →
      V ∈ Icc (-W) 0 → W ≤ K*T^rho →
      ∀ {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
        let Q := Icc (-U) (-T) ×ˢ Icc (-W) V
        let ψ := stripPsi (-T) (-W) φ
        let f := partialU D ψ
        let g := partialV D ψ
        IsDoubleNullSolution 2 Λ D Ω r φ → Q ⊆ D → ContDiffOn ℝ 1 ψ D →
        (∀ t ∈ Icc (-W) V, (∫ s in -U..-T, |s|^a*f (s,t)^2) ≤ M2*U^d2) →
        ((∫ s in -U..-T, ∫ t in -W..V, |s|⁻¹ * g (s,t)^2) ≤ M1*U^d1) →
        (∀ s ∈ Icc (-U) (-T), |partialU D φ (s,-W)| ≤ CI*|s|^(-1 : ℝ)) →
        (∀ v ∈ Icc (-W) V,
          |partialV D φ (-T,v)| ≤ CO*(T^(a+1)+|v|^q*T^(-(1/2 : ℝ)))) →
        (∀ p ∈ Q, |p.1|/4 ≤ r p ∧ |r p-|p.1|/2| ≤ C*|p.1|^(a+2) ∧
          |partialU D r p+1/2| ≤ C*|p.1|^(a+1) ∧
          |partialV D r p| ≤ C*(|p.1|^(a+2)+|p.2|^(2*q+1))) →
        ((∫ t in -W..V, g (-U,t)^2) +
          (∫ s in -U..-T, ∫ t in -W..V, |s|⁻¹ * g (s,t)^2) ≤ m1*U^d1) ∧
        ((∫ s in -U..-T, |s|^a*f (s,V)^2) ≤ m2*U^d2) := by
  intro x a q rho d1 d2
  obtain ⟨U0,hU0,hU01,H⟩ := strip2B_actualScalarPastImprovement (Λ := Λ) hn heta heta1 hK hC hCI hCO
    hM1 hM2 hm1 hm2
  refine ⟨U0,hU0,hU01,?_⟩
  intro T U W V hT hTU hU hW hV hwidth D Ω r φ Q ψ f g hsol hQD hψ hA hD hN hOut hgeo
  have hUp := hT.trans_le hTU
  have hT0 : |-T| ≠ 0 := abs_ne_zero.mpr (neg_ne_zero.mpr hT.ne')
  rcases hV.1.eq_or_lt with rfl | hV'
  · have hE : (∫ s in -U..-T, |s|^a*f (s,-W)^2) = 0 := by
      rcases hTU.eq_or_lt with rfl | hTU'
      · simp
      rw [← intervalIntegral.integral_zero (a := -U) (b := -T)]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (neg_le_neg hTU'.le)] at hs
      have hz := RiiEps.horizontal_zero_partial (f := ψ) (neg_lt_neg hTU')
        (fun s hs => hQD (show (s,-W) ∈ Q from ⟨hs,⟨le_rfl,le_rfl⟩⟩))
        (fun t _ => by simp [ψ,stripPsi,stripPhiA]) hs
      change |s|^a*f (s,-W)^2 = 0
      simp [f,hz]
    simp only [intervalIntegral.integral_same,intervalIntegral.integral_zero,add_zero,hE]
    exact ⟨by positivity,by positivity⟩
  rcases hTU.eq_or_lt with rfl | hTU'
  · have hE : (∫ t in -W..V, g (-T,t)^2) = 0 := by
      rw [← intervalIntegral.integral_zero (a := -W) (b := V)]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hV'.le] at ht
      have hzero (t : ℝ) (_ : t ∈ Icc (-W) V) : ψ (-T,t) = 0 := by
        change φ (-T,t) - (φ (-T,-W) + Real.sqrt (|-T|/|-T|) * (φ (-T,t)-φ (-T,-W))) = 0
        rw [div_self hT0,Real.sqrt_one]
        ring
      have hz := RiiEps.vertical_zero_partial (f := ψ) hV'
        (fun t ht => hQD (show (-T,t) ∈ Q from ⟨⟨le_rfl,le_rfl⟩,ht⟩))
        hzero ht
      change g (-T,t)^2 = 0
      simp [g,hz]
    simp only [intervalIntegral.integral_same,add_zero,hE]
    exact ⟨by positivity,by positivity⟩
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc (neg_lt_neg hTU')).prod (uniqueDiffOn_Icc hV')
  have hsQ := Model2.isDoubleNullSolution_mono hsol hQD hQ
  have hdu {j : ℝ × ℝ → ℝ} (hj : DifferentiableOn ℝ j D) (p : ℝ × ℝ) (hp : p ∈ Q) :
      partialU Q j p = partialU D j p := Model2.partialU_subset hQD hQ hp (hj p (hQD hp))
  have hdv {j : ℝ × ℝ → ℝ} (hj : DifferentiableOn ℝ j D) (p : ℝ × ℝ) (hp : p ∈ Q) :
      partialV Q j p = partialV D j p := Model2.partialV_subset hQD hQ hp (hj p (hQD hp))
  have hφ := hsol.2.2.2.2.1.differentiableOn (by norm_num)
  have hr := hsol.2.2.2.1.differentiableOn (by norm_num)
  have hψ' := hψ.differentiableOn (by norm_num)
  have hF (t : ℝ) (ht : t ∈ Icc (-W) V) :
      (∫ s in -U..-T, |s|^a*(partialU Q ψ (s,t))^2) =
        ∫ s in -U..-T, |s|^a*f (s,t)^2 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (neg_le_neg hTU'.le)] at hs
    change |s|^a*(partialU Q ψ (s,t))^2 = |s|^a*f (s,t)^2
    rw [hdu hψ' (s,t) (show (s,t) ∈ Q from ⟨hs,ht⟩)]
  have hG :
      (∫ s in -U..-T, ∫ t in -W..V, |s|⁻¹ * (partialV Q ψ (s,t))^2) =
        ∫ s in -U..-T, ∫ t in -W..V, |s|⁻¹ * g (s,t)^2 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (neg_le_neg hTU'.le)] at hs
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hV'.le] at ht
    change |s|⁻¹ * (partialV Q ψ (s,t))^2 = |s|⁻¹ * g (s,t)^2
    rw [hdv hψ' (s,t) (show (s,t) ∈ Q from ⟨hs,ht⟩)]
  have hG0 : (∫ t in -W..V, (partialV Q ψ (-U,t))^2) = ∫ t in -W..V, g (-U,t)^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hV'.le] at ht
    change (partialV Q ψ (-U,t))^2 = g (-U,t)^2
    rw [hdv hψ' (-U,t) (show (-U,t) ∈ Q from ⟨⟨le_rfl, neg_le_neg hTU'.le⟩,ht⟩)]
  have hout := H hT hTU' hU hW ⟨hV',hV.2⟩ hwidth hsQ
    (fun t ht => (hF t ht).trans_le (hA t ht)) (hG.trans_le hD)
    (fun s hs => by
      change |partialU Q φ (s,-W)| ≤ CI*|s|^(-1 : ℝ)
      rw [hdu hφ (s,-W) (show (s,-W) ∈ Q from ⟨hs,⟨le_rfl,hV.1⟩⟩)]
      exact hN s hs)
    (fun t ht => by
      change |partialV Q φ (-T,t)| ≤ CO*(T^(a+1)+|t|^q*T^(-(1/2 : ℝ)))
      rw [hdv hφ (-T,t) (show (-T,t) ∈ Q from ⟨⟨neg_le_neg hTU'.le,le_rfl⟩,ht⟩)]
      exact hOut t ht)
    (fun p hp => by
      change |p.1|/4 ≤ r p ∧ |r p-|p.1|/2| ≤ C*|p.1|^(a+2) ∧
        |partialU Q r p+1/2| ≤ C*|p.1|^(a+1) ∧
        |partialV Q r p| ≤ C*(|p.1|^(a+2)+|p.2|^(2*q+1))
      rw [hdu hr p hp,hdv hr p hp]
      exact hgeo p hp)
  change ((∫ t in -W..V, (partialV Q ψ (-U,t))^2) +
      (∫ s in -U..-T, ∫ t in -W..V, |s|⁻¹ * (partialV Q ψ (s,t))^2) ≤ m1*U^d1) ∧
    ((∫ s in -U..-T, |s|^a*(partialU Q ψ (s,V))^2) ≤ m2*U^d2) at hout
  rw [hG0,hG,hF V ⟨hV.1,le_rfl⟩] at hout
  exact hout

end CriticalCollapse.RrChainC
