module

public import CriticalCollapse.Proofs.RiiOwnerB.SecondScalarIntegral
public import CriticalCollapse.Proofs.RiiOwnerB.FinalMixedBound
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarThirdWave

@[expose] public section

namespace CriticalCollapse.RrChainC

open Set DoubleNull RiiOwnerB

/-- RR-64-B2-SIDES (RR-64-B-C23 §4.2, source L.1735–1741):
the weighted outgoing second scalar bound on a closed slice of either
smooth side in the corrected chart. The differentiated wave transport
and all seven power integrals are evaluated with a real index. -/
theorem rr64b2Sides_secondScalarEstimate {Λ u a V q m K L C A B T : ℝ}
    (hua : u ≤ a) (ha : a < 0) (hV : V ≠ 0) (hu1 : |u| ≤ 1)
    (hq : 1 / 2 ≤ q) (hK : 0 ≤ K) (hL : 0 ≤ L) (hVL : |V| ≤ L)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcurve : |V|^m * |a|^(-1:ℝ) ≤ K)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hpos : ∀ p ∈ D, 0 < r p)
    (hseg : ∀ t ∈ Icc u a, (t,V) ∈ D)
    (hpi : ∀ t ∈ Icc u a, (t,V) ∈ closure (interior D))
    (hrad : ∀ t ∈ Icc u a, |t|/4 ≤ r (t,V))
    (hrv : ∀ t ∈ Icc u a, |partialV D r (t,V)| ≤ C*(|t|^(q+2)+|V|^(2*m-1)))
    (hrvv : ∀ t ∈ Icc u a, |partialV D (partialV D r) (t,V)| ≤
      C*(|t|^(2*q+3)+|t|^(q+2)* (|V|^(m-1)*|a|^(-(1/2):ℝ))+|V|^(2*m-2)))
    (hφu : ∀ t ∈ Icc u a, |partialU D φ (t,V)| ≤ A*|t|^(-1:ℝ))
    (hφuv : ∀ t ∈ Icc u a, |partialU D (partialV D φ) (t,V)| ≤
      B*(|V|^(m-1)*|t|^(-(3/2):ℝ)+|t|^q))
    (hφv : |partialV D φ (u,V)| ≤ B*(|V|^(m-1)*|u|^(-(1/2):ℝ)+|u|^(q+1)))
    (htrace : |partialV D (fun p => Real.sqrt (r p)*partialV D φ p) (a,V)| ≤ T*|V|^(m-2)) :
    let J := 14*(4*C^2*A+C*A+C*B)*(1+K^2+K+L)
    |Real.sqrt (r (u,V))*partialV D (partialV D φ) (u,V)| ≤
      (T+J*(1+K)+C*B*(1+L+K^2+K*L))*(|V|^(m-2)+|u|^(2*q+5/2)) := by
  intro J
  let g : ℝ × ℝ → ℝ := fun p =>
    (1/(2*Real.sqrt (r p)))*partialV D r p*partialU D φ p
  have hSol2 : IsDoubleNullSolution 2 Λ D Ω r φ :=
    ⟨by norm_num,hSol.2.1,hSol.2.2.1.of_le (by norm_num),hSol.2.2.2.1.of_le (by norm_num),
      hSol.2.2.2.2.1.of_le (by norm_num),hSol.2.2.2.2.2⟩
  have hY := abs_pos.mpr hV
  have hX := abs_pos.mpr (hua.trans_lt ha).ne
  have hEndpoint : |a| ≤ |u| := by rw [abs_of_neg ha,abs_of_neg (hua.trans_lt ha)]; linarith
  have hspan := scalarSecond_integral hSol hpos hua hseg hpi
  have hInt := secondScalar_integral_bound (g := fun t => partialV D g (t,V))
    hua ha hu1 hY hq hK hL (show 0 ≤ 4*C^2*A+C*A+C*B by positivity) hVL hcurve
    (fun t ht => by
      have ht0 := ht.2.trans_lt ha
      have hp := hseg t ht
      have h := secondScalar_pointwise_majorant (abs_pos.mpr ht0.ne) hY (hrad t ht)
        hC hA hB (show 0 ≤ |V|^(m-1)*|a|^(-(1/2):ℝ) by positivity)
        (hrv t ht) (hrvv t ht) (hφu t ht) (hφuv t ht)
      simpa only [g,secondScalar_integrand_expansion hSol2 hp (hpi t ht) (hpos _ hp),
        abs_of_neg ht0] using h)
  have hp := hseg u ⟨le_rfl,hua⟩
  have hr := hpos _ hp
  have hsqrt := ((hSol.2.2.2.1.differentiableOn (by norm_num)) _ hp).hasFDerivWithinAt.sqrt hr.ne'
  have hsqrtV : partialV D (fun p => Real.sqrt (r p)) (u,V) =
      partialV D r (u,V)/(2*Real.sqrt (r (u,V))) := by
    rw [partialV_eq_of_hasFDerivWithinAt hsqrt (hSol.2.1 _ hp)]
    simp [partialV, div_eq_mul_inv, mul_comm]
  have hweight : partialV D (fun p => Real.sqrt (r p)*partialV D φ p) (u,V) =
      partialV D r (u,V)/(2*Real.sqrt (r (u,V)))*partialV D φ (u,V) +
        Real.sqrt (r (u,V))*partialV D (partialV D φ) (u,V) := by
    rw [partialV_mul (hSol.2.1 _ hp) hsqrt.differentiableWithinAt
      (differentiableWithinAt_partialV hSol2.2.2.2.2.1 hSol.2.1 hp),hsqrtV]
  exact finalScalar_second_bound hX hY (abs_pos.mpr ha.ne) hEndpoint hu1 (by linarith only [hq])
    hK hL hVL hcurve (hrad u ⟨le_rfl,hua⟩) hC hB (hrv u ⟨le_rfl,hua⟩) hφv
    htrace hInt (by dsimp [J]; positivity) hspan hweight

/-- RR-64-B2-SIDES (RR-64-B-C23 §4.2, second clause):
the mixed third scalar bound follows from the actual commuted wave
equation, first-order estimates, and the two second-order estimates.
The real-index interpolation bound is the one in review F-3. -/
theorem rr64b2Sides_mixedScalarEstimate {Λ u a V q m K L C B A E S J : ℝ}
    (hua : u ≤ a) (ha : a < 0) (hV : V ≠ 0) (hu1 : |u| ≤ 1)
    (hq : 0 ≤ q) (hK : 0 ≤ K) (hL : 0 ≤ L) (hVL : |V| ≤ L)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hA : 0 ≤ A) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hcurve : |V|^m * |a|^(-1:ℝ) ≤ K)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hpi : D ⊆ closure (interior D))
    (hp : (u,V) ∈ D) (hrad : |u|/4 ≤ r (u,V))
    (hru : |partialU D r (u,V)| ≤ C+1)
    (hrv : |partialV D r (u,V)| ≤ C*(|u|^(q+2)+|V|^(2*m-1)))
    (hruv : |partialU D (partialV D r) (u,V)| ≤ C*|u|^(q+1))
    (hrvv : |partialV D (partialV D r) (u,V)| ≤
      E*(|u|^(2*q+3)+|u|^(q+2)*(|V|^(m-1)*|a|^(-(1/2):ℝ))+|V|^(2*m-2)))
    (hφu : |partialU D φ (u,V)| ≤ A*|u|^(-1:ℝ))
    (hφv : |partialV D φ (u,V)| ≤ B*(|V|^(m-1)*|u|^(-(1/2):ℝ)+|u|^(q+1)))
    (hφuv : |partialU D (partialV D φ) (u,V)| ≤ B*(|V|^(m-1)*|u|^(-(3/2):ℝ)+|u|^q))
    (hφvv : |Real.sqrt (r (u,V))*partialV D (partialV D φ) (u,V)| ≤
      S*(|V|^(m-2)+|u|^(2*q+5/2)))
    (hinterp : |u|^q*(|V|^(m-1)*|a|^(-(1/2):ℝ)) ≤ J*(|u|^(-(3/2):ℝ)*|V|^(m-2)+|u|^(2*q+1))) :
    |partialU D (partialV D (partialV D φ)) (u,V)| ≤
      2*(3*C*B*(1+L+K^2+K*L)+C*B*(1+L)+(C+1)*(2*S)+E*A*(1+J+K))*
        (|V|^(m-2)*|u|^(-(3/2):ℝ)+|u|^(2*q+1)) := by
  have hu := hua.trans_lt ha
  have hEndpoint : |a| ≤ |u| := by rw [abs_of_neg ha,abs_of_neg hu]; linarith
  exact finalScalar_mixed_bound (abs_pos.mpr hu.ne) (abs_pos.mpr hV) (abs_pos.mpr ha.ne)
    hEndpoint hu1 hq hK hL hVL hcurve hrad hC hB hA hE hS hru hrv hruv hrvv
    hφu hφv hφuv hφvv hinterp (scalarThird_differentiated_wave hSol hpi hp)

end CriticalCollapse.RrChainC
