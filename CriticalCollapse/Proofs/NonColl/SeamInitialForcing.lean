module

public import CriticalCollapse.Proofs.Ode4.BN08Commuted
public import CriticalCollapse.Proofs.Ode4.BN08LapseJets
public import CriticalCollapse.Proofs.Ode4.BN08RadiusJets

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter
open scoped Topology

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, second scalar integral).
The first-order joint traces determine the mixed wave sources, the second
outgoing radius derivative, and the integrand for the weighted second
scalar derivative. Thus the pointwise convergence at this step uses
only first-order trace data. -/
theorem seamC3S1_secondScalarForcingTrace
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {R O A B P Q W : ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ) (hpos : ∀ x ∈ D, 0 < r x)
    (hRpos : 0 < R) (hR : Tendsto r (𝓝[D] p) (𝓝 R))
    (hO : Tendsto Ω (𝓝[D] p) (𝓝 O))
    (hA : Tendsto (partialU D r) (𝓝[D] p) (𝓝 A))
    (hB : Tendsto (partialV D r) (𝓝[D] p) (𝓝 B))
    (hP : Tendsto (partialU D φ) (𝓝[D] p) (𝓝 P))
    (hQ : Tendsto (partialV D φ) (𝓝[D] p) (𝓝 Q))
    (hW : Tendsto (partialV D (fun x => Real.log (Ω x))) (𝓝[D] p) (𝓝 W)) :
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    let H := U (V r)
    let Ms := -(A * Q + B * P) / (2 * R)
    let Hs := Λ / 2 * (O * R)
    let R₂ := W * B - R * Q ^ 2
    Tendsto M (𝓝[D] p) (𝓝 Ms) ∧
      Tendsto H (𝓝[D] p) (𝓝 Hs) ∧
      Tendsto (V (V r)) (𝓝[D] p) (𝓝 R₂) ∧
      Tendsto (fun x => (-3 * V r x * M x - H x * V φ x -
        V (V r) x * U φ x) / (2 * Real.sqrt (r x))) (𝓝[D] p)
        (𝓝 ((-3 * B * Ms - Hs * Q - R₂ * P) / (2 * Real.sqrt R))) := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, hM_eq, _, hH_eq⟩ := Ode4.bn08_sources hsol (by norm_num) hpos
  have hmem : ∀ᶠ x in 𝓝[D] p, x ∈ D := self_mem_nhdsWithin
  have htwo : Tendsto (fun _ : ℝ × ℝ => (2 : ℝ)) (𝓝[D] p) (𝓝 2) := tendsto_const_nhds
  have hM := (((hA.mul hQ).add (hB.mul hP)).neg.div (htwo.mul hR)
    (mul_ne_zero two_ne_zero hRpos.ne')).congr'
      (hmem.mono (fun x hx => (hM_eq hx).symm))
  have hH : Tendsto (partialU D (partialV D r)) (𝓝[D] p) (𝓝 (Λ / 2 * (O * R))) := by
    apply (tendsto_const_nhds.mul (hO.mul hR)).congr'
    filter_upwards [hmem] with x hx
    rw [hH_eq hx]
    unfold Ode4.bn08RadiusSource
    ring
  have hR₂ := ((hW.mul hB).sub (hR.mul (hQ.pow 2))).congr'
    (hmem.mono (fun x hx => (Ode4.bn08_radius_constraint hsol (by norm_num) hx).symm))
  have hneg : Tendsto (fun _ : ℝ × ℝ => (-3 : ℝ)) (𝓝[D] p) (𝓝 (-3)) := tendsto_const_nhds
  exact ⟨hM, hH, hR₂, ((((hneg.mul hB).mul hM).sub (hH.mul hQ)).sub (hR₂.mul hP)).div
    (htwo.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hR))
    (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hRpos).ne')⟩

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, third scalar integral).
After the second scalar and log-lapse traces have been obtained, the
commuted wave and Ray equations determine the third scalar integrand.
The third scalar jet itself is absent from its forcing. -/
theorem seamC3S1_thirdScalarForcingTrace
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {R O A B P Q W Q₂ W₂ : ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ) (hpos : ∀ x ∈ D, 0 < r x)
    (hcl : D ⊆ closure (interior D))
    (hRpos : 0 < R) (hR : Tendsto r (𝓝[D] p) (𝓝 R))
    (hO : Tendsto Ω (𝓝[D] p) (𝓝 O))
    (hA : Tendsto (partialU D r) (𝓝[D] p) (𝓝 A))
    (hB : Tendsto (partialV D r) (𝓝[D] p) (𝓝 B))
    (hP : Tendsto (partialU D φ) (𝓝[D] p) (𝓝 P))
    (hQ : Tendsto (partialV D φ) (𝓝[D] p) (𝓝 Q))
    (hW : Tendsto (partialV D (fun x => Real.log (Ω x))) (𝓝[D] p) (𝓝 W))
    (hQ₂ : Tendsto (partialV D (partialV D φ)) (𝓝[D] p) (𝓝 Q₂))
    (hW₂ : Tendsto (partialV D (partialV D (fun x => Real.log (Ω x)))) (𝓝[D] p) (𝓝 W₂)) :
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    let H := U (V r)
    let Ms := -(A * Q + B * P) / (2 * R)
    let Hs := Λ / 2 * (O * R)
    let R₂ := W * B - R * Q ^ 2
    let R₃ := W₂ * B + W * R₂ - B * Q ^ 2 - 2 * R * Q * Q₂
    let M₁ := (-A * Q₂ - 3 * B * Ms - Hs * Q - R₂ * P) / (2 * R)
    let H₁ := Λ / 2 * (O * W * R + O * B)
    Tendsto (V M) (𝓝[D] p) (𝓝 M₁) ∧
      Tendsto (V H) (𝓝[D] p) (𝓝 H₁) ∧
      Tendsto (V (V (V r))) (𝓝[D] p) (𝓝 R₃) ∧
      Tendsto (fun x => (-5 * V r x * V M x - 4 * V (V r) x * M x -
        2 * H x * V (V φ) x - V H x * V φ x - V (V (V r)) x * U φ x) /
          (2 * Real.sqrt (r x))) (𝓝[D] p)
        (𝓝 ((-5 * B * M₁ - 4 * R₂ * Ms - 2 * Hs * Q₂ - H₁ * Q - R₃ * P) /
          (2 * Real.sqrt R))) := by
  dsimp only
  obtain ⟨hM, hH, hR₂, _⟩ :=
    seamC3S1_secondScalarForcingTrace hsol hpos hRpos hR hO hA hB hP hQ hW
  have hmem : ∀ᶠ x in 𝓝[D] p, x ∈ D := self_mem_nhdsWithin
  have hc (c : ℝ) : Tendsto (fun _ : ℝ × ℝ => c) (𝓝[D] p) (𝓝 c) := tendsto_const_nhds
  have hM₁ := ((((hA.neg.mul hQ₂).sub (((hc 3).mul hB).mul hM)).sub
      (hH.mul hQ)).sub (hR₂.mul hP)).div ((hc 2).mul hR)
    (mul_ne_zero two_ne_zero hRpos.ne')
  have hM₁ : Tendsto (partialV D (partialU D (partialV D φ))) (𝓝[D] p)
      (𝓝 ((-A * Q₂ - 3 * B * (-(A * Q + B * P) / (2 * R)) -
        Λ / 2 * (O * R) * Q - (W * B - R * Q ^ 2) * P) / (2 * R))) := by
    apply hM₁.congr'
    filter_upwards [hmem] with x hx
    symm
    apply (eq_div_iff (mul_ne_zero two_ne_zero (hpos x hx).ne')).2
    have he := (Ode4.bn08_phi_commuted hsol (by norm_num) hpos hcl hx).1
    linear_combination he
  have hO₁ := (hO.mul hW).congr' (hmem.mono (fun x hx =>
    (Ode4.bn08_lapse_jets hsol.2.1 hsol.2.2.1 hsol.2.2.2.2.2.1 hx).1.symm))
  have hH₁ := ((hc (Λ / 2)).mul ((hO₁.mul hR).add (hO.mul hB))).congr'
    (hmem.mono (fun x hx => (Ode4.bn08_radius_source_derivative hsol (by norm_num) hx).symm))
  have hR₃ := ((((hW₂.mul hB).add (hW.mul hR₂)).sub (hB.mul (hQ.pow 2))).sub
    ((((hc 2).mul hR).mul hQ).mul hQ₂)).congr'
      (hmem.mono (fun x hx => (Ode4.bn08_radius_recursion hsol (by norm_num) hx).2.1.symm))
  exact ⟨hM₁, hH₁, hR₃, ((((((hc (-5)).mul hB).mul hM₁).sub
    (((hc 4).mul hR₂).mul hM)).sub (((hc 2).mul hH).mul hQ₂)).sub
      (hH₁.mul hQ) |>.sub (hR₃.mul hP)).div
    ((hc 2).mul (Real.continuous_sqrt.continuousAt.tendsto.comp hR))
    (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hRpos).ne')⟩

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, second lapse integral).
The lapse integrand at order two has a joint trace once the second
outgoing scalar derivative does. It uses only the first lapse jet. -/
theorem seamC3S1_secondLapseForcingTrace
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {O P Q Ms W Q₂ : ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hO : Tendsto Ω (𝓝[D] p) (𝓝 O))
    (hP : Tendsto (partialU D φ) (𝓝[D] p) (𝓝 P))
    (hQ : Tendsto (partialV D φ) (𝓝[D] p) (𝓝 Q))
    (hM : Tendsto (partialU D (partialV D φ)) (𝓝[D] p) (𝓝 Ms))
    (hW : Tendsto (partialV D (fun x => Real.log (Ω x))) (𝓝[D] p) (𝓝 W))
    (hQ₂ : Tendsto (partialV D (partialV D φ)) (𝓝[D] p) (𝓝 Q₂)) :
    let U := partialU D
    let V := partialV D
    Tendsto (fun x => -(U φ x * V (V φ) x + U (V φ) x * V φ x) + Λ / 2 * V Ω x)
      (𝓝[D] p) (𝓝 (-(P * Q₂ + Ms * Q) + Λ / 2 * (O * W))) := by
  dsimp only
  have hmem : ∀ᶠ x in 𝓝[D] p, x ∈ D := self_mem_nhdsWithin
  have hO₁ := (hO.mul hW).congr' (hmem.mono (fun x hx =>
    (Ode4.bn08_lapse_jets hsol.2.1 hsol.2.2.1 hsol.2.2.2.2.2.1 hx).1.symm))
  exact ((hP.mul hQ₂).add (hM.mul hQ)).neg.add (tendsto_const_nhds.mul hO₁)

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, third lapse integral).
After the third outgoing scalar trace, the third lapse integrand has
a joint trace determined by the already established second lapse
and commuted scalar data. -/
theorem seamC3S1_thirdLapseForcingTrace
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {O P Q Ms M₁ W W₂ Q₂ Q₃ : ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hO : Tendsto Ω (𝓝[D] p) (𝓝 O))
    (hP : Tendsto (partialU D φ) (𝓝[D] p) (𝓝 P))
    (hQ : Tendsto (partialV D φ) (𝓝[D] p) (𝓝 Q))
    (hM : Tendsto (partialU D (partialV D φ)) (𝓝[D] p) (𝓝 Ms))
    (hM₁ : Tendsto (partialV D (partialU D (partialV D φ))) (𝓝[D] p) (𝓝 M₁))
    (hW : Tendsto (partialV D (fun x => Real.log (Ω x))) (𝓝[D] p) (𝓝 W))
    (hW₂ : Tendsto (partialV D (partialV D (fun x => Real.log (Ω x)))) (𝓝[D] p) (𝓝 W₂))
    (hQ₂ : Tendsto (partialV D (partialV D φ)) (𝓝[D] p) (𝓝 Q₂))
    (hQ₃ : Tendsto (partialV D (partialV D (partialV D φ))) (𝓝[D] p) (𝓝 Q₃)) :
    let U := partialU D
    let V := partialV D
    Tendsto (fun x => -(U φ x * V (V (V φ)) x + 2 * U (V φ) x * V (V φ) x +
      V (U (V φ)) x * V φ x) + Λ / 2 * V (V Ω) x) (𝓝[D] p)
      (𝓝 (-(P * Q₃ + 2 * Ms * Q₂ + M₁ * Q) + Λ / 2 * (O * (W ^ 2 + W₂)))) := by
  dsimp only
  have hmem : ∀ᶠ x in 𝓝[D] p, x ∈ D := self_mem_nhdsWithin
  have hO₂ := (hO.mul ((hW.pow 2).add hW₂)).congr' (hmem.mono (fun x hx =>
    (Ode4.bn08_lapse_jets hsol.2.1 hsol.2.2.1 hsol.2.2.2.2.2.1 hx).2.1.symm))
  have htwo : Tendsto (fun _ : ℝ × ℝ => (2 : ℝ)) (𝓝[D] p) (𝓝 2) := tendsto_const_nhds
  exact (((hP.mul hQ₃).add ((htwo.mul hM).mul hQ₂)).add (hM₁.mul hQ)).neg.add
    (tendsto_const_nhds.mul hO₂)

end CriticalCollapse.NonColl
