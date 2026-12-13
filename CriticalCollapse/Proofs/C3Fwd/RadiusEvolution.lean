module

public import CriticalCollapse.Proofs.C3Fwd.RadiusDifference
public import CriticalCollapse.Proofs.Cm232.Calculus
public import CriticalCollapse.Proofs.Ode4.BN08RadiusJets

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DHO, original radius constraint (P52-GAPS L239):
the frozen transverse Raychaudhuri equation gives the scalar second-radius
identity at classical order k>=2. No extra order-three regularity is needed. -/
theorem p53gDho_radius_constraint
    {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) :
    EqOn (partialV D (partialV D r))
      (fun p => partialV D (fun q => Real.log (Ω2 q)) p * partialV D r p -
        r p * (partialV D φ p) ^ 2) D := by
  obtain ⟨hk, hD, hΩc, hrc, _, hpos, heqs⟩ := hsol
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hΩc.of_le (by exact_mod_cast (show 1 ≤ k by omega))
  have hr2 : ContDiffOn ℝ 2 r D := hrc.of_le (by exact_mod_cast (show 2 ≤ k + 1 by omega))
  intro p hp
  have hne := (hpos p hp).ne'
  have dΩ := hΩ1.differentiableOn (by norm_num) p hp
  have hinv := (hasFDerivAt_inv hne).comp_hasFDerivWithinAt p dΩ.hasFDerivWithinAt
  simp only [Function.comp_def] at hinv
  have hInv : partialV D (fun q => (Ω2 q)⁻¹) p =
      -((Ω2 p)⁻¹ ^ 2) * partialV D Ω2 p := by
    rw [DoubleNull.partialV_eq_of_hasFDerivWithinAt hinv (hD p hp)]
    simp [partialV, ContinuousLinearMap.comp_apply, inv_pow]
    ring
  have hlog := GT03.partialV_log (hD p hp) dΩ hne
  have hRay := (heqs p hp).2.2.2.2
  rw [DoubleNull.partialV_mul (hD p hp) hinv.differentiableWithinAt
    (DoubleNull.differentiableWithinAt_partialV hr2 hD hp), hInv] at hRay
  have hmul : (Ω2 p)⁻¹ * (partialV D (partialV D r) p -
      partialV D (fun q => Real.log (Ω2 q)) p * partialV D r p +
      r p * (partialV D φ p) ^ 2) = 0 := by
    rw [hlog]
    linear_combination hRay
  have hz := (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hne)
  linarith

/-- Graph node P53G-DHO, complete top-radius evolution (P52-GAPS L239–243):
the original frozen equations imply the actual highest normal radius
difference estimate. All slice identities, Raychaudhuri commutation and
finite-product bounds are internal, including the closed vertical edges. -/
theorem p53gDho_radius_from_equations {n : ℕ} {Λ u T V C x t ρ : ℝ}
    {D : Set (ℝ × ℝ)} {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hT : 0 < T) (hV : V ∈ Icc 0 T)
    (hδ : IsDoubleNullSolution (n+1) Λ D Ωδ rδ φδ)
    (hε : IsDoubleNullSolution (n+1) Λ D Ωε rε φε)
    (htrace : ∀ v ∈ Icc 0 T, (u,v) ∈ D)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (ht : 0 ≤ t) (hρ : 0 ≤ ρ)
    (hldB : ∀ j ≤ n, |((partialV D)^[j+1] (fun p => Real.log (Ωδ p))) (u,V)| ≤ C*t*t^j)
    (hleB : ∀ j ≤ n, |((partialV D)^[j+1] (fun p => Real.log (Ωε p))) (u,V)| ≤ C*t*t^j)
    (hlD : ∀ j ≤ n,
      |((partialV D)^[j+1] (fun p => Real.log (Ωδ p))) (u,V)-((partialV D)^[j+1] (fun p => Real.log (Ωε p))) (u,V)| ≤ C*ρ*t*t^j)
    (hrdB : ∀ j ≤ n+1, |((partialV D)^[j] rδ) (u,V)| ≤ C*x*t^j)
    (hreB : ∀ j ≤ n+1, |((partialV D)^[j] rε) (u,V)| ≤ C*x*t^j)
    (hrD : ∀ j ≤ n+1,
      |((partialV D)^[j] rδ) (u,V)-((partialV D)^[j] rε) (u,V)| ≤ C*ρ*x*t^j)
    (hpdB : ∀ j ≤ n, |((partialV D)^[j+1] φδ) (u,V)| ≤ C*t*t^j)
    (hpeB : ∀ j ≤ n, |((partialV D)^[j+1] φε) (u,V)| ≤ C*t*t^j)
    (hpD : ∀ j ≤ n,
      |((partialV D)^[j+1] φδ) (u,V)-((partialV D)^[j+1] φε) (u,V)| ≤ C*ρ*t*t^j) :
    |((partialV D)^[n+2] (fun p => rδ p-rε p)) (u,V)| ≤
      ((2:ℝ)^(n+1)*(C^2+C*((2:ℝ)^(n+1)*C^2)))*ρ*x*t^(n+2) := by
  let J := Icc 0 T
  have hJ := uniqueDiffOn_Icc hT
  have hD := hδ.2.1
  have hld : ContDiffOn ℝ (n+1:ℕ) (fun p => Real.log (Ωδ p)) D :=
    hδ.2.2.1.log (fun p hp => (hδ.2.2.2.2.2.1 p hp).ne')
  have hle : ContDiffOn ℝ (n+1:ℕ) (fun p => Real.log (Ωε p)) D :=
    hε.2.2.1.log (fun p hp => (hε.2.2.2.2.2.1 p hp).ne')
  have trace (f : ℝ × ℝ → ℝ) (N j : ℕ) (hf : ContDiffOn ℝ N f D) (hj : j ≤ N)
      (v : ℝ) (hv : v ∈ J) :
      ((partialV D)^[j] f) (u,v)=iteratedDerivWithin j (fun z => f (u,z)) J v :=
    Bt233.iterate_partialV_trace hJ hD htrace j (hf.of_le (by exact_mod_cast hj)) v hv
  have constraint (Ω r φ : ℝ × ℝ → ℝ)
      (hs : IsDoubleNullSolution (n+1) Λ D Ω r φ)
      (hl : ContDiffOn ℝ (n+1:ℕ) (fun p => Real.log (Ω p)) D) :
      EqOn (iteratedDerivWithin 2 (fun z => r (u,z)) J)
        ((derivWithin (fun z => Real.log (Ω (u,z))) J)*
          (derivWithin (fun z => r (u,z)) J)-
          (fun z => r (u,z))*((derivWithin (fun z => φ (u,z)) J)*
            (derivWithin (fun z => φ (u,z)) J))) J := by
    intro v hv
    have he := p53gDho_radius_constraint hs (htrace v hv)
    have ht2 := trace r (n+2) 2 hs.2.2.2.1 (by have := hs.1; omega) v hv
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply] at ht2
    rw [← ht2]
    have hlog := trace (fun p => Real.log (Ω p)) (n+1) 1 hl (by omega) v hv
    have hrad := trace r (n+2) 1 hs.2.2.2.1 (by omega) v hv
    have hphi := trace φ (n+1) 1 hs.2.2.2.2.1 (by omega) v hv
    simp only [Function.iterate_one,iteratedDerivWithin_one] at hlog hrad hphi
    simpa only [Pi.sub_apply,Pi.mul_apply,← hlog,← hrad,← hphi,pow_two] using he
  rw [trace (fun p => rδ p-rε p) (n+2) (n+2)
    (hδ.2.2.2.1.sub hε.2.2.2.1) le_rfl V hV]
  apply p53gDho_radius_difference_within hJ hV hC hx ht hρ
    (hδ.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) htrace)
    (hε.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) htrace)
    (hld.comp (contDiffOn_const.prodMk contDiffOn_id) htrace)
    (hle.comp (contDiffOn_const.prodMk contDiffOn_id) htrace)
    (hδ.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) htrace)
    (hε.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) htrace)
    (constraint Ωδ rδ φδ hδ hld) (constraint Ωε rε φε hε hle)
  all_goals
    intro j hj
    simp only [Function.comp_def,id_eq]
    first
    | simpa only [trace (fun p => Real.log (Ωδ p)) (n+1) (j+1) hld (by omega) V hV] using hldB j hj
    | simpa only [trace (fun p => Real.log (Ωε p)) (n+1) (j+1) hle (by omega) V hV] using hleB j hj
    | simpa only [trace (fun p => Real.log (Ωδ p)) (n+1) (j+1) hld (by omega) V hV,
        trace (fun p => Real.log (Ωε p)) (n+1) (j+1) hle (by omega) V hV] using hlD j hj
    | simpa only [trace rδ (n+2) j hδ.2.2.2.1 (by omega) V hV] using hrdB j hj
    | simpa only [trace rε (n+2) j hε.2.2.2.1 (by omega) V hV] using hreB j hj
    | simpa only [trace rδ (n+2) j hδ.2.2.2.1 (by omega) V hV,
        trace rε (n+2) j hε.2.2.2.1 (by omega) V hV] using hrD j hj
    | simpa only [trace φδ (n+1) (j+1) hδ.2.2.2.2.1 (by omega) V hV] using hpdB j hj
    | simpa only [trace φε (n+1) (j+1) hε.2.2.2.2.1 (by omega) V hV] using hpeB j hj
    | simpa only [trace φδ (n+1) (j+1) hδ.2.2.2.2.1 (by omega) V hV,
        trace φε (n+1) (j+1) hε.2.2.2.2.1 (by omega) V hV] using hpD j hj

end CriticalCollapse.C3Fwd
