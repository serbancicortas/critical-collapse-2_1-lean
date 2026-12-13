module

public import CriticalCollapse.Proofs.CtxHol.Coefficients
public import CriticalCollapse.Proofs.CtxHol.JetBounds
public import CriticalCollapse.Proofs.CtxHol.Linear

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set MeasureTheory intervalIntegral

/-- The low-order jet of a field in the `u` transport direction.
Source:. No pure second scalar derivative occurs. -/
noncomputable def scalarJetU (Q : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ScalarJet :=
  ![r p, partialU Q r p, partialV Q r p, partialU Q φ p, partialV Q φ p,
    partialU Q (partialU Q r) p, partialU Q (partialV Q r) p]

/-- The low-order jet in the symmetric transport direction.
Source:. -/
noncomputable def scalarJetV (Q : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ScalarJet :=
  ![r p, partialV Q r p, partialU Q r p, partialV Q φ p, partialU Q φ p,
    partialV Q (partialV Q r) p, partialV Q (partialU Q r) p]

/-- Graph node CTX-HOL: the uniform jet expressions
are the actual coefficients of the scalar transport equation. -/
theorem ctxHol_scalarJetU_coefficients (Q : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    scalarCoefficients (scalarJetU Q r φ p) =
      (-(partialV Q r p / (2 * r p)), phiSourceU Q r φ p) := by
  simp [scalarCoefficients, scalarJetU, phiSourceU, phiForcing]

/-- Graph node CTX-HOL: the same jet expressions give
the actual coefficients in the symmetric scalar equation. -/
theorem ctxHol_scalarJetV_coefficients (Q : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    scalarCoefficients (scalarJetV Q r φ p) =
      (-(partialU Q r p / (2 * r p)), phiSourceV Q r φ p) := by
  simp [scalarCoefficients, scalarJetV, phiSourceV, phiForcing, add_comm]

/-- Graph node CTX-HOL: the linear transport sup
estimate on a short interval is linear in its edge sup, with an explicit
constant fixed before the unknown. -/
theorem ctxHol_linear_sup_short {a b K B S : ℝ} {f A R : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (hR : ContinuousOn R (Icc a b)) (hK : 0 ≤ K) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hlen : b - a ≤ 1)
    (hAb : ∀ t ∈ Icc a b, |A t| ≤ K) (hRb : ∀ t ∈ Icc a b, |R t| ≤ B)
    (hedge : |f a| ≤ S)
    (heq : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, (A s * f s + R s)) :
    ∀ t ∈ Icc a b,
      |f t| ≤ ((1 + B) * Real.exp K) * (1 + S) := by
  intro t ht
  have hm := ctxHol_linear_sup hf hA hR hK hB hAb hRb hedge heq t ht
  have hsmall : S + (b - a) * B ≤ (1 + B) * (1 + S) := by
    nlinarith [mul_le_mul_of_nonneg_right hlen hB, mul_nonneg hS hB]
  have hexp : Real.exp (K * (t - a)) ≤ Real.exp K :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (by linarith [ht.2] : t - a ≤ 1) hK])
  calc |f t| ≤ (S + (b - a) * B) * Real.exp (K * (t - a)) := hm
    _ ≤ ((1 + B) * (1 + S)) * Real.exp K :=
      mul_le_mul hsmall hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- Graph node CTX-HOL: quantitative propagation
of the pure second scalar derivative from the bottom edge. The only low-order
inputs are precisely the radius and first-scalar/second-radius jet bounds. The
constant precedes Lambda, the rectangle, the solution and the edge sup. -/
theorem ctxHol_scalar_second_u_sup_of_lowJets (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → v₁ - v₀ ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ →
    (∀ p ∈ Q, scalarJetU Q r φ p ∈ scalarJetBox r₀ k) →
    ∀ S : ℝ, 0 ≤ S →
    (∀ u ∈ Icc u₀ u₁,
      |iteratedDerivWithin 2 (fun u => φ (u,v₀)) (Icc u₀ u₁) u| ≤ S) →
    ∀ p ∈ Q, |partialU Q (partialU Q φ) p| ≤ C * (1 + S) := by
  obtain ⟨M, hM, hMb, _⟩ := ctxHol_scalarCoefficients_uniform r₀ k hr₀
  refine ⟨(1 + M) * Real.exp M, by positivity, ?_⟩
  intro Λ u₀ u₁ v₀ v₁ hu hv hvLen Ω2 r φ
  dsimp only
  intro hsol hj S hS hedge p hp
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  have hr : ∀ p ∈ Q, 0 < r p := by
    intro p hp
    have h := (hj p hp).2
    change r₀ ≤ r p at h
    exact hr₀.trans_le h
  have hcoeff : ∀ p ∈ Q,
      |-(partialV Q r p / (2 * r p))| ≤ M ∧ |phiSourceU Q r φ p| ≤ M := by
    intro p hp
    have h := hMb _ (hj p hp)
    rw [ctxHol_scalarJetU_coefficients] at h
    simpa only [Real.norm_eq_abs] using norm_prod_le_iff.mp h
  have hreg := ctxHol_scalarCoefficients_regular hsol hr
  have hφuu : ContinuousOn (partialU Q (partialU Q φ)) Q :=
    (GGGou2.contDiffOn_iterate_partialU hsol.2.1 2 0 (by simpa using hsol.2.2.2.2.1)).continuousOn
  have htrans : ∀ p ∈ Q, partialU Q (partialU Q φ) p =
      iteratedDerivWithin 2 (fun u => φ (u,v₀)) (Icc u₀ u₁) p.1 +
        ∫ t in v₀..p.2, partialU Q (phiForcing Q r φ) (p.1,t) := by
    simpa only [uIcc_of_le hu.le, uIcc_of_le hv.le, Function.iterate_succ_apply,
      Function.iterate_zero_apply] using (ctxHol_phi_transports hu.ne hv.ne
        (by simpa only [uIcc_of_le hu.le, uIcc_of_le hv.le] using hsol)
        (by simpa only [uIcc_of_le hu.le, uIcc_of_le hv.le] using hr) 1 le_rfl).1
  have hbase := htrans (p.1,v₀) ⟨hp.1,⟨le_rfl,hv.le⟩⟩
  simp only [integral_same, add_zero] at hbase
  have hc (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g Q) :
      ContinuousOn (fun t => g (p.1,t)) (Icc v₀ v₁) :=
    hg.comp (Continuous.continuousOn (by fun_prop)) (fun _ ht => ⟨hp.1,ht⟩)
  apply ctxHol_linear_sup_short (hc _ hφuu) (hc _ hreg.1.continuousOn)
    (hc _ hreg.2.1.continuousOn) hM hM hS hvLen
    (fun t ht => (hcoeff (p.1,t) ⟨hp.1,ht⟩).1)
    (fun t ht => (hcoeff (p.1,t) ⟨hp.1,ht⟩).2)
    (by rw [hbase]; exact hedge p.1 hp.1) ?_ p.2 hp.2
  intro t ht
  rw [htrans (p.1,t) ⟨hp.1,ht⟩, hbase]
  congr 1
  apply integral_congr
  intro s hs
  have hs' : s ∈ Icc v₀ v₁ := by
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1,hs.2.trans ht.2⟩
  exact ctxHol_phiForcing_partialU hsol hr ⟨hp.1,hs'⟩

/-- Graph node CTX-HOL: the symmetric quantitative
pure second scalar sup bound from the left edge, with the same allowed constant scope. -/
theorem ctxHol_scalar_second_v_sup_of_lowJets (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁ - u₀ ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ →
    (∀ p ∈ Q, scalarJetV Q r φ p ∈ scalarJetBox r₀ k) →
    ∀ S : ℝ, 0 ≤ S →
    (∀ v ∈ Icc v₀ v₁,
      |iteratedDerivWithin 2 (fun v => φ (u₀,v)) (Icc v₀ v₁) v| ≤ S) →
    ∀ p ∈ Q, |partialV Q (partialV Q φ) p| ≤ C * (1 + S) := by
  obtain ⟨M, hM, hMb, _⟩ := ctxHol_scalarCoefficients_uniform r₀ k hr₀
  refine ⟨(1 + M) * Real.exp M, by positivity, ?_⟩
  intro Λ u₀ u₁ v₀ v₁ hu hv huLen Ω2 r φ
  dsimp only
  intro hsol hj S hS hedge p hp
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  have hr : ∀ p ∈ Q, 0 < r p := by
    intro p hp
    have h := (hj p hp).2
    change r₀ ≤ r p at h
    exact hr₀.trans_le h
  have hcoeff : ∀ p ∈ Q,
      |-(partialU Q r p / (2 * r p))| ≤ M ∧ |phiSourceV Q r φ p| ≤ M := by
    intro p hp
    have h := hMb _ (hj p hp)
    rw [ctxHol_scalarJetV_coefficients] at h
    simpa only [Real.norm_eq_abs] using norm_prod_le_iff.mp h
  have hreg := ctxHol_scalarCoefficients_regular hsol hr
  have hφvv : ContinuousOn (partialV Q (partialV Q φ)) Q :=
    (Calc.contDiffOn_iterate_partialV hsol.2.1 2 0 (by simpa using hsol.2.2.2.2.1)).continuousOn
  have htrans : ∀ p ∈ Q, partialV Q (partialV Q φ) p =
      iteratedDerivWithin 2 (fun v => φ (u₀,v)) (Icc v₀ v₁) p.2 +
        ∫ t in u₀..p.1, partialV Q (phiForcing Q r φ) (t,p.2) := by
    simpa only [uIcc_of_le hu.le, uIcc_of_le hv.le, Function.iterate_succ_apply,
      Function.iterate_zero_apply] using (ctxHol_phi_transports hu.ne hv.ne
        (by simpa only [uIcc_of_le hu.le, uIcc_of_le hv.le] using hsol)
        (by simpa only [uIcc_of_le hu.le, uIcc_of_le hv.le] using hr) 1 le_rfl).2
  have hbase := htrans (u₀,p.2) ⟨⟨le_rfl,hu.le⟩,hp.2⟩
  simp only [integral_same, add_zero] at hbase
  have hc (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g Q) :
      ContinuousOn (fun t => g (t,p.2)) (Icc u₀ u₁) :=
    hg.comp (Continuous.continuousOn (by fun_prop)) (fun _ ht => ⟨ht,hp.2⟩)
  have hint : Q ⊆ closure (interior Q) := by
    have hcv : Convex ℝ Q := (convex_Icc _ _).prod (convex_Icc _ _)
    have hne : (interior Q).Nonempty := by
      simpa only [uIcc_of_le hu.le, uIcc_of_le hv.le] using GGGou2.rectangle_interior_nonempty hu.ne hv.ne
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  apply ctxHol_linear_sup_short (hc _ hφvv) (hc _ hreg.2.2.1.continuousOn)
    (hc _ hreg.2.2.2.continuousOn) hM hM hS huLen
    (fun t ht => (hcoeff (t,p.2) ⟨ht,hp.2⟩).1)
    (fun t ht => (hcoeff (t,p.2) ⟨ht,hp.2⟩).2)
    (by rw [hbase]; exact hedge p.2 hp.2) ?_ p.1 hp.1
  intro t ht
  rw [htrans (t,p.2) ⟨ht,hp.2⟩, hbase]
  congr 1
  apply integral_congr
  intro s hs
  have hs' : s ∈ Icc u₀ u₁ := by
    rw [uIcc_of_le ht.1] at hs
    exact ⟨hs.1,hs.2.trans ht.2⟩
  exact ctxHol_phiForcing_partialV hsol hr hint ⟨hs',hp.2⟩

end CriticalCollapse.CtxHol
