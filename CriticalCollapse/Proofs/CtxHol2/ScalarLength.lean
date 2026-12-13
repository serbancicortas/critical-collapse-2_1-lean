module

public import CriticalCollapse.Proofs.CtxHol2.TransportBounds
public import CriticalCollapse.Proofs.CtxHol.ScalarFromBase

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set MeasureTheory intervalIntegral

/-- Graph node CTX-HOL: arbitrary-length quantitative propagation
of the pure second scalar derivative from the bottom edge. The only low-order
inputs are precisely the radius and first-scalar/second-radius jet bounds. The
constant precedes Lambda, the rectangle, the solution and the edge sup. -/
theorem ctxHol_scalar_second_u_sup_length_of_lowJets (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 0 ≤ ell) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → v₁ - v₀ ≤ ell →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ →
    (∀ p ∈ Q, scalarJetU Q r φ p ∈ scalarJetBox r₀ k) →
    ∀ S : ℝ, 0 ≤ S →
    (∀ u ∈ Icc u₀ u₁,
      |iteratedDerivWithin 2 (fun u => φ (u,v₀)) (Icc u₀ u₁) u| ≤ S) →
    ∀ p ∈ Q, |partialU Q (partialU Q φ) p| ≤ C * (1 + S) := by
  obtain ⟨M, hM, hMb, _⟩ := ctxHol_scalarCoefficients_uniform r₀ k hr₀
  refine ⟨(1 + ell * M) * Real.exp (M * ell), by positivity, ?_⟩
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
  apply ctxHol_linear_sup_length (hc _ hφuu) (hc _ hreg.1.continuousOn)
    (hc _ hreg.2.1.continuousOn) hM hM hS hell hvLen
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
pure second scalar sup bound from the left edge, with the allowed constant scope, with additional dependence on ell. -/
theorem ctxHol_scalar_second_v_sup_length_of_lowJets (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 0 ≤ ell) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁ - u₀ ≤ ell →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ →
    (∀ p ∈ Q, scalarJetV Q r φ p ∈ scalarJetBox r₀ k) →
    ∀ S : ℝ, 0 ≤ S →
    (∀ v ∈ Icc v₀ v₁,
      |iteratedDerivWithin 2 (fun v => φ (u₀,v)) (Icc v₀ v₁) v| ≤ S) →
    ∀ p ∈ Q, |partialV Q (partialV Q φ) p| ≤ C * (1 + S) := by
  obtain ⟨M, hM, hMb, _⟩ := ctxHol_scalarCoefficients_uniform r₀ k hr₀
  refine ⟨(1 + ell * M) * Real.exp (M * ell), by positivity, ?_⟩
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
  apply ctxHol_linear_sup_length (hc _ hφvv) (hc _ hreg.2.2.1.continuousOn)
    (hc _ hreg.2.2.2.continuousOn) hM hM hS hell huLen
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

/-- Graph node CTX-HOL: the pure second scalar sup
estimate under the node's actual low-order bounds. The constant depends only on
`(r0,k_Q,ell)` and is chosen before Lambda, all rectangles, fields and edge data. -/
theorem ctxHol_scalar_second_pure_sup_length (r₀ k : ℝ) (hr₀ : 0 < r₀) (ell : ℝ) (hell : 0 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ ell → v₁-v₀ ≤ ell →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ S : ℝ, 0 ≤ S →
    (∀ u ∈ Icc u₀ u₁,
      |iteratedDerivWithin 2 (fun u => φ (u,v₀)) (Icc u₀ u₁) u| ≤ S) →
    (∀ v ∈ Icc v₀ v₁,
      |iteratedDerivWithin 2 (fun v => φ (u₀,v)) (Icc v₀ v₁) v| ≤ S) →
    ∀ p ∈ Q, |partialU Q (partialU Q φ) p| ≤ C * (1+S) ∧
      |partialV Q (partialV Q φ) p| ≤ C * (1+S) := by
  obtain ⟨Cu,hCu,hU⟩ := ctxHol_scalar_second_u_sup_length_of_lowJets r₀ k hr₀ ell hell
  obtain ⟨Cv,hCv,hV⟩ := ctxHol_scalar_second_v_sup_length_of_lowJets r₀ k hr₀ ell hell
  refine ⟨1 + max Cu Cv, by positivity, ?_⟩
  intro Λ u₀ u₁ v₀ v₁ hu hv huLen hvLen Ω2 r φ
  dsimp only
  intro hsol hb S hS hedgeU hedgeV p hp
  have hj := fun p hp => ctxHol_scalarJets_mem_of_base hu hv hsol hb (p := p) hp
  constructor
  · exact (hU Λ u₀ u₁ v₀ v₁ hu hv hvLen Ω2 r φ hsol (fun p hp => (hj p hp).1)
      S hS hedgeU p hp).trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left Cu Cv]) (by linarith))
  · exact (hV Λ u₀ u₁ v₀ v₁ hu hv huLen Ω2 r φ hsol (fun p hp => (hj p hp).2)
      S hS hedgeV p hp).trans (mul_le_mul_of_nonneg_right (by linarith [le_max_right Cu Cv]) (by linarith))

end CriticalCollapse.CtxHol
