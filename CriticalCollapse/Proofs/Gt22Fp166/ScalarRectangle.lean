module

public import CriticalCollapse.Proofs.Gt22Fp166.ScalarHierarchy
public import CriticalCollapse.Proofs.Gt22Fp166.Volterra

@[expose] public section
namespace CriticalCollapse.Gt22Fp166
open Set GtCore148 GGGou2 Gt36Q.Gluing Ode4 CtxHol MeasureTheory intervalIntegral

/-- Graph node GT-22#higher-order-induction (GENERAL-THEORY L.740):
all-order pure incoming scalar propagation on a closed rectangle, including
the highest available classical order. The only interior bounds concern
lower jets and mixed jets, and the coefficient is fixed before the fields. -/
theorem gt22_scalarPure_rectangle (n : ℕ) (r₀ C : ℝ)
    (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hn : 1 ≤ n) :
    ∃ M ≥ 0, ∀ (k : ℕ) (Λ u₀ u₁ v₀ v₁ : ℝ), u₀ < u₁ → v₀ < v₁ →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
      IsDoubleNullSolution k Λ Q Ω r φ → n+1 ≤ k →
      (∀ p ∈ Q, r₀ ≤ r p) →
      (∀ w : List Bool, w.length ≤ n+1 → ∀ p ∈ Q, |wordPartial Q w r p| ≤ C) →
      (∀ w : List Bool, w.length ≤ n → ∀ p ∈ Q, |wordPartial Q w φ p| ≤ C) →
      (∀ w : List Bool, w.length ≤ n+1 → 0 < w.count true → 0 < w.count false →
        ∀ p ∈ Q, |wordPartial Q w φ p| ≤ C) →
      ∀ A ≥ 0, (∀ u ∈ Icc u₀ u₁, |((partialU Q)^[n+1] φ) (u,v₀)| ≤ A) →
      ∀ p ∈ Q, |((partialU Q)^[n+1] φ) p| ≤
        (A+(v₁-v₀)*M)*Real.exp (M*(v₁-v₀)) := by
  obtain ⟨M,hM,hlinear⟩ := gt22_scalarSource_linear_rectangle n r₀ C hr₀ hC hn
  refine ⟨M,hM,?_⟩
  intro k Λ u₀ u₁ v₀ v₁ hu hv Ω r φ Q hs hnk hr br bp bm A hA hedge p hp
  have hpos : ∀ q ∈ Q, 0 < r q := fun q hq => hr₀.trans_le (hr q hq)
  obtain ⟨cF,-,-,eqF,-⟩ := gt20_sources hs hpos
  have cFn : ContDiffOn ℝ n (bn08PhiSource Q r φ) Q :=
    cF.of_le (by exact_mod_cast (show n ≤ k-1 by omega))
  have cp : ContDiffOn ℝ (n+1 : ℕ) φ Q := hs.2.2.2.2.1.of_le (by exact_mod_cast hnk)
  have cp2 : ContDiffOn ℝ 2 φ Q := cp.of_le (by norm_cast; omega)
  have tU := ctxHol_wave_transportU hu.ne hv.ne
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using cp)
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using cp2)
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using cFn)
    (by simpa only [uIcc_of_le hu.le,uIcc_of_le hv.le] using eqF)
  simp only [uIcc_of_le hu.le,uIcc_of_le hv.le] at tU
  have eU := tU (p.1,v₀) ⟨hp.1,le_rfl,hv.le⟩
  simp only [integral_same,add_zero] at eU
  have cf : ContinuousOn ((partialU Q)^[n+1] φ) Q :=
    (contDiffOn_iterate_partialU hs.2.1 (n+1) 0 (by simpa using cp)).continuousOn
  have cH : ContinuousOn ((partialU Q)^[n] (bn08PhiSource Q r φ)) Q :=
    (contDiffOn_iterate_partialU hs.2.1 n 0 (by simpa using cFn)).continuousOn
  have hc (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g Q) :
      ContinuousOn (fun t => g (p.1,t)) (Icc v₀ v₁) :=
    hg.comp (Continuous.continuousOn (by fun_prop)) (fun _ ht => ⟨hp.1,ht⟩)
  have hb := hlinear k Λ u₀ u₁ v₀ v₁ hu hv Ω r φ hs hnk hr br bp bm
  have h := gt22_volterra_linear_bound (hc _ cf) (hc _ cH) hM (hedge p.1 hp.1)
    (fun t ht => hb (p.1,t) ⟨hp.1,ht⟩)
    (fun t ht => by rw [eU]; exact tU (p.1,t) ⟨hp.1,ht⟩) p.2 hp.2
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hp.2.2 _) hM))
    (by positivity))

end CriticalCollapse.Gt22Fp166
