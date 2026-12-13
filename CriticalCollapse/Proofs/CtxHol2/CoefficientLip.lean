module

public import CriticalCollapse.Proofs.CtxHol2.ScalarFirstBase
public import CriticalCollapse.Proofs.CtxHol2.ScalarFirstV

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set MeasureTheory intervalIntegral

/-- Graph node CTX-HOL: the scalar
linear coefficient has a uniform transverse Lipschitz bound that uses no
second scalar or third radius sup. The constant precedes every field. -/
theorem ctxHol_scalarA_u_lipschitz (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ L : ℝ, 0 < L ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    let A := fun p => -(partialV Q r p/(2*r p))
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      (∀ p ∈ Q, |A p| ≤ L) ∧
      (∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
        |A (u,v)-A (u',v)| ≤ L*|u-u'|) := by
  obtain ⟨M,hM,hMb,hMl⟩ := ctxHol_scalarJet_uniform scalarFirstCoefficients
    ctxHol_scalarFirstCoefficients_smooth r₀ k hr₀
  obtain ⟨W,hW,hWb,_⟩ := ctxHol_scalarJet_uniform scalarWaveValue ctxHol_scalarWaveValue_smooth r₀ k hr₀
  let D := 1 + |k| + W
  have hD : 0 ≤ D := by positivity
  let L := 1+M+M*D
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L,hL,?_⟩
  intro Λ u₀ u₁ v₀ v₁ hu hv Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let J := fun p => firstScalarJetU Q r φ p
  let A := fun p => -(partialV Q r p / (2 * r p))
  let R := fun p => -(partialU Q r p * partialV Q φ p) / (2 * r p)
  have hk : 0 ≤ k := by have h := hb.1; linarith
  have hr : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
  have hjfull := fun p hp => (ctxHol_scalarJets_mem_of_base hu hv hsol hb (p := p) hp).1
  have hj := fun p hp => ctxHol_firstScalarJetU_mem hk (hjfull p hp)
  have hcf : ∀ p, scalarFirstCoefficients (J p) = (A p,R p) := by
    intro p
    simp [J,A,R,scalarFirstCoefficients,firstScalarJetU,firstScalarMask,scalarJetU]
  have hsup : ∀ p ∈ Q, |A p| ≤ M ∧ |R p| ≤ M := by
    intro p hp
    have h := hMb _ (hj p hp)
    rw [hcf] at h
    simpa only [Real.norm_eq_abs] using norm_prod_le_iff.mp h
  have hderivBound : ∀ p ∈ Q,
      ‖![partialU Q r p,partialU Q (partialU Q r) p,partialU Q (partialV Q r) p,
        0,phiForcing Q r φ p,0,0]‖ ≤ D := by
    intro p hp
    have hrf := ctxHol_null_first_le hsol.2.1
      ((hsol.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).differentiableOn (by norm_num))
      hk hb.2.2.2.2.2.1 hp
    have hrs := ctxHol_null_second_le hsol.2.1 (ctxHol_rectangle_closure_interior hu hv)
      (hsol.2.2.2.1.of_le (by norm_num)) hk hb.2.2.2.2.2.2.1 hp
    have hF : |phiForcing Q r φ p| ≤ W := by
      have hh := hWb _ (hjfull p hp)
      change ‖phiForcing Q r φ p‖ ≤ W at hh
      simpa only [Real.norm_eq_abs] using hh
    apply (pi_norm_le_iff_of_nonneg hD).mpr
    intro i
    fin_cases i
    · change |partialU Q r p| ≤ D
      exact hrf.1.trans (by dsimp [D]; linarith [le_abs_self k])
    · change |partialU Q (partialU Q r) p| ≤ D
      exact hrs.1.trans (by dsimp [D]; linarith [le_abs_self k])
    · change |partialU Q (partialV Q r) p| ≤ D
      exact hrs.2.1.trans (by dsimp [D]; linarith [le_abs_self k])
    · change |(0:ℝ)| ≤ D
      simpa only [abs_zero] using hD
    · change |phiForcing Q r φ p| ≤ D
      exact hF.trans (by dsimp [D]; linarith [abs_nonneg k])
    · change |(0:ℝ)| ≤ D
      simpa only [abs_zero] using hD
    · change |(0:ℝ)| ≤ D
      simpa only [abs_zero] using hD
  have hJlip : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      ‖J (u,v) - J (u',v)‖ ≤ D * |u-u'| := by
    intro u hu' u' hu'' v hv'
    have hm := (convex_Icc u₀ u₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => J (u,v))
      (f' := fun u => ![partialU Q r (u,v),partialU Q (partialU Q r) (u,v),
        partialU Q (partialV Q r) (u,v),0,phiForcing Q r φ (u,v),0,0]) (C := D)
      (fun u hu => ctxHol_firstScalarJetU_derivative hsol hr ⟨hu,hv'⟩)
      (fun u hu => hderivBound (u,v) ⟨hu,hv'⟩) hu'' hu'
    simpa only [Real.norm_eq_abs] using hm
  have hClips : ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      |A (u,v) - A (u',v)| ≤ M * D * |u-u'| ∧
        |R (u,v) - R (u',v)| ≤ M * D * |u-u'| := by
    intro u hu' u' hu'' v hv'
    have h := (hMl _ (hj (u,v) ⟨hu',hv'⟩) _ (hj (u',v) ⟨hu'',hv'⟩)).trans
      (mul_le_mul_of_nonneg_left (hJlip u hu' u' hu'' v hv') hM)
    rw [hcf,hcf] at h
    rw [← mul_assoc] at h
    simpa only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] using norm_prod_le_iff.mp h
  constructor
  · intro p hp
    exact (hsup p hp).1.trans (by dsimp [L]; nlinarith [mul_nonneg hM hD])
  · intro u hu u' hu' v hv
    exact ((hClips u hu u' hu' v hv).1).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (abs_nonneg _))

/-- Graph node CTX-HOL: the
symmetric scalar coefficient has a uniform transverse Lipschitz bound using
only the node low-order bounds. -/
theorem ctxHol_scalarA_v_lipschitz (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ L : ℝ, 0 < L ∧
    ∀ Λ u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    let A := fun p => -(partialU Q r p/(2*r p))
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
      (∀ p ∈ Q, |A p| ≤ L) ∧
      (∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
        |A (u,v)-A (u,v')| ≤ L*|v-v'|) := by
  obtain ⟨M,hM,hMb,hMl⟩ := ctxHol_scalarJet_uniform scalarFirstCoefficients
    ctxHol_scalarFirstCoefficients_smooth r₀ k hr₀
  obtain ⟨W,hW,hWb,_⟩ := ctxHol_scalarJet_uniform scalarWaveValue ctxHol_scalarWaveValue_smooth r₀ k hr₀
  let D := 1 + |k| + W
  have hD : 0 ≤ D := by positivity
  let L := 1+M+M*D
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L,hL,?_⟩
  intro Λ u₀ u₁ v₀ v₁ hu hv Ω2 r φ
  dsimp only
  intro hsol hb
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  let J := fun p => firstScalarJetV Q r φ p
  let A := fun p => -(partialU Q r p / (2 * r p))
  let R := fun p => -(partialV Q r p * partialU Q φ p) / (2 * r p)
  have hk : 0 ≤ k := by have h := hb.1; linarith
  have hr : ∀ p ∈ Q, 0 < r p := fun p hp => hr₀.trans_le (hb.2.2.1 p hp)
  have hjfull := fun p hp => (ctxHol_scalarJets_mem_of_base hu hv hsol hb (p := p) hp).2
  have hj : ∀ p ∈ Q, J p ∈ scalarJetBox r₀ k := fun p hp => ctxHol_firstScalarMask_mem hk (hjfull p hp)
  have hcf : ∀ p, scalarFirstCoefficients (J p) = (A p,R p) := by
    intro p
    simp [J,A,R,scalarFirstCoefficients,firstScalarJetV,firstScalarMask,scalarJetV]
  have hsup : ∀ p ∈ Q, |A p| ≤ M ∧ |R p| ≤ M := by
    intro p hp
    have h := hMb _ (hj p hp)
    rw [hcf] at h
    simpa only [Real.norm_eq_abs] using norm_prod_le_iff.mp h
  have hderivBound : ∀ p ∈ Q,
      ‖![partialV Q r p,partialV Q (partialV Q r) p,partialV Q (partialU Q r) p,
        0,phiForcing Q r φ p,0,0]‖ ≤ D := by
    intro p hp
    have hrf := ctxHol_null_first_le hsol.2.1
      ((hsol.2.2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).differentiableOn (by norm_num))
      hk hb.2.2.2.2.2.1 hp
    have hrs := ctxHol_null_second_le hsol.2.1 (ctxHol_rectangle_closure_interior hu hv)
      (hsol.2.2.2.1.of_le (by norm_num)) hk hb.2.2.2.2.2.2.1 hp
    have hF : |phiForcing Q r φ p| ≤ W := by
      have hh := hWb _ (hjfull p hp)
      have heq : scalarWaveValue (scalarJetV Q r φ p) = phiForcing Q r φ p := by
        dsimp [scalarWaveValue,scalarJetV,phiForcing]
        ring
      rw [heq] at hh
      simpa only [Real.norm_eq_abs] using hh
    apply (pi_norm_le_iff_of_nonneg hD).mpr
    intro i
    fin_cases i
    · change |partialV Q r p| ≤ D
      exact hrf.2.trans (by dsimp [D]; linarith [le_abs_self k])
    · change |partialV Q (partialV Q r) p| ≤ D
      exact hrs.2.2.2.trans (by dsimp [D]; linarith [le_abs_self k])
    · change |partialV Q (partialU Q r) p| ≤ D
      exact hrs.2.2.1.trans (by dsimp [D]; linarith [le_abs_self k])
    · change |(0:ℝ)| ≤ D
      simpa only [abs_zero] using hD
    · change |phiForcing Q r φ p| ≤ D
      exact hF.trans (by dsimp [D]; linarith [abs_nonneg k])
    · change |(0:ℝ)| ≤ D
      simpa only [abs_zero] using hD
    · change |(0:ℝ)| ≤ D
      simpa only [abs_zero] using hD
  have hJlip : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
      ‖J (u,v)-J (u,v')‖ ≤ D* |v-v'| := by
    intro v hv' v' hv'' u hu'
    have hm := (convex_Icc v₀ v₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun v => J (u,v))
      (f' := fun v => ![partialV Q r (u,v),partialV Q (partialV Q r) (u,v),
        partialV Q (partialU Q r) (u,v),0,phiForcing Q r φ (u,v),0,0]) (C := D)
      (fun v hvmem => ctxHol_firstScalarJetV_derivative hu hv hsol hr ⟨hu',hvmem⟩)
      (fun v hv => hderivBound (u,v) ⟨hu',hv⟩) hv'' hv'
    simpa only [Real.norm_eq_abs] using hm
  have hClips : ∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁, ∀ u ∈ Icc u₀ u₁,
      |A (u,v)-A (u,v')| ≤ M*D* |v-v'| ∧ |R (u,v)-R (u,v')| ≤ M*D* |v-v'| := by
    intro v hv' v' hv'' u hu'
    have h := (hMl _ (hj (u,v) ⟨hu',hv'⟩) _ (hj (u,v') ⟨hu',hv''⟩)).trans
      (mul_le_mul_of_nonneg_left (hJlip v hv' v' hv'' u hu') hM)
    rw [hcf,hcf] at h
    rw [← mul_assoc] at h
    simpa only [Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] using norm_prod_le_iff.mp h
  constructor
  · intro p hp
    exact (hsup p hp).1.trans (by dsimp [L]; nlinarith [mul_nonneg hM hD])
  · intro v hv v' hv' u hu
    exact ((hClips v hv v' hv' u hu).1).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (abs_nonneg _))

end CriticalCollapse.CtxHol
