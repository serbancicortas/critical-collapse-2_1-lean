module

public import CriticalCollapse.Proofs.CtxHol2.ScalarFirstBase
public import CriticalCollapse.Proofs.CtxHol2.RectangleTools

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set MeasureTheory intervalIntegral

/-- Symmetric first-order scalar parameters, with the three unused slots
reset to zero. Source:. -/
noncomputable def firstScalarJetV (Q : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ScalarJet :=
  firstScalarMask (scalarJetV Q r φ p)

/-- Graph node CTX-HOL: the first v
scalar equation is affine in the transported derivative, with low-order parameters. -/
theorem ctxHol_scalar_first_affine_v (Q : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    phiForcing Q r φ p =
      (scalarFirstCoefficients (firstScalarJetV Q r φ p)).1 * partialV Q φ p +
      (scalarFirstCoefficients (firstScalarJetV Q r φ p)).2 := by
  simp [phiForcing,scalarFirstCoefficients,firstScalarJetV,firstScalarMask,scalarJetV,div_eq_mul_inv]
  ring

/-- Graph node CTX-HOL: transverse
parameter derivatives in the symmetric first scalar equation use no pure second
scalar derivative. Commutation is justified by the source closed-rectangle geometry. -/
theorem ctxHol_firstScalarJetV_derivative {Λ u₀ u₁ v₀ v₁ : ℝ}
    (hu : u₀ < u₁) (hv : v₀ < v₁) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω2 r φ)
    (hr : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, 0 < r p)
    {p : ℝ × ℝ} (hp : p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁) :
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    HasDerivWithinAt (fun v => firstScalarJetV Q r φ (p.1,v))
      ![partialV Q r p,partialV Q (partialV Q r) p,partialV Q (partialU Q r) p,
        0,phiForcing Q r φ p,0,0] (Icc v₀ v₁) p.2 := by
  dsimp only
  let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
  have hQ := hsol.2.1
  have hr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hdr := Calc.hasDerivWithinAt_slice_partialV hp.1 (hr2.differentiableOn (by norm_num) p hp)
  have hdrv := Calc.hasDerivWithinAt_slice_partialV hp.1
    ((Calc.contDiffOn_partialV hQ (n := 1) hr2).differentiableOn one_ne_zero p hp)
  have hdru := Calc.hasDerivWithinAt_slice_partialV hp.1
    ((Calc.contDiffOn_partialU hQ (n := 1) hr2).differentiableOn one_ne_zero p hp)
  have hdpu := Calc.hasDerivWithinAt_slice_partialV hp.1
    ((Calc.contDiffOn_partialU hQ (n := 1) hsol.2.2.2.2.1).differentiableOn one_ne_zero p hp)
  rw [Calc.partialV_partialU_comm hQ (ctxHol_rectangle_closure_interior hu hv)
    hsol.2.2.2.2.1 hp,(ctxHol_mixed_equations hsol hr).1 hp] at hdpu
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · simpa [firstScalarJetV,firstScalarMask,scalarJetV] using hdr
  · simpa [firstScalarJetV,firstScalarMask,scalarJetV] using hdrv
  · simpa [firstScalarJetV,firstScalarMask,scalarJetV] using hdru
  · simpa [firstScalarJetV,firstScalarMask,scalarJetV] using hasDerivWithinAt_const p.2 (Icc v₀ v₁) (0 : ℝ)
  · simpa [firstScalarJetV,firstScalarMask,scalarJetV] using hdpu
  · simpa [firstScalarJetV,firstScalarMask,scalarJetV] using hasDerivWithinAt_const p.2 (Icc v₀ v₁) (0 : ℝ)
  · simpa [firstScalarJetV,firstScalarMask,scalarJetV] using hasDerivWithinAt_const p.2 (Icc v₀ v₁) (0 : ℝ)

/-- Graph node CTX-HOL: the level-one scalar
`v`-derivative has the full two-dimensional Holder bound. All constants precede
alpha, rectangles, solutions, and edge data; no top-order sup or interior Holder
finiteness assumption is used. The displayed affine expression is linear in `E`. -/
theorem ctxHol_scalar_first_v_holder (r₀ k : ℝ) (hr₀ : 0 < r₀) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧
    ∀ Λ α u₀ u₁ v₀ v₁ : ℝ, u₀ < u₁ → v₀ < v₁ → u₁-u₀ ≤ 1 → v₁-v₀ ≤ 1 →
    0 ≤ α → α ≤ 1 →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    IsDoubleNullSolution 2 Λ Q Ω2 r φ → BaseBounds Λ r₀ k Q Ω2 r φ →
    ∀ E : ℝ, 0 ≤ E →
    (∀ v ∈ Icc v₀ v₁, ∀ v' ∈ Icc v₀ v₁,
      |partialV Q φ (u₀,v) - partialV Q φ (u₀,v')| ≤ E * |v-v'| ^ α) →
    ZClass.holderSemi α Q (partialV Q φ) ≤
      ENNReal.ofReal ((E + M * D * |k| + M * D) * Real.exp M + (M * |k| + M)) := by
  obtain ⟨M,hM,hMb,hMl⟩ := ctxHol_scalarJet_uniform scalarFirstCoefficients
    ctxHol_scalarFirstCoefficients_smooth r₀ k hr₀
  obtain ⟨W,hW,hWb,_⟩ := ctxHol_scalarJet_uniform scalarWaveValue ctxHol_scalarWaveValue_smooth r₀ k hr₀
  let D := 1 + |k| + W
  have hD : 0 ≤ D := by positivity
  refine ⟨M,D,hM,hD,?_⟩
  intro Λ α u₀ u₁ v₀ v₁ hu hv huLen hvLen hα0 hα1 Ω2 r φ
  dsimp only
  intro hsol hb E hE hedge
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
  have hφf : ∀ p ∈ Q, |partialV Q φ p| ≤ |k| := by
    intro p hp
    exact (ctxHol_null_first_le hsol.2.1 (hsol.2.2.2.2.1.differentiableOn (by norm_num))
      hk hb.2.2.2.1 hp).2.trans (le_abs_self k)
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
  have hwidth {x y : ℝ} (hx : x ∈ Icc v₀ v₁) (hy : y ∈ Icc v₀ v₁) : |x-y| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hx.1,hx.2,hy.1,hy.2],by linarith [hx.1,hx.2,hy.1,hy.2]⟩
  have hreg := ctxHol_scalarCoefficients_regular hsol hr
  have hr1 : ContDiffOn ℝ 1 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hRreg : ContDiffOn ℝ 1 R Q :=
    ((Calc.contDiffOn_partialV hsol.2.1 (n := 1) (hsol.2.2.2.1.of_le (by norm_num))).mul
      (Calc.contDiffOn_partialU hsol.2.1 (n := 1) hsol.2.2.2.2.1)).neg.div
      (contDiffOn_const.mul hr1) (fun p hp => mul_ne_zero (by norm_num) (hr p hp).ne')
  apply ctxHol_linear_rectangle_holder_v hu.le huLen hvLen hα0 hα1 hM (by positivity) (by positivity)
    (abs_nonneg k) hM hE (Calc.contDiffOn_partialV hsol.2.1 (n := 1) hsol.2.2.2.2.1).continuousOn
    hreg.2.2.1.continuousOn hRreg.continuousOn (fun p hp => (hsup p hp).1)
    (fun p hp => (hsup p hp).2) hφf (fun v hv v' hv' u hu => ((hClips v hv v' hv' u hu).1).trans (ctxHol_lipschitz_to_holder hα1 (by positivity) (hwidth hv hv')))
    (fun v hv v' hv' u hu => ((hClips v hv v' hv' u hu).2).trans (ctxHol_lipschitz_to_holder hα1 (by positivity) (hwidth hv hv'))) hedge
  intro p hp
  have hd := Calc.hasDerivWithinAt_slice_partialU hp.2
    ((Calc.contDiffOn_partialV hsol.2.1 (n := 1) hsol.2.2.2.2.1).differentiableOn one_ne_zero p hp)
  rw [(ctxHol_mixed_equations hsol hr).1 hp] at hd
  have heq := ctxHol_scalar_first_affine_v Q r φ p
  rw [hcf] at heq
  rw [heq] at hd
  exact hd

end CriticalCollapse.CtxHol
