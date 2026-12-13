module

public import CriticalCollapse.Proofs.C3Fwd.FirstLapseRate
public import CriticalCollapse.Proofs.C3Fwd.FirstJetNorm
public import CriticalCollapse.Proofs.C3Fwd.JointLimit

/- The first-order argument from Prio15 is reproduced here so this development
   can use it directly. -/

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology P51x289

/-- Graph node P53G-CONV, analytic first-order step
: the actual auxiliary log-lapse has a Cauchy
rate for its values and its full joint first Frechet derivative on
each fixed closed rectangle. Every source estimate is internal. -/
theorem p53gConv_logFirstJets_cauchy
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H χ η₁ η₂ η₃ η₄ : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (hχ : 0 < χ) (hη₃ : 0 < η₃) (hη₃₁ : η₃ < η₁) (hη₁₂ : η₁ < η₂)
    (hη₂₄ : η₂ < η₄) (hη₄ : η₄ < Elem.b0c n^2+1-χ) :
    ∃ U Vstar : ℝ, 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ ε₀ > 0, ∃ C > 0,
    ∀ a T : ℝ, ε₀ < -a → |a| ≤ U → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ →
    ∀ p ∈ exteriorAux a ε₀ T,
      |Real.log (F.lapse δ p)-Real.log (F.lapse ε p)| ≤ C*ε^χ ∧
      ‖fderivWithin ℝ (fun q => Real.log (F.lapse δ q)) (exteriorAux a ε₀ T) p-
        fderivWithin ℝ (fun q => Real.log (F.lapse ε q)) (exteriorAux a ε₀ T) p‖ ≤ C*ε^χ := by
  obtain ⟨Uu,Vu,hUu,hUu1,hVu,hVu1,hu⟩ :=
    p53gConv_logPartialU_cauchy n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  obtain ⟨N,Un,Vn,hN,hUn,_hUn1,hVn,_hVn1,hrate⟩ :=
    ExtOwnerC.exteriorDifference_uniformNormalRates n k hn hk Λ κ C_H χ η₁ η₂ η₃ η₄
      hΛ hκ hCH hχ hη₃ hη₃₁ hη₁₂ hη₂₄ hη₄
  refine ⟨min Uu Un,min Vu Vn,lt_min hUu hUn,(min_le_left _ _).trans hUu1,
    lt_min hVu hVn,(min_le_left _ _).trans hVu1,?_⟩
  intro ε₀ hε₀
  obtain ⟨Cu,hCu,hcu⟩ := hu ε₀ hε₀
  refine ⟨Cu+N+1,by positivity,?_⟩
  intro a T hε₀in haU hT hTV B F δ ε hδ hδε hεε₀ p hp
  have hε : 0 < ε := hδ.trans hδε
  have hεin : ε < -a := hεε₀.trans_lt hε₀in
  have hδin : δ < -a := hδε.trans hεin
  have ha : a < -ε := by linarith only [hεin]
  have ha₀ : a < -ε₀ := by linarith only [hε₀in]
  let K := exteriorAux a ε₀ T
  let D := exteriorAux a ε T
  let lδ := fun p => Real.log (F.lapse δ p)
  let lε := fun p => Real.log (F.lapse ε p)
  let L := fun p => lδ p-lε p
  have hKD : K ⊆ D := prod_mono (Icc_subset_Icc le_rfl (by linarith only [hεε₀])) Subset.rfl
  have hDδ : D ⊆ exteriorAux a δ T := prod_mono (Icc_subset_Icc le_rfl (by linarith only [hδε])) Subset.rfl
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc ha₀).prod (uniqueDiffOn_Icc hT)
  have hsε := F.solution ε hε hεin
  have hsδ := F.solution δ hδ hδin
  have hlδ : ContDiffOn ℝ k lδ D := (hsδ.2.2.1.log
    (fun p hp => (hsδ.2.2.2.2.2.1 p hp).ne')).mono hDδ
  have hlε : ContDiffOn ℝ k lε D := hsε.2.2.1.log
    (fun p hp => (hsε.2.2.2.2.2.1 p hp).ne')
  have hlD : ContDiffOn ℝ 1 L D := (hlδ.sub hlε).of_le (by exact_mod_cast (show 1 ≤ k by omega))
  have hdδ := (hlδ.mono hKD).differentiableOn (by exact_mod_cast (show k ≠ 0 by omega)) p hp
  have hdε := (hlε.mono hKD).differentiableOn (by exact_mod_cast (show k ≠ 0 by omega)) p hp
  have hpD := hKD hp
  have hh := hrate a δ ε T hδ hδε hεin (haU.trans (min_le_right _ _)) hT
    (hTV.trans (min_le_right _ _)) B F p hpD
  have h0 := hh.1 0 0 (by omega) (by omega)
  have h1 := hh.1 1 0 (by omega) (by omega)
  change |F.scalar δ p-F.scalar ε p|+|L p|+|F.radius δ p-F.radius ε p| ≤ N*ε^χ at h0
  change |partialV D (fun q => F.scalar δ q-F.scalar ε q) p|+
    |partialV D L p|+|F.radius δ p-F.radius ε p| ≤ N*ε^χ at h1
  have hv : |partialV K L p| ≤ N*ε^χ := by
    rw [show partialV K L p = partialV D L p from P51x289.normal_subset hKD hK hsε.2.1 1 hlD hp]
    linarith only [h1,abs_nonneg (partialV D (fun q => F.scalar δ q-F.scalar ε q) p),abs_nonneg (F.radius δ p-F.radius ε p)]
  have hu := hcu a T hε₀in (haU.trans (min_le_left _ _)) hT
    (hTV.trans (min_le_left _ _)) B F δ ε hδ hδε hεε₀ p hp
  have hf := p53gConv_firstDerivative_difference_bound K lδ lε p
  rw [← DoubleNull.partialU_sub (hK p hp) hdδ hdε,
    ← DoubleNull.partialV_sub (hK p hp) hdδ hdε] at hf
  have hpow := Real.rpow_pos_of_pos hε χ
  constructor
  · change |L p| ≤ (Cu+N+1)*ε^χ
    nlinarith only [h0,abs_nonneg (F.scalar δ p-F.scalar ε p),abs_nonneg (F.radius δ p-F.radius ε p),hCu,hpow]
  · exact hf.trans (by nlinarith only [hu,hv,hpow])

end CriticalCollapse.C3Fwd
