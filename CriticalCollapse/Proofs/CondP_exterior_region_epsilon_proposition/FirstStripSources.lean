module

public import CriticalCollapse.Proofs.BdBondi.Identities
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace CriticalCollapse.Cond

open Set DoubleNull Gt36 MeasureTheory intervalIntegral

/-- The two signed source integrals across a first-strip fibre in the common
paper chart. The left endpoint can be the moving Region I matching point
and the right endpoint the fixed outgoing seam. -/
theorem exteriorFirstStrip_seamSourceIntegrals {Λ ε u l v : ℝ}
    {D E : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    (hl : l ≤ v) (hb : IsDoubleNullSolution 3 Λ D Ω r φ)
    (he : IsDoubleNullSolution 3 Λ E Ωe re φe)
    (hD : ∀ x ∈ Icc l v, (u,x) ∈ D ∩ closure (interior D) ∧ r (u,x) ≠ 0)
    (hE : ∀ x ∈ Icc l v, (u,x) ∈ E ∩ closure (interior E) ∧ re (u,x) ≠ 0) :
    let p := fun x => (u,x)
    let g := fun x => bondiGammabar E re (p x) - bondiGammabar D r (p x)
    let nφ := fun x => partialU E φe (p x) - (1-ε)*partialU D φ (p x)
    let source := fun (S : Set (ℝ × ℝ)) (R F : ℝ × ℝ → ℝ) x =>
      -(partialU S R (p x)*partialV S F (p x)+partialV S R (p x)*partialU S F (p x))/(2*R (p x))
    (∫ x in l..v, -Λ*(Ωe (p x)*re (p x)-Ω (p x)*r (p x))) = g v-g l ∧
    (∫ x in l..v, source E re φe x-(1-ε)*source D r φ x) = nφ v-nφ l := by
  intro p g nφ source
  have calcRow {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
      (hS : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ 2 f S)
      (hSlice : MapsTo p (Icc l v) S) :
      (∀ x ∈ Icc l v, HasDerivWithinAt (fun z => f (p z))
        (partialV S f (p x)) (Icc l v) x) ∧
        ContinuousOn (fun x => partialV S f (p x)) (Icc l v) :=
    ⟨fun x hx => GammaCe.trace_hasDerivWithinAt hSlice (hf.differentiableOn (by decide) _ (hSlice hx)),
      (contDiffOn_partialV (n := 1) hf hS).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn hSlice⟩
  have hpart {S : Set (ℝ × ℝ)} {L R F : ℝ × ℝ → ℝ} (h : IsDoubleNullSolution 3 Λ S L R F)
      (hm : MapsTo p (Icc l v) S) := And.intro
    (calcRow (f := bondiGammabar S R) h.2.1
      (contDiffOn_const.mul ((contDiffOn_partialU (n := 3) h.2.2.2.1 h.2.1).of_le (by decide))) hm)
    (calcRow (f := partialU S F) h.2.1 (contDiffOn_partialU (n := 2) h.2.2.2.2.1 h.2.1) hm)
  have B := hpart hb (fun x hx => (hD x hx).1.1)
  have A := hpart he (fun x hx => (hE x hx).1.1)
  have ftc {f d : ℝ → ℝ} (hd : ∀ x ∈ Icc l v, HasDerivWithinAt f (d x) (Icc l v) x)
      (hc : ContinuousOn d (Icc l v)) : (∫ x in l..v, d x) = f v-f l :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl (fun x hx => (hd x hx).continuousWithinAt)
      (fun x hx => (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
      (hc.intervalIntegrable_of_Icc hl)
  constructor
  · calc
      _ = ∫ x in l..v, partialV E (bondiGammabar E re) (p x)-partialV D (bondiGammabar D r) (p x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hl] at hx
        dsimp only [p,source]
        rw [BdBondi.bdBondi_gammabar_w he (hE x hx).1.1 (hE x hx).1.2,
          BdBondi.bdBondi_gammabar_w hb (hD x hx).1.1 (hD x hx).1.2]
        ring
      _ = _ := ftc (f := g) (fun x hx => (A.1.1 x hx).sub (B.1.1 x hx)) (A.1.2.sub B.1.2)
  · calc
      _ = ∫ x in l..v, partialV E (partialU E φe) (p x)-(1-ε)*partialV D (partialU D φ) (p x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hl] at hx
        dsimp only [p,source]
        rw [BdBondi.bdBondi_nullPhi_w he (hE x hx).1.1 (hE x hx).1.2 (hE x hx).2,
          BdBondi.bdBondi_nullPhi_w hb (hD x hx).1.1 (hD x hx).1.2 (hD x hx).2]
      _ = _ := ftc (f := nφ) (fun x hx => (A.2.1 x hx).sub ((B.2.1 x hx).const_mul _))
        (A.2.2.sub (continuousOn_const.mul B.2.2))

end CriticalCollapse.Cond
