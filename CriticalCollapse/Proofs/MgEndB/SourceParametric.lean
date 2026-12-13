module

public import CriticalCollapse.Proofs.MgEndB.SourceSetActual
public import CriticalCollapse.Proofs.MgEndB.SourceParametricTime
public import CriticalCollapse.Proofs.MgEndB.SourceRegionMeasurable

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297 Mgh2292
open scoped ENNReal

/-- MG-PSI-SOURCE#sharp, parametric clause. Every measurable region
inside the supplied full-slice setting is allowed, including noncompact
regions and radial intervals approaching zero. Nonnegative extended
integrals make the estimate valid without postulating their finiteness. -/
theorem psi_source_parametric {k : ℕ} {Λ R Rmax L a ρ₀ A At E S : ℝ} {d : ℝ → ℝ}
    {D U : Set (ℝ×ℝ)} {J : Set ℝ} {Ω r φ : ℝ×ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ha2 : a ≤ 2*ρ₀) (hA : 0 ≤ A) (hAt : 0 ≤ At) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hRmax : 0 ≤ Rmax) (hU : MeasurableSet U) (hJ : MeasurableSet J)
    (hJL : volume J ≤ ENNReal.ofReal L) (hJtime : J ⊆ uB D r '' Ico 0 a) :
    let T := Function.invFunOn (uB D r) (Icc 0 a)
    ∀ (hregion : ∀ q ∈ U, q.1 ∈ J ∧ q.2 ∈ Ioc 0 (r (T q.1,a)) ∧ q.2 ≤ Rmax)
      (hH1 : ∀ s ∈ J, ∀ y ∈ Ioc 0 (r (T s,a)), |y*bondiX D r φ a (s,y)| ≤ A)
      (hIMP : ∀ s ∈ J, ∀ y ∈ Ioc 0 (r (T s,a)),
        |bondiX D r φ a (s,y)| ≤ (A+At)*y^(-1+(1/100:ℝ)/2))
      (hH2 : ∀ s ∈ J,
        (∫ y in (0:ℝ)..r (T s,a), y*partialV (bondiImage D r a) (bondiW D r φ a) (s,y)^2) ≤ E^2 ∧
        (∫ y in (0:ℝ)..r (T s,a),
          (bondiW D r φ a (s,y)-bondiGamBar D r a (s,y)*bondiX D r φ a (s,y))^2/y) ≤ E^2 ∧
        (∫ y in (0:ℝ)..r (T s,a), y*partialV (bondiImage D r a) (bondiX D r φ a) (s,y)^2) ≤ S),
    let σ : ℝ := 1/100
    let δ := 1-Elem.dataMass Λ R d ρ₀
    let c4 := |Λ| * (4*(A+At)/(δ*Real.sqrt σ))*E/2
    let V := bondiImage D r a
    let ps := psi V (bondiW D r φ a)
    let gp := partialV V ps
    let G := sourceG V (bondiGamBar D r a) (bondiX D r φ a)
    (∫⁻ s in J, ∫⁻ y in (Prod.mk s ⁻¹' U), ENNReal.ofReal (y^(1-σ)*G (s,y)^2)) ≤
      ENNReal.ofReal (psiSourceConstant Λ δ σ A At E S L Rmax) +
      ENNReal.ofReal (60*c4^2)*(∫⁻ s in J, ∫⁻ y in (Prod.mk s ⁻¹' U), ENNReal.ofReal (y^5*gp (s,y)^2)) +
      ENNReal.ofReal (240*c4^2)*(∫⁻ s in J, ∫⁻ y in (Prod.mk s ⁻¹' U), ENNReal.ofReal (y^3*ps (s,y)^2)) := by
  intro T hregion hH1 hIMP hH2 σ δ c4 V ps gp G
  have hmono := uB_strictMono hd hDp hΛ ha.le
  have hT (s:ℝ) (hs:s∈J) : T s ∈ Ico 0 a ∧ uB D r (T s) = s := by
    obtain ⟨t,ht,he⟩ := hJtime hs
    have hi : T s = t := by
      dsimp only [T]
      rw [← he]
      exact hmono.injOn.leftInvOn_invFunOn ⟨ht.1,ht.2.le⟩
    exact hi ▸ ⟨ht,he⟩
  have hOff : U ⊆ BondiS210.bondiImage D r (deltaP a \ centerLine) := by
    rintro ⟨s,y⟩ hq
    obtain ⟨hs,hy,hR⟩ := hregion _ hq
    have ht := hT s hs
    have hh := cutoffBondi_subset_sdiff hd hDp hv ht.1.1 ht.1.2 hy.1
      ⟨T s,⟨ht.1.1,le_rfl⟩,ht.2.symm,⟨le_rfl,hy.2⟩⟩
    simpa only [ht.2] using hh
  have hreg := bondiG_sdiff_fields hΛ hd hDp hv hf ha
  have hgp : ContinuousOn gp U := hreg.2.2.1.mono hOff
  have hps : ContinuousOn ps U := hreg.2.1.mono hOff
  have h7 : ContinuousOn (fun q:ℝ×ℝ => ENNReal.ofReal (q.2^5*gp q^2)) U :=
    ENNReal.continuous_ofReal.comp_continuousOn ((continuousOn_snd.pow 5).mul (hgp.pow 2))
  have h8 : ContinuousOn (fun q:ℝ×ℝ => ENNReal.ofReal (q.2^3*ps q^2)) U :=
    ENNReal.continuous_ofReal.comp_continuousOn ((continuousOn_snd.pow 3).mul (hps.pow 2))
  have hm7 := (source_region_slice_measurable hU h7).aemeasurable (μ := volume.restrict J)
  have hm8 := (source_region_slice_measurable hU h8).aemeasurable (μ := volume.restrict J)
  let C := psiSourceConstant Λ δ σ A At E S 1 Rmax
  have hC : 0 ≤ C := psiSourceConstant_nonneg hS (by norm_num) hRmax
  have hlin : psiSourceConstant Λ δ σ A At E S L Rmax = L*C := by
    dsimp only [C,psiSourceConstant]
    ring
  rw [hlin]
  apply source_parametric_time hJ hC hJL hm7 hm8
  intro s hs
  have ht := hT s hs
  have hI : Prod.mk s ⁻¹' U ⊆ Ioc 0 (r (T s,a)) := fun y hy => (hregion (s,y) hy).2.1
  have hh := psi_source_set hΛ hd hf hρ hm hDp hv ha2 ht.1 hA hAt hE
    (hU.preimage measurable_prodMk_left) hI hRmax (fun y hy => (hregion (s,y) hy).2.2) hS
    (by simpa only [ht.2] using hH1 s hs) (by simpa only [ht.2] using hIMP s hs)
    (by simpa only [ht.2] using (hH2 s hs).1)
    (by simpa only [ht.2] using (hH2 s hs).2.1)
    (by simpa only [ht.2] using (hH2 s hs).2.2)
  simpa only [ht.2] using hh

end CriticalCollapse.MgEndB
