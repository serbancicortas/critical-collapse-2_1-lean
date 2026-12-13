module

public import CriticalCollapse.Proofs.Cxt273.FarBottom
public import CriticalCollapse.Proofs.Cxt273.FarCone
public import CriticalCollapse.Proofs.Cxt273.HolderPullback
public import CriticalCollapse.Proofs.Cext206.C3Far
public import CriticalCollapse.Proofs.GtChain176.Holder
public import CriticalCollapse.Proofs.Znorm186.JetBounds

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull Loc4b YClass CextO3 ZClass GtChain176 GGGou2
open scoped ENNReal

/-- Graph node C3-UPG#far-rectangle:
the actual far rectangle is C3, with alpha Holder third scalar jets
and beta Holder fourth radius/third log-lapse jets. Both characteristic
edge inputs are produced from the original Y3 datum and the old tracked
triangle; no edge Holder hypothesis is added. -/
theorem c3Upg_farRectangle {Λ R α a τ eta l0 : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : MemY3 α R d)
    (hα : 1/2 < α ∧ α < 1) (hD : centreTriangle 0 a ⊆ D) (haR : a ≤ 2*R)
    (hτa : τ < a) (hη : 0 < eta) (hητ : eta ≤ τ) (hstep : eta=l0/4)
    (hOld : ContDiffOn ℝ 3 Ω (centreTriangle 0 τ) ∧
      ContDiffOn ℝ 4 r (centreTriangle 0 τ) ∧ ContDiffOn ℝ 3 φ (centreTriangle 0 τ))
    (hp : c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ) < ⊤)
    (hr : c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) < ⊤)
    (hw : c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 τ))
      (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤) :
    IsDoubleNullSolution 3 Λ (c3RestartFar a τ eta l0) Ω r φ ∧
    c3xHolderDerivativeSize 3 α (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT φ) < ⊤ ∧
    c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT r) < ⊤ ∧
    c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (c3RestartFar a τ eta l0))
      (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤ := by
  let uB := τ-eta+eta/4
  let vB := τ-eta/2
  let vT := min a (τ-eta+2*l0)
  let Q := c3RestartFar a τ eta l0
  have hu : 0 < uB := by dsimp [uB]; linarith
  have hl0 : 0 < l0 := by linarith only [hη,hstep]
  have hv : vB < vT := by dsimp [vB,vT]; apply lt_min <;> linarith
  have hv0 : 0 < vB := by dsimp [vB]; linarith only [hη,hητ]
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv)
  have hQD : Q ⊆ D := c3RestartFar_subset_development hD hη.le
  have hs := Model2.isDoubleNullSolution_mono hdev.2.2.2.2.2.1 hQD hQ
  have hreg := Cext206.c3Upg_far_regularity hdev hd.1 hD haR hτa hη hητ hstep hOld
  have hω : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) Q := hreg.1.log
    (fun p hp' => (hdev.2.2.2.2.2.1.2.2.2.2.2.1 p (hQD hp')).ne')
  have hpos : ∀ p ∈ Q, 0 < r p := by
    intro p hp'
    have hh := hdev.2.2.2.2.2.2.1 p (hQD hp')
    have hsep := c3RestartFar_separation hp'
    have hne : p ∉ centerLine := by intro he; change p.1=p.2 at he; linarith
    exact lt_of_le_of_ne hh.1 (Ne.symm (fun he => hne (hh.2.mp he)))
  have hQne : Q.Nonempty := ⟨(0,vB),⟨⟨le_rfl,hu.le⟩,⟨le_rfl,hv.le⟩⟩⟩
  obtain ⟨p,hp',hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hQne hs.2.2.2.1.continuousOn
  have hr0 : 0 < r p := hpos p hp'
  have hBmap : MapsTo (fun u : ℝ => ((u,vB) : ℝ × ℝ)) (Icc 0 uB) Q :=
    fun _ hu' => ⟨hu',⟨le_rfl,hv.le⟩⟩
  have hLmap : MapsTo (fun v : ℝ => ((0,v) : ℝ × ℝ)) (Icc vB vT) Q :=
    fun _ hv' => ⟨⟨le_rfl,hu.le⟩,hv'⟩
  have hB : ContDiffOn ℝ 3 (fun u => (r (u,vB),Real.log (Ω (u,vB)),φ (u,vB))) (Icc 0 uB) :=
    ((hreg.2.1.of_le (by norm_num)).comp (by fun_prop) hBmap).prodMk
      ((hω.comp (by fun_prop) hBmap).prodMk (hreg.2.2.comp (by fun_prop) hBmap))
  have hL : ContDiffOn ℝ 3 (fun v => (r (0,v),Real.log (Ω (0,v)),φ (0,v))) (Icc vB vT) :=
    ((hreg.2.1.of_le (by norm_num)).comp (by fun_prop) hLmap).prodMk
      ((hω.comp (by fun_prop) hLmap).prodMk (hreg.2.2.comp (by fun_prop) hLmap))
  have hrB : ContDiffOn ℝ 4 (fun u => r (u,vB)) (Icc 0 uB) := hreg.2.1.comp (by fun_prop) hBmap
  have hrL : ContDiffOn ℝ 4 (fun v => r (0,v)) (Icc vB vT) := hreg.2.1.comp (by fun_prop) hLmap
  have hbottom := c3Upg_far_bottom hdev hα hη hητ
    (fun p hp' => hD ⟨hp'.1,hp'.2.1,hp'.2.2.trans hτa.le⟩) hOld hp hr hw
  have hcone := c3Upg_far_cone hdev hd hα hv0 hv ((min_le_left _ _).trans haR)
  have hEp : edgeHolder 3 α 0 uB vB vT φ < ⊤ := ENNReal.add_lt_top.mpr ⟨hbottom.1,hcone.1⟩
  have hEw : edgeHolder 3 (α-1/2) 0 uB vB vT (fun p => Real.log (Ω p)) < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hbottom.2.1,hcone.2.1⟩
  have hEr : edgeHolder 4 (α-1/2) 0 uB vB vT r < ⊤ := ENNReal.add_lt_top.mpr ⟨hbottom.2.2,hcone.2.2⟩
  obtain ⟨hsol,hpH,hwH,hrH,_⟩ := c3Hol hu hv hr0 (by linarith only [hα.1]) hα.2.le
    (by linarith only [hα.1]) (by linarith only [hα.2]) hs (fun q hq => hmin hq) hB hL hrB hrL hEp hEw hEr
  have hminα : min α (α-1/2) = α-1/2 := min_eq_right (by linarith)
  rw [hminα] at hwH hrH
  have hnull (n : ℕ) (β : ℝ) (f : ℝ × ℝ → ℝ)
      (hwords : ∀ w : List Bool, w.length=n → holderSemi β Q (wordPartial Q w f) < ⊤) :
      c3xHolderDerivativeSize n β Q f < ⊤ := by
    unfold c3xHolderDerivativeSize
    apply lt_top_iff_ne_top.mpr
    apply iSup_ne_top
    intro w
    rw [Znorm186.foldr_pd_eq_wordPartial]
    exact (hwords (List.ofFn w) (by simp)).ne
  exact ⟨hsol,holderSize_pullback_finite hQ hreg.2.2 ⟨by linarith only [hα.1],hα.2.le⟩ (hnull 3 α φ hpH),
    holderSize_pullback_finite hQ hreg.2.1 ⟨by linarith only [hα.1],by linarith only [hα.2]⟩ (hnull 4 (α-1/2) r hrH),
    holderSize_pullback_finite hQ hω ⟨by linarith only [hα.1],by linarith only [hα.2]⟩
      (hnull 3 (α-1/2) (fun p => Real.log (Ω p)) hwH)⟩

end CriticalCollapse.Cxt273
