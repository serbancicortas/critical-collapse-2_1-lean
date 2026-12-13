module

public import CriticalCollapse.Proofs.BnChainE.LandedExtension
public import CriticalCollapse.Proofs.Tr215.RadiusPositivity

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set DoubleNull B0 B0x287 Elem BnChainA Bnc181

/-- Graph node BND-EXT.
The prescribed top radius supplies the outgoing slope needed for mixed
continuation. This is the fixed-member implication from H-a and H-b:
the member is already a solution with the source centre and top data.
The common chart and cutoff are those of BNC-01 and BNC-02. -/
theorem bndExt_fixed_member_of_source_data
    {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 εa εb vStar Vsharp ε₀ : ℝ}
    {Ωbg rbg φbg Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωbg rbg φbg)
    (hslope : ∀ p ∈ b0P n uIn V0, 0 < partialV (b0P n uIn V0) rbg p)
    (ha : 0 < εa) (hab : εa < εb) (hu : ∀ ε ∈ Icc εa εb, uIn < uEps ε)
    (hvStar : vStar ∈ Ioo (uEps εa) 0)
    (hVsharp : 0 ≤ Vsharp)
    (hVfit : ∀ ε ∈ Icc εa εb, Vsharp ≤ bnTildeV n uIn V0 Ωbg rbg ε V0)
    (hε₀ : ε₀ ∈ Icc εa εb) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc (b0VGamma n uIn) V0
    let G := Function.invFunOn H J
    let D := (fun p : ℝ × ℝ => (p.1,H p.2)) '' b0P n uIn V0
    let Ωξ := fun p : ℝ × ℝ => Ωbg (p.1,G p.2)/derivWithin H J (G p.2)
    let rξ := fun p : ℝ × ℝ => rbg (p.1,G p.2)
    let φξ := fun p : ℝ × ℝ => φbg (p.1,G p.2)
    let c := uEps ε₀
    let X := H (Function.invFunOn (bnTildeV n uIn V0 Ωbg rbg ε₀) (Icc 0 V0) Vsharp)
    let K := bnc04Domain uIn c X
    let datum := fun u => (1-ε₀)*(-(b0c n)*Real.log (-u))
    let topLapse := fun ξ => (2 : ℝ)^(ε₀*(2-ε₀))*
        (Ωξ (c,ξ)/partialV D rξ (c,ξ))^((1-ε₀)^2)*partialV D rξ (c,ξ)
    ∀ (_hsol : IsDoubleNullSolution 3 Λ K Ω r φ)
      (_hcentre : ∀ p ∈ K ∩ centerLine,
        r p=0 ∧ Ω p=1 ∧ partialV K r p=1/2 ∧ φ p=datum p.1)
      (_htop : ∀ ξ ∈ Icc c X,
        Ω (c,ξ)=topLapse ξ ∧ r (c,ξ)=rξ (c,ξ) ∧ φ (c,ξ)=(1-ε₀)*φξ (c,ξ)),
    ∃ σ > 0, σ < 1 ∧ ∃ Ωe re φe : ℝ × ℝ → ℝ,
      let Ke := bnc04Domain (uIn-σ) c X
      IsDoubleNullSolution 3 Λ Ke Ωe re φe ∧
      (EqOn Ωe Ω K ∧ EqOn re r K ∧ EqOn φe φ K) ∧
      (∀ p ∈ Ke ∩ centerLine, re p=0 ∧ partialV Ke re p=1/2 ∧ Ωe p=1 ∧ φe p=datum p.1) ∧
      (∀ p ∈ Ke, p ∉ centerLine → 0 < re p) ∧
      (∀ ξ ∈ Icc c X,
        Ωe (c,ξ)=topLapse ξ ∧ re (c,ξ)=rξ (c,ξ) ∧ φe (c,ξ)=(1-ε₀)*φξ (c,ξ)) := by
  intro H J G D Ωξ rξ φξ c X K datum topLapse hsol hcentre htop
  obtain ⟨hbg,hbgPos,_,_,hpoly,_,_⟩ :=
    bndStability_fixed_background_chart hn huIn hV0 hs hslope ha hab hu hvStar hVsharp hVfit
  obtain ⟨hac,hcX,hsub⟩ := hpoly ε₀ hε₀
  have hmaps : MapsTo (fun ξ : ℝ => (c,ξ)) (Icc c X) K :=
    fun _ hξ => ⟨hac.le,le_rfl,hξ.1,hξ.2⟩
  have hbgMaps : MapsTo (fun ξ : ℝ => (c,ξ)) (Icc c X) D :=
    fun ξ hξ => hsub (hmaps hξ)
  have htrace : EqOn (fun ξ => r (c,ξ)) (fun ξ => rξ (c,ξ)) (Icc c X) :=
    fun ξ hξ => (htop ξ hξ).2.1
  have hr := hsol.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmaps
  have hder := hr.continuousOn_derivWithin (uniqueDiffOn_Icc hcX) (by norm_num)
  obtain ⟨ξ₀,hξ₀,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hcX.le) hder
  have heq : ∀ ξ ∈ Icc c X,
      derivWithin (fun w => r (c,w)) (Icc c X) ξ = partialV D rξ (c,ξ) := by
    intro ξ hξ
    have hline : HasDerivWithinAt (fun w : ℝ => (c,w)) (0,1) (Icc c X) ξ :=
      (hasDerivWithinAt_const ξ _ c).prodMk (hasDerivWithinAt_id ξ _)
    have hb := (hbg.2.2.2.1.differentiableOn (by norm_num) _ (hbgMaps hξ)).hasFDerivWithinAt
    rw [derivWithin_congr htrace (htrace hξ)]
    exact (hb.comp_hasDerivWithinAt ξ hline hbgMaps).derivWithin (uniqueDiffOn_Icc hcX ξ hξ)
  let m := derivWithin (fun w => r (c,w)) (Icc c X) ξ₀
  have hm : 0 < m := by
    change 0 < derivWithin (fun w => r (c,w)) (Icc c X) ξ₀
    rw [heq ξ₀ hξ₀]
    exact hbgPos _ (hbgMaps hξ₀)
  have hcD : ∀ p ∈ K ∩ centerLine,
      r p=0 ∧ partialV K r p=1/2 ∧ Ω p=1 ∧ φ p=datum p.1 := by
    intro p hp
    obtain ⟨hz,hl,hd,hφ⟩ := hcentre p hp
    exact ⟨hz,hd,hl,hφ⟩
  have hbnd := Tr215.bndPosp hΛ hac hcX hm hsol
    (fun p hp hc => hcD p ⟨hp,hc⟩) hmin
  have hpos : ∀ p ∈ K, 0 < partialV K r p :=
    fun p hp => (lt_min (by norm_num) hm).trans_le (hbnd p hp).2
  have hcneg : c < 0 := uEps_neg (ha.trans_le hε₀.1)
  have hlog : ContDiffOn ℝ 4 (fun u : ℝ => Real.log (-u)) (Icc (uIn-1) c) :=
    contDiffOn_id.neg.log (fun u hu => ne_of_gt (by linarith [hu.2] : 0 < -u))
  have hdatum : ContDiffOn ℝ 4 datum (Icc (uIn-1) c) :=
    contDiffOn_const.mul (contDiffOn_const.mul hlog)
  obtain ⟨σ,hσ,hσ₁,Ωe,re,φe,hext,hagree,hce,hre,hte⟩ :=
    bndExt_from_solution hΛ hac hcX hdatum hsol hcD hpos
  refine ⟨σ,hσ,hσ₁,Ωe,re,φe,hext,hagree,hce,hre,?_⟩
  intro ξ hξ
  obtain ⟨hΩ,hr,hφ⟩ := hte ξ hξ
  obtain ⟨hΩd,hrd,hφd⟩ := htop ξ hξ
  exact ⟨hΩ.trans hΩd,hr.trans hrd,hφ.trans hφd⟩

end CriticalCollapse.BnChainE
