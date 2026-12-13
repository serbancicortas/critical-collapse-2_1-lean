module

public import CriticalCollapse.Proofs.NonColl.BackwardRadiusParametrization
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
public import CriticalCollapse.Proofs.NonColl.SharedRadialInterval

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Geom LocRi191

/-- Graph nodes BN-10(iv) and BN-11 (BRANCH-NEGATIVE L.323–326 and
L.344–355). The retained initial-cone endpoint determines its entire
backward region by the mixed development's backward-past property.
Restriction keeps the same fields and prescribed centre and cone data. -/
theorem bn11_restrictBackwardAtConeEndpoint
    {k : ℕ} {Λ a t b X : ℝ} {centreDatum : ℝ → ℝ}
    {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kM a t X) (dataM a t X) centerLine
      centreDatum Ωd rd φd)
    (hat : a < t) (htb : t < b)
    (hEnd : (a,b) ∈ d.domain) :
    ∃ e : BackwardDevelopment k Λ (kM a t b) (dataM a t b) centerLine
      centreDatum Ωd rd φd,
      e.domain = kM a t b ∧ e.lapse = d.lapse ∧
      e.radius = d.radius ∧ e.scalar = d.scalar := by
  have hbX : b ≤ X := (d.sub hEnd).2.2.2
  have hK : kM a t b ⊆ d.domain := fun p hp =>
    d.past.2 _ hEnd p ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hbX⟩
      ⟨hp.1,hp.2.2.2⟩
  have hData : dataM a t b ⊆ dataM a t X := by
    rintro p (hp | hp)
    · exact Or.inl hp
    · exact Or.inr ⟨hp.1,hp.2.1,hp.2.2.trans hbX⟩
  have hDiff := gtContU_uniqueDiff_kM hat htb
  have hReg : DifferentiableOn ℝ d.radius d.domain :=
    d.solution.2.2.2.1.differentiableOn (by simp)
  refine ⟨{
    domain := kM a t b
    lapse := d.lapse
    radius := d.radius
    scalar := d.scalar
    sub := Subset.rfl
    relativeOpen := ⟨univ,isOpen_univ,(univ_inter _).symm⟩
    past := ⟨Subset.rfl,fun _ _ _ hq _ => hq⟩
    contains := ?_
    solution := Model2.isDoubleNullSolution_mono d.solution hK hDiff
    data := ⟨d.data.1.mono hData,d.data.2.1.mono hData,d.data.2.2.mono hData⟩
    positive := fun p hp => d.positive p (hK hp)
    centre := ?_ },rfl,rfl,rfl,rfl⟩
  · rintro p (hp | hp)
    · exact ⟨hp.2.1,hp.2.2,hp.1.le,hp.1.ge.trans (hp.2.2.trans htb.le)⟩
    · exact ⟨hat.le.trans hp.1.ge,hp.1.le,hp.1.le.trans hp.2.1,hp.2.2⟩
  · intro p hp
    have hc := d.centre p ⟨hK hp.1,hp.2⟩
    exact ⟨hc.1,(Model2.partialV_subset hK hDiff hp.1 (hReg p (hK hp.1))).trans hc.2.1,hc.2.2⟩

private theorem positiveConeSlope_restrict
    {t b X : ℝ} {f : ℝ → ℝ}
    (htb : t < b) (hbX : b ≤ X)
    (hf : DifferentiableOn ℝ f (Icc t X))
    (hSlope : ∀ v ∈ Icc t X, 0 < derivWithin f (Icc t X) v) :
    ∀ v ∈ Icc t b, 0 < derivWithin f (Icc t b) v := by
  intro v hv
  have hsub : Icc t b ⊆ Icc t X := Icc_subset_Icc le_rfl hbX
  rw [derivWithin_subset hsub (uniqueDiffOn_Icc htb v hv) (hf v (hsub hv))]
  exact hSlope v (hsub hv)

/-- Graph node BN-10(iv) (BRANCH-NEGATIVE L.323–326). An initial-cone
endpoint in the maximal backward development suffices for the full
C4 area-radius chart up to that endpoint. The radius slope is inherited
from the original prescribed cone, with within-interval restriction at
the new upper endpoint. -/
theorem bn10_radialParametrization_atConeEndpoint
    {Λ a t b X : ℝ} {centreDatum : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine
      centreDatum Ωd rd φd)
    (hΛ : Λ ≤ 0) (hat : a < t) (htb : t < b) (hEnd : (a,b) ∈ d.domain)
    (hCone : DifferentiableOn ℝ (fun s => rd (t,s)) (Icc t X))
    (hSlope : ∀ v ∈ Icc t X, 0 < derivWithin (fun s => rd (t,s)) (Icc t X) v) :
    let radius := fun v => d.radius (a,v)
    let I := Icc a b
    let J := Icc 0 (radius b)
    let ξ := Function.invFunOn radius I
    ContDiffOn ℝ 4 radius I ∧ StrictMonoOn radius I ∧ BijOn radius I J ∧
      InvOn ξ radius I J ∧ MapsTo ξ J I ∧ ContDiffOn ℝ 4 ξ J ∧
      ContDiffOn ℝ 3 (fun ρ => d.scalar (a,ξ ρ)) J := by
  obtain ⟨e,he,_,hr,hφ⟩ := bn11_restrictBackwardAtConeEndpoint d hat htb hEnd
  have hSlope' := positiveConeSlope_restrict htb (d.sub hEnd).2.2.2 hCone hSlope
  simpa only [hr,hφ] using bn10_radialParametrization_of_fullBackwardDevelopment
    e hΛ hat htb (hat.trans htb) le_rfl he hSlope'

/-- Graph node BN-10(iii)–(iv) (BRANCH-NEGATIVE L.317–326). Apply both
background margins to the retained area-radius chart. The perturbed
right endpoint is in the development, so radius and scalar regularity
on the whole retained cone follow without a domain equality premise. -/
theorem bn10_retainedRadiusMargin_atConeEndpoint
    {Λ a t b X Vsharp V₀ c c₀ E ε : ℝ}
    {centreDatum radius0 : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine
      centreDatum Ωd rd φd)
    (hΛ : Λ ≤ 0) (ha : a < 0) (hat : a < t) (htb : t < b)
    (hEnd : (a,b) ∈ d.domain)
    (hCone : DifferentiableOn ℝ (fun s => rd (t,s)) (Icc t X))
    (hSlope : ∀ v ∈ Icc t X, 0 < derivWithin (fun s => rd (t,s)) (Icc t X) v)
    (hc₀ : 0 < c₀) (hsharp : 0 < Vsharp) (hwidth : Vsharp ≤ V₀)
    (hr0 : DifferentiableOn ℝ radius0 (Icc 0 V₀))
    (hder : ∀ V ∈ Icc 0 V₀,
      c₀ * |a| ^ (c ^ 2 + 2) ≤ derivWithin radius0 (Icc 0 V₀) V)
    (herr : |d.radius (a,b) - radius0 Vsharp| ≤ E * ε)
    (hε : E * ε ≤ c₀ * |a| ^ (c ^ 2 + 2) * (Vsharp - Vsharp / 2) / 2) :
    let rIn := radius0 (Vsharp / 2)
    let μ := c₀ * |a| ^ (c ^ 2 + 2) * (Vsharp - Vsharp / 2) / 2
    let radius := fun v => d.radius (a,v)
    let I := Icc a b
    let J := Icc 0 (radius b)
    let ξ := Function.invFunOn radius I
    0 < μ ∧ rIn + μ ≤ radius b ∧
      c₀ * |a| ^ (c ^ 2 + 2) * (V₀ - Vsharp / 2) ≤ radius0 V₀ - rIn ∧
      0 < c₀ * |a| ^ (c ^ 2 + 2) * (V₀ - Vsharp / 2) ∧
      ContDiffOn ℝ 4 radius I ∧ StrictMonoOn radius I ∧ BijOn radius I J ∧
      InvOn ξ radius I J ∧ MapsTo ξ J I ∧ ContDiffOn ℝ 4 ξ J ∧
      ContDiffOn ℝ 3 (fun ρ => d.scalar (a,ξ ρ)) J ∧
      ContDiffOn ℝ 3 (fun ρ => d.scalar (a,ξ ρ)) (Icc 0 rIn) := by
  obtain ⟨hμ,hMargin,hBackground,hGap⟩ :=
    bn10_radiusMargins ha hc₀ hsharp hwidth hr0 hder herr hε
  obtain ⟨hReg,hMono,hBij,hInv,hMaps,hInvReg,hScalar⟩ :=
    bn10_radialParametrization_atConeEndpoint d hΛ hat htb hEnd hCone hSlope
  refine ⟨hμ,hMargin,hBackground,hGap,hReg,hMono,hBij,hInv,hMaps,hInvReg,hScalar,
    hScalar.mono (Icc_subset_Icc le_rfl ?_)⟩
  dsimp only at hμ hMargin ⊢
  linarith

/-- Graph node BN-05e (BNASM-CLOSE §5.2). Each regional initial-cone
chart gives the same radial scalar derivatives as the retained comparison
cone through order three, including at the regional endpoints. The
comparison cone need only reach its prescribed endpoint in the maximal
backward development. -/
theorem bn05e_regionalRadialJets_atConeEndpoint
    {Λ a t b X lo hi : ℝ} {centreDatum : ℝ → ℝ}
    {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine
      centreDatum Ωd rd φd)
    (hΛ : Λ ≤ 0) (hat : a < t) (htb : t < b) (hEnd : (a,b) ∈ d.domain)
    (hCone : DifferentiableOn ℝ (fun s => rd (t,s)) (Icc t X))
    (hSlope : ∀ v ∈ Icc t X, 0 < derivWithin (fun s => rd (t,s)) (Icc t X) v)
    {S : Set ℝ} {chart : ℝ → ℝ} (hchart : MapsTo chart S (Icc a b))
    (hlohi : lo < hi) (himage : (fun x => d.radius (a,chart x)) '' S = Icc lo hi) :
    let radius := fun v => d.radius (a,v)
    let ξ := Function.invFunOn radius (Icc a b)
    let ξregion := Function.invFunOn (fun x => radius (chart x)) S
    ∀ j ≤ 3, ∀ ρ ∈ Icc lo hi,
      iteratedDerivWithin j (fun q => d.scalar (a,chart (ξregion q))) (Icc lo hi) ρ =
        iteratedDerivWithin j (fun q => d.scalar (a,ξ q)) (Icc 0 (radius b)) ρ := by
  obtain ⟨e,he,_,hr,hφ⟩ := bn11_restrictBackwardAtConeEndpoint d hat htb hEnd
  have hSlope' := positiveConeSlope_restrict htb (d.sub hEnd).2.2.2 hCone hSlope
  have hImage' : (fun x => e.radius (a,chart x)) '' S = Icc lo hi := by
    simpa only [hr] using himage
  simpa only [hr,hφ] using bn05e_regionalRadialJets_of_fullBackwardDevelopment
    e hΛ hat htb (hat.trans htb) le_rfl he hSlope' hchart hlohi hImage'

end CriticalCollapse.NonColl
