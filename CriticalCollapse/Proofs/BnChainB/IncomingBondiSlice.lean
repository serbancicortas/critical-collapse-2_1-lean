module

public import CriticalCollapse.Proofs.BnChainB.IntegralJets
public import CriticalCollapse.Proofs.BnChainB.RegionalBondiSlices

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function DoubleNull Gt36

/-- Graph nodes BN-05e and BN-05d (BRANCH-NEGATIVE L.168–174).
A nondegenerate native Bondi slice uses the same radius and scalar
as the inverse of the radius on its closed incoming cone. Its partial
derivatives on the original Bondi image agree with the iterated
one-dimensional derivatives, including both endpoints. -/
theorem bn05_incoming_bondi_slice
    {m : ℕ} {u l h : ℝ} {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hlh : l < h) (hSlice : BondiConv2.fixedUSlice D u = Icc l h)
    (hMono : StrictMonoOn (fun v => r (u,v)) (Icc l h))
    (hCont : ContinuousOn (fun v => r (u,v)) (Icc l h)) :
    let B := bondiMap r '' D
    let f := φ ∘ invFunOn (bondiMap r) D
    let J := Icc (r (u,l)) (r (u,h))
    UniqueDiffOn ℝ B → ContDiffOn ℝ m f B →
    BondiConv2.fixedUSlice B u = J ∧
    ContDiffOn ℝ m (coneDatum u l h r φ) J ∧
    ∀ j : ℕ, j ≤ m → ∀ ρ ∈ J,
      iteratedDerivWithin j (coneDatum u l h r φ) J ρ = ((partialV B)^[j] f) (u,ρ) := by
  intro B f J hB hF
  have hImage : BondiConv2.fixedUSlice B u = (fun v => r (u,v)) '' Icc l h := by
    ext ρ
    constructor
    · rintro ⟨⟨u',v⟩,hp,he⟩
      have hu : u' = u := congrArg Prod.fst he
      subst u'
      exact ⟨v,hSlice ▸ hp,congrArg Prod.snd he⟩
    · rintro ⟨v,hv,rfl⟩
      have hv' : v ∈ BondiConv2.fixedUSlice D u := hSlice.symm ▸ hv
      exact ⟨(u,v),hv',rfl⟩
  have hJ : BondiConv2.fixedUSlice B u = J :=
    hImage.trans (hCont.image_Icc_of_monotoneOn hlh.le hMono.monotoneOn)
  have hMaps : MapsTo (fun ρ => (u,ρ)) J B := by
    intro ρ hρ
    change ρ ∈ BondiConv2.fixedUSlice B u
    rwa [hJ]
  have hReg : ContDiffOn ℝ m (fun ρ => f (u,ρ)) J :=
    hF.comp (contDiffOn_const.prodMk contDiffOn_id) hMaps
  have hEq : EqOn (coneDatum u l h r φ) (fun ρ => f (u,ρ)) J := by
    intro ρ hρ
    have hq : ∃ p ∈ D, bondiMap r p = (u,ρ) := hMaps hρ
    let p := invFunOn (bondiMap r) D (u,ρ)
    have hp : p ∈ D := invFunOn_mem hq
    have he : (p.1,r p) = (u,ρ) := invFunOn_eq hq
    have hu' : p.1 = u := congrArg Prod.fst he
    have hPair : p = (u,p.2) := Prod.ext hu' rfl
    have hp' : (u,p.2) ∈ D := hPair ▸ hp
    have hz : p.2 ∈ Icc l h := hSlice ▸ hp'
    have hρ' : r (u,p.2) = ρ := by
      rw [← hPair]
      exact congrArg Prod.snd he
    change φ (u,invFunOn (fun v => r (u,v)) (Icc l h) ρ) = φ p
    rw [← hρ',hMono.injOn.leftInvOn_invFunOn hz]
    exact congrArg φ hPair.symm
  have hUD : UniqueDiffOn ℝ J :=
    uniqueDiffOn_Icc (hMono ⟨le_rfl,hlh.le⟩ ⟨hlh.le,le_rfl⟩ hlh)
  refine ⟨hJ,hReg.congr hEq,?_⟩
  intro j hj ρ hρ
  rw [iteratedDerivWithin_congr hEq hρ]
  exact bncdTU_slice_jet hB hUD u hMaps j (hF.of_le (by exact_mod_cast hj)) ρ hρ

end CriticalCollapse.BnChainB
