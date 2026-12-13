module

public import CriticalCollapse.Proofs.RiiEps.ModelBondi
public import CriticalCollapse.Proofs.RiiEps.BondiJets
public import CriticalCollapse.Proofs.Gt36.BondiRegularity

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BondiConv2

/-- Graph node RIIE1-BD (RIIE1-CLOSE §6.2): exact first and second
radial identities for the canonical Bondi fields of a compact solution
region. The same argument applies to each solution in its own null chart
and differentiates through the closed radial slice. -/
theorem compact_bondi_difference_identities {D : Set (ℝ × ℝ)} {L u v : ℝ}
    {O r phi : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 L D O r phi)
    (hcompact : IsCompact D) (hclosed : D ⊆ closure (interior D))
    (hsections : ∀ t : ℝ, ({w : ℝ | (t,w) ∈ D}).OrdConnected)
    (hv : ∀ p ∈ D, 0 < partialV D r p)
    (hr : ∀ p ∈ D, 0 < r p) (hp : (u,v) ∈ D)
    (hJ : UniqueDiffOn ℝ (fixedUSlice (bondiMap r '' D) u)) :
    let inv := Function.invFunOn (bondiMap r) D
    let f := fun rho => phi (inv (u,rho))
    let g := fun rho => bondiGamma D O r (inv (u,rho))
    let b := fun rho => bondiGammabar D r (inv (u,rho))
    let N := fun rho => partialU D phi (inv (u,rho))
    let x := r (u,v)
    let J := fixedUSlice (bondiMap r '' D) u
    let p := partialV D phi (u,v)/partialV D r (u,v)
    let q := iteratedDerivWithin 2 f J x
    let G := bondiGamma D O r (u,v)
    let B := bondiGammabar D r (u,v)
    let H := partialU D phi (u,v)
    g x = G ∧ b x = B ∧ N x = H ∧
    iteratedDerivWithin 1 f J x = p ∧
    iteratedDerivWithin 1 g J x = G*x*p^2 ∧
    iteratedDerivWithin 2 g J x = G*(x^2*p^4+p^2+2*x*p*q) ∧
    iteratedDerivWithin 1 b J x = -L*G*x ∧
    iteratedDerivWithin 2 b J x = -L*(G+G*x^2*p^2) ∧
    derivWithin N J x = B*p*x⁻¹/4-H*x⁻¹/2 := by
  let S := bondiMap r '' D
  let inv := Function.invFunOn (bondiMap r) D
  let Phi := phi ∘ inv
  let gamma := bondiGamma D O r ∘ inv
  let bar := bondiGammabar D r ∘ inv
  let N := partialU D phi ∘ inv
  let J := fixedUSlice S u
  let x := r (u,v)
  obtain ⟨_,hleft,_,_,hinv,hgamma,hbar,hPhi⟩ := gt36_compact_bondi hsol hcompact hsections hv
  have hN : ContDiffOn ℝ 2 N S :=
    (Calc.contDiffOn_partialU hsol.2.1 hsol.2.2.2.2.1).comp
      (hinv.of_le (by norm_num)) (surjOn_image (bondiMap r) D).mapsTo_invFunOn
  have hEq {F : ℝ × ℝ → ℝ} : EqOn (fun p => (F ∘ inv) (bondiMap r p)) F D := by
    intro p hp'
    exact congrArg F (hleft hp')
  have hx : x ∈ J := mem_image_of_mem (bondiMap r) hp
  have hx0 : ∀ y ∈ J, y ≠ 0 := by
    rintro y ⟨p,hp',he⟩
    have hs : r p = y := congrArg Prod.snd he
    rw [← hs]
    exact (hr p hp').ne'
  have hf : ContDiffOn ℝ 3 (fun rho => Phi (u,rho)) J :=
    hPhi.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy => hy)
  have hids := model_bondi_radial_identities (u := u) hsol hclosed hv hEq hEq hEq hEq
    (hPhi.differentiableOn (by norm_num)) (hgamma.differentiableOn (by norm_num))
    (hbar.differentiableOn (by norm_num)) (hN.differentiableOn (by norm_num)) hJ
  have hpRad := (gt36_conversion_identities hsol.2.1 hp
    (hsol.2.2.2.1.differentiableOn (by norm_num) _ hp)
    (hPhi.differentiableOn (by norm_num) _ (mem_image_of_mem _ hp)) (hv _ hp).ne').1
  change partialV S Phi (u,x) =
    partialV D (fun p => (phi ∘ inv) (bondiMap r p)) (u,v) / partialV D r (u,v) at hpRad
  rw [Calc.partialV_congr (hEq (F := phi)) hp] at hpRad
  have hpSlice : derivWithin (fun rho => Phi (u,rho)) J x =
      partialV D phi (u,v)/partialV D r (u,v) :=
    ((fixed_slice_hasDeriv (hPhi.differentiableOn (by norm_num) (u,x) hx)).derivWithin
      (hJ x hx)).trans hpRad
  obtain ⟨hg1,hg2,_,hb1,hb2,_,hN1,_,_⟩ := bondi_within_polynomials hJ hf hx0
    (fun y hy => (hids y hy (hx0 y hy)).1) (fun y hy => (hids y hy (hx0 y hy)).2.1)
    (fun y hy => (hids y hy (hx0 y hy)).2.2) x hx
  have hG : (bondiGamma D O r ∘ inv) (u,x) = bondiGamma D O r (u,v) := hEq hp
  have hB : (bondiGammabar D r ∘ inv) (u,x) = bondiGammabar D r (u,v) := hEq hp
  have hH : (partialU D phi ∘ inv) (u,x) = partialU D phi (u,v) := hEq hp
  simp only [J,S] at hpSlice
  rw [hG,hpSlice] at hg1 hg2
  rw [hG] at hb1
  rw [hG,hpSlice] at hb2
  rw [hB,hH,hpSlice] at hN1
  refine ⟨hG,hB,hH,?_,hg1,hg2,hb1,?_,?_⟩
  · simpa only [iteratedDerivWithin_one,Phi,inv,Function.comp_apply,x] using hpSlice
  · change iteratedDerivWithin 2 (fun rho => (bondiGammabar D r ∘ inv) (u,rho)) J x = _
    rw [hb2]
    dsimp only [x]
    ring
  · rw [iteratedDerivWithin_one] at hN1
    change derivWithin (fun rho => (partialU D phi ∘ inv) (u,rho)) J x = _
    rw [hN1]
    have hx' : r (u,v) ≠ 0 := hx0 x hx
    dsimp only [x]
    field_simp [hx']
    <;> ring

end CriticalCollapse.RiiEps
