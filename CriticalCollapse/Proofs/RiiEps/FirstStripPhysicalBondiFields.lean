module

public import CriticalCollapse.Proofs.RiiEps.FirstStripDomain
public import CriticalCollapse.Proofs.RiiEps.EdgeErrors
public import CriticalCollapse.Proofs.Gt36Q.Bondi

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 BondiConv2 BdBondi

private theorem slice_inverse {I : Set ℝ} {R : ℝ → ℝ}
    (hI : I.OrdConnected) (hId : UniqueDiffOn ℝ I)
    (hR : ContDiffOn ℝ 3 R I) (hmono : StrictMonoOn R I)
    (hpos : ∀ x ∈ I, 0 < derivWithin R I x) :
    ContDiffOn ℝ 3 (Function.invFunOn R I) (R '' I) := by
  let J := R '' I
  let inv := Function.invFunOn R I
  have : I.OrdConnected := hI
  have : J.OrdConnected := (hI.isPreconnected.image R hR.continuousOn).ordConnected
  let iso := hmono.orderIso R I
  have hinv : ContinuousOn inv J := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous (fun x : J => (iso.symm x).1) :=
      continuous_subtype_val.comp iso.symm.continuous
    convert h using 1
    funext x
    change inv x = (iso.symm x).1
    have hx : R (iso.symm x).1 = x.1 := congrArg Subtype.val (iso.apply_symm_apply x)
    rw [← hx]
    exact hmono.injOn.leftInvOn_invFunOn (iso.symm x).2
  let e : ℝ → ℝ ≃L[ℝ] ℝ := fun x =>
    if h : derivWithin R I x ≠ 0 then
      ContinuousLinearEquiv.equivOfInverse
        (derivWithin R I x • ContinuousLinearMap.id ℝ ℝ)
        ((derivWithin R I x)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
        (by intro y; change (derivWithin R I x)⁻¹*(derivWithin R I x*y)=y
            rw [← mul_assoc,inv_mul_cancel₀ h,one_mul])
        (by intro y; change derivWithin R I x*((derivWithin R I x)⁻¹*y)=y
            rw [← mul_assoc,mul_inv_cancel₀ h,one_mul])
    else ContinuousLinearEquiv.refl ℝ ℝ
  have he : ∀ x ∈ I, HasFDerivWithinAt R (e x : ℝ →L[ℝ] ℝ) I x := by
    intro x hx
    dsimp only [e]
    rw [dite_eq_left (hpos x hx).ne']
    change HasFDerivWithinAt R (derivWithin R I x • ContinuousLinearMap.id ℝ ℝ) I x
    convert (hR.differentiableOn (by norm_num) x hx).hasDerivWithinAt.hasFDerivWithinAt using 1
    ext
    simp [smul_eq_mul,mul_comm]
  have hsurj := surjOn_image R I
  convert gt36_inverse_contDiffOn (m := 2) hId hR e he hinv hsurj.mapsTo_invFunOn
    hsurj.rightInvOn_invFunOn using 1

/-- RIIE1-BD (L.2616–2621): the Bondi radial derivatives of the four
source fields on the actual fixed-u Bondi image are their iterated
double-null radial operators. The incoming scalar field only needs
order one here, so its regularity follows from the C3 solution. The
vertical sections may be noncompact. -/
theorem first_strip_physical_bondi_fields {n : ℕ} (hn : 4 ≤ n)
    {L uIn eps : ℝ} (hL : L < 0) (he : 0 < eps) (he16 : eps ≤ 1/16)
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 L D O r phi)
    (hsections : ∀ t : ℝ, ({x : ℝ | (t,x) ∈ D}).OrdConnected)
    (hrv : ∀ p ∈ D, 0 < partialV D r p)
    (hfirst : firstStripSourceDomain n L uIn eps ⊆ D)
    (hsecond : strip uIn (sourceConeCutoff eps) (sourceStripEndpoint n L eps) ⊆ D) :
    ∀ p ∈ firstStripSourceDomain n L uIn eps,
      let J := fixedUSlice (bondiMap r '' D) p.1
      let inv := Function.invFunOn (bondiMap r) D
      let G := bondiGamma D O r
      let B := bondiGammabar D r
      let N := partialU D phi
      UniqueDiffOn ℝ J ∧
      (∀ j : ℕ, j ≤ 2 →
        iteratedDerivWithin j (fun rho => G (inv (p.1,rho))) J (r p) =
          ((radial D r)^[j] G) p) ∧
      (∀ j : ℕ, j ≤ 2 →
        iteratedDerivWithin j (fun rho => B (inv (p.1,rho))) J (r p) =
          ((radial D r)^[j] B) p) ∧
      (∀ j : ℕ, j ≤ 2 →
        iteratedDerivWithin j (fun rho => phi (inv (p.1,rho))) J (r p) =
          ((radial D r)^[j] phi) p) ∧
      N (inv (p.1,r p)) = N p ∧
      derivWithin (fun rho => N (inv (p.1,rho))) J (r p) = radial D r N p := by
  obtain ⟨_,hD,hO,hr,hphi,_,_⟩ := hsol
  have hr4 : ContDiffOn ℝ 4 r D := hr
  have hrd := hr4.differentiableOn (by norm_num)
  have hinj := gt36_injOn hsections hrd hrv
  intro p hp J inv G B N
  obtain ⟨u,v⟩ := p
  have hE := (source_strip_endpoint_bound n hn hL he he16).1
  have hv0 : v < 0 := hp.2.2.2.trans_lt hE
  have hv := hfirst hp
  have hzero : (u,0) ∈ D := hsecond ⟨⟨hp.1,hp.2.1⟩,hE.le,le_rfl⟩
  let I := fixedUSlice D u
  let R := fun x => r (u,x)
  have hI : I.OrdConnected := hsections u
  have hId : UniqueDiffOn ℝ I :=
    uniqueDiffOn_convex hI.convex
      (hI.convex.nontrivial_iff_nonempty_interior.mp ⟨v,hv,0,hzero,hv0.ne⟩)
  have hmono : StrictMonoOn R I := Gt36Q.Chart.gt36_slice_strictMono hsections hrd hrv u
  have hpath : MapsTo (fun x : ℝ => (u,x)) I D := fun _ hx => hx
  have hR : ContDiffOn ℝ 3 R I :=
    (hr4.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn hpath
  have hderR (x : ℝ) (hx : x ∈ I) : derivWithin R I x = partialV D r (u,x) :=
    derivWithin_fixedUSlice_eq_partialV (p := (u,x)) (hId x hx) (hrd _ hx)
  have hpos (x : ℝ) (hx : x ∈ I) : 0 < derivWithin R I x :=
    (hderR x hx).symm ▸ hrv _ hx
  have hJ : J = R '' I := fixed_u_bondi_image u
  have hJconv : Convex ℝ J := by
    rw [hJ]
    exact (hI.isPreconnected.image R hR.continuousOn).ordConnected.convex
  have hJdiff : UniqueDiffOn ℝ J := by
    have hnt : J.Nontrivial := by
      rw [hJ]
      exact ⟨R v,mem_image_of_mem R hv,R 0,mem_image_of_mem R hzero,
        (hmono hv hzero hv0).ne⟩
    exact uniqueDiffOn_convex hJconv (hJconv.nontrivial_iff_nonempty_interior.mp hnt)
  let vi := Function.invFunOn R I
  have hvi : ContDiffOn ℝ 3 vi J := hJ.symm ▸ slice_inverse hI hId hR hmono hpos
  have hviMap : MapsTo vi J I := hJ.symm ▸ (surjOn_image R I).mapsTo_invFunOn
  have hRMap : MapsTo R I J := hJ.symm ▸ mapsTo_image R I
  have hleft (F : ℝ × ℝ → ℝ) :
      EqOn ((fun rho => F (inv (u,rho))) ∘ R) (fun x => F (u,x)) I := by
    intro x hx
    exact congrArg F (hinj.leftInvOn_invFunOn (hpath hx))
  have hreg (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ 1 F D) :
      ContDiffOn ℝ 1 (fun rho => F (inv (u,rho))) J := by
    have hFslice := hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn hpath
    have hcomp := hFslice.comp (hvi.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)) hviMap
    apply hcomp.congr
    intro rho hmem
    obtain ⟨x,hx,rfl⟩ := hJ ▸ hmem
    change F (inv (u,R x)) = F (u,vi (R x))
    rw [show vi (R x) = x from hmono.injOn.leftInvOn_invFunOn hx]
    exact hleft F hx
  have hfirstJet (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ 1 F D) (x : ℝ) (hx : x ∈ I) :
      derivWithin (fun rho => F (inv (u,rho))) J (R x) = radial D r F (u,x) := by
    have hh := radialFirst ((hreg F hF).differentiableOn (by norm_num) _ (hRMap hx))
      (hR.differentiableOn (by norm_num) _ hx) hRMap (hpos x hx).ne'
    rw [hh,derivWithin_congr (hleft F) (hleft F hx),hderR x hx]
    rw [derivWithin_fixedUSlice_eq_partialV (p := (u,x)) (hId x hx)
      (hF.differentiableOn (by norm_num) _ (hpath hx))]
    rfl
  have hjets (F : ℝ × ℝ → ℝ) (hF : ContDiffOn ℝ 2 F D)
      (j : ℕ) (hj : j ≤ 2) :
      iteratedDerivWithin j (fun rho => F (inv (u,rho))) J (r (u,v)) =
        ((radial D r)^[j] F) (u,v) := by
    interval_cases j
    · exact hleft F hv
    · simpa only [iteratedDerivWithin_one,Function.iterate_one] using
        hfirstJet F (hF.of_le (by norm_num)) v hv
    · have heq : EqOn (derivWithin (fun rho => F (inv (u,rho))) J)
          (fun rho => radial D r F (inv (u,rho))) J := by
        intro rho hmem
        obtain ⟨x,hx,rfl⟩ := hJ ▸ hmem
        rw [hfirstJet F (hF.of_le (by norm_num)) x hx]
        exact (hleft (radial D r F) hx).symm
      have hdF : ContDiffOn ℝ 1 (radial D r F) D :=
        radial_operator_contDiffOn hD (hr4.of_le (by norm_num)) hF
          (fun x hx => (hrv x hx).ne')
      rw [iteratedDerivWithin_succ,iteratedDerivWithin_one,
        derivWithin_congr heq (heq (hRMap hv))]
      simpa only [Function.iterate_succ_apply',Function.iterate_zero,id_eq] using
        hfirstJet (radial D r F) hdF v hv
  have hG : ContDiffOn ℝ 2 G D := by
    unfold G bondiGamma
    exact (hO.of_le (by norm_num)).div (Calc.contDiffOn_partialV hD (hr4.of_le (by norm_num)))
      (fun x hx => (hrv x hx).ne')
  have hB : ContDiffOn ℝ 2 B D := by
    unfold B bondiGammabar
    exact contDiffOn_const.mul (Calc.contDiffOn_partialU hD (hr4.of_le (by norm_num)))
  have hN : ContDiffOn ℝ 1 N D :=
    Calc.contDiffOn_partialU hD (hphi.of_le (by norm_num))
  exact ⟨hJdiff,hjets G hG,hjets B hB,hjets phi (hphi.of_le (by norm_num)),
    hleft N hv,hfirstJet N hN v hv⟩

end CriticalCollapse.RiiEps
