module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.UpperChart
public import CriticalCollapse.Proofs.NonColl.FullWidth
public import CriticalCollapse.Proofs.Prio4.FirstStripAmbientJets
public import CriticalCollapse.Proofs.BdFam.Families
public import CriticalCollapse.Proofs.P66ExtB.RadialChart
public import CriticalCollapse.Proofs.P66ExtA.ExteriorAssembly

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Geom BdFam P66ExtA

set_option autoImplicit false

/-- An outgoing lapse density can be restricted to a closed subrectangle,
provided the outgoing relabellings agree on its interval. -/
theorem mainNoncollapsing_restrictOutgoingLapse {I J : Set ℝ}
    {H K : ℝ → ℝ} {Ω : ℝ × ℝ → ℝ}
    (hIJ : I ⊆ J) (hI : UniqueDiffOn ℝ I)
    (hEq : EqOn H K I) (hK : DifferentiableOn ℝ K J) :
    ∀ p : ℝ × ℝ, p.2 ∈ I → outgoingChartLapse I H Ω p = outgoingChartLapse J K Ω p := by
  intro p hp
  change Ω (p.1,H p.2) * derivWithin H I p.2 = Ω (p.1,K p.2) * derivWithin K J p.2
  rw [derivWithin_congr hEq (hEq hp),
    derivWithin_subset hIJ (hI _ hp) (hK _ (hIJ hp)),hEq hp]

/-- Iterating an outgoing derivative preserves equality on the closed
carrier. This uses the within-domain derivative at the boundary. -/
theorem mainNoncollapsing_outgoingJetCongr {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (h : EqOn f g S) (j : ℕ) : EqOn ((partialV S)^[j] f) ((partialV S)^[j] g) S := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro p hp
    simpa only [Function.iterate_succ_apply'] using partialV_congr ih hp

private theorem radialJetCongr {S : Set (ℝ × ℝ)} {r r' f g : ℝ × ℝ → ℝ}
    (hr : EqOn r r' S) (h : EqOn f g S) (j : ℕ) :
    EqOn ((BdBondi.radial S r)^[j] f) ((BdBondi.radial S r')^[j] g) S := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro p hp
    simp only [Function.iterate_succ_apply', BdBondi.radial, partialV_congr ih hp, partialV_congr hr hp]

/-- Bondi quantities and their derivatives restrict from the joined carrier
to a regional solution with the same fields, including the two sides of a seam. -/
theorem mainNoncollapsing_regionalBondiRestriction
    {Λ : ℝ} {S D : Set (ℝ × ℝ)} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hSub : S ⊆ D) (hS : UniqueDiffOn ℝ S)
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSlope : ∀ p ∈ D, 0 < partialV D r p)
    (hΩ : EqOn Ω' Ω S) (hr : EqOn r' r S) (hφ : EqOn φ' φ S) :
    let Γ := Gt36.bondiGamma D Ω r
    let Γ' := Gt36.bondiGamma S Ω' r'
    let G := Gt36.bondiGammabar D r
    let G' := Gt36.bondiGammabar S r'
    let pU := partialU D φ
    let pU' := partialU S φ'
    let dr := BdBondi.radial D r
    let dr' := BdBondi.radial S r'
    (∀ j ≤ 3, EqOn ((dr'^[j]) Γ') ((dr^[j]) Γ) S ∧
      EqOn ((dr'^[j]) G') ((dr^[j]) G) S ∧ EqOn ((dr'^[j]) φ') ((dr^[j]) φ) S) ∧
    (∀ j ≤ 2, EqOn ((dr'^[j]) pU') ((dr^[j]) pU) S) := by
  intro Γ Γ' G G' pU pU' dr dr'
  have hrD := hSol.2.2.2.1
  have hφD := hSol.2.2.2.2.1
  have hD := hSol.2.1
  have hPos : ∀ p ∈ D, partialV D r p ≠ 0 := fun p hp => (hSlope p hp).ne'
  have hV : EqOn (partialV S r') (partialV D r) S := by
    intro p hp
    rw [partialV_congr hr hp, Model2.partialV_subset hSub hS hp
      (hrD.differentiableOn (by norm_num) _ (hSub hp))]
  have hU {f g : ℝ × ℝ → ℝ} (heq : EqOn f g S) (hg : DifferentiableOn ℝ g D) :
      EqOn (partialU S f) (partialU D g) S := by
    intro p hp
    rw [partialU_congr heq hp]
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1,0))
      (fderivWithin_subset hSub (hS p hp) (hg _ (hSub hp)))
  have hΓ : EqOn Γ' Γ S := fun _ hp => congrArg₂ (· / ·) (hΩ hp) (hV hp)
  have hG : EqOn G' G S := fun _ hp =>
    congrArg ((-2 : ℝ) * ·) (hU hr (hrD.differentiableOn (by norm_num)) hp)
  have hN : EqOn pU' pU S := hU hφ (hφD.differentiableOn (by norm_num))
  have hΓreg : ContDiffOn ℝ 3 Γ D := hSol.2.2.1.div (Calc.contDiffOn_partialV hD hrD) hPos
  have hGreg : ContDiffOn ℝ 3 G D := contDiffOn_const.mul (Calc.contDiffOn_partialU hD hrD)
  have hNreg : ContDiffOn ℝ 2 pU D := Calc.contDiffOn_partialU hD hφD
  have hJets {f f' : ℝ × ℝ → ℝ} (heq : EqOn f' f S) (j : ℕ) (hj : j ≤ 3)
      (hReg : ContDiffOn ℝ j f D) :
      EqOn ((dr'^[j]) f') ((dr^[j]) f) S := by
    have hrj : ContDiffOn ℝ (0+j+1 : ℕ) r D :=
      hrD.of_le (by exact_mod_cast (show 0+j+1 ≤ 4 by omega))
    have hfj : ContDiffOn ℝ (0+j : ℕ) f D := by simpa only [Nat.zero_add] using hReg
    exact (radialJetCongr hr heq j).trans
      (Prio4.firstStrip_radialIterate_restrict hS hD hSub j 0 hrj hfj hPos).2
  refine ⟨fun j hj => ⟨hJets hΓ j hj (hΓreg.of_le (by exact_mod_cast hj)),
    hJets hG j hj (hGreg.of_le (by exact_mod_cast hj)),
    hJets hφ j hj (hφD.of_le (by exact_mod_cast hj))⟩,fun j hj =>
    hJets hN j (hj.trans (by decide)) (hNreg.of_le (by exact_mod_cast hj))⟩

/-- The pure outgoing logarithmic lapse and radius jets agree with the
regional solution's at every point of its closed carrier. -/
theorem mainNoncollapsing_regionalOutgoingJets
    {Λ : ℝ} {S D : Set (ℝ × ℝ)} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hSub : S ⊆ D) (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hReg : IsDoubleNullSolution 3 Λ S Ω' r' φ')
    (hΩ : EqOn Ω' Ω S) (hr : EqOn r' r S) :
    (∀ j ≤ 3, EqOn ((partialV S)^[j] (fun p => Real.log (Ω' p)))
      ((partialV D)^[j] (fun p => Real.log (Ω p))) S) ∧
    ∀ j ≤ 4, EqOn ((partialV S)^[j] r') ((partialV D)^[j] r) S := by
  have hLog : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) D :=
    hSol.2.2.1.log (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')
  have hJet {f f' : ℝ × ℝ → ℝ} (heq : EqOn f' f S) (j : ℕ) (hf : ContDiffOn ℝ j f D) :
      EqOn ((partialV S)^[j] f') ((partialV D)^[j] f) S := by
    have hRestrict := NonColl.mainNoncollapsing_mixedJetRestrict hSub hReg.2.1 hSol.2.1 0 j
      (by simpa only [Nat.zero_add] using hf)
    exact (mainNoncollapsing_outgoingJetCongr heq j).trans hRestrict
  exact ⟨fun j hj => hJet (fun _ hp => congrArg Real.log (hΩ hp)) j (hLog.of_le (by exact_mod_cast hj)),
    fun j hj => hJet hr j (hSol.2.2.2.1.of_le (by exact_mod_cast hj))⟩

/-- The negative regional lapse uses the inverse of the same integral chart.
The density computed using its own interval is the restriction of the joined
density, including at the perturbed seam and at zero. -/
theorem mainNoncollapsing_negativeOutgoingLapse
    {L V₀ : ℝ} (hL : L < 0) (hV₀ : 0 < V₀)
    {F K J LogJac : ℝ → ℝ} {Ω : ℝ × ℝ → ℝ}
    (hF : IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc L V₀))
      (Icc L V₀) (Icc (F L) (F V₀)))
    (hNeg : IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc L 0))
      (Icc L 0) (Icc (F L) 0))
    (hK : ∀ V, HasDerivAt K (J V) V)
    (hLog : ∀ V ∈ Icc L 0, LogJac V = Real.log (derivWithin F (Icc L V₀) V)) :
    ∀ p : ℝ × ℝ, p.2 ∈ Icc (F L) 0 →
      let z := Function.invFunOn F (Icc L 0) p.2
      Ω (p.1,K z) * derivWithin K (Icc L 0) z * Real.exp (-LogJac z) =
        outgoingChartLapse (Icc (F L) (F V₀))
          (K ∘ Function.invFunOn F (Icc L V₀)) Ω p := by
  intro p hp z
  have hz := hNeg.mapsTo_inv hp
  have hSub : Icc L 0 ⊆ Icc L V₀ := Icc_subset_Icc_right hV₀.le
  have hzi : F z = p.2 := hNeg.rightInvOn hp
  have hp' := hF.mapsTo (hSub hz)
  rw [hzi] at hp'
  have hInv : Function.invFunOn F (Icc L V₀) p.2 = z := by
    rw [← hzi]
    exact hF.leftInvOn (hSub hz)
  have hDerK := (hK z).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL z hz)
  have hChain := ((hK (Function.invFunOn F (Icc L V₀) p.2)).comp_hasDerivWithinAt p.2
    (hF.symm.hasDerivWithinAt (by norm_num) hp')).derivWithin (hF.uniqueDiffOn' _ hp')
  rw [hInv] at hChain
  have hDerInv := hF.derivWithin_inv_eq (by norm_num) hp'
  rw [hInv] at hDerInv
  change Ω (p.1,K z) * derivWithin K (Icc L 0) z * Real.exp (-LogJac z) =
    Ω (p.1,K (Function.invFunOn F (Icc L V₀) p.2)) *
      derivWithin (K ∘ Function.invFunOn F (Icc L V₀)) (Icc (F L) (F V₀)) p.2
  rw [hDerK,hLog z hz,Real.exp_neg,Real.exp_log (hF.derivWithin_pos (by norm_num) (hSub hz)),
    hInv,hChain,hDerInv,mul_assoc]

/-- Convert finite exterior Bondi profiles to within-domain radial jets.
The positive radius derivative makes the whole closed fibre a coordinate
interval, so this also identifies the jets at its endpoints. -/
theorem mainNoncollapsing_exteriorProfileJets
    {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ} {u l h : ℝ} {k : ℕ}
    (hlh : l < h) (hk : k ≤ 3) (hD : UniqueDiffOn ℝ D)
    (hSlice : BondiConv2.fixedUSlice D u = Icc l h)
    (hr : ContDiffOn ℝ 4 r D) (hf : ContDiffOn ℝ k f D)
    (hPos : ∀ p ∈ D, 0 < partialV D r p) :
    ∀ v ∈ Icc l h, ∀ j ≤ k,
      exteriorBondiRadialAt D r f j u (r (u,v)) = ((BdBondi.radial D r)^[j] f) (u,v) := by
  let I := Icc l h
  let R := fun v => r (u,v)
  let J := Icc (R l) (R h)
  let P := fun ρ => f (u,Function.invFunOn R I ρ)
  have hMap : MapsTo (fun v => (u,v)) I D := by
    intro v hv
    change v ∈ BondiConv2.fixedUSlice D u
    rwa [hSlice]
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hlh
  have hRd (v : ℝ) (hv : v ∈ I) : HasDerivWithinAt R (partialV D r (u,v)) I v :=
    GammaCe.trace_hasDerivWithinAt hMap (hr.differentiableOn (by norm_num) _ (hMap hv))
  obtain ⟨hJlt,hImage,hInv,hLeft,_,hInvReg⟩ := P66ExtB.radialChart_interval (r := R) hlh
    (hr.comp (contDiffOn_const.prodMk contDiffOn_id) hMap)
    (fun v hv => by rw [(hRd v hv).derivWithin (hI v hv)]; exact hPos _ (hMap hv))
  have hRJ : MapsTo R I J := by
    intro v hv
    change R v ∈ Icc (R l) (R h)
    rw [← hImage]
    exact mem_image_of_mem _ hv
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hJlt
  have hP : ContDiffOn ℝ k P J :=
    (hf.comp (contDiffOn_const.prodMk contDiffOn_id) hMap).comp
      (hInvReg.of_le (by exact_mod_cast (show k ≤ 4 by omega))) hInv
  have hJet (j : ℕ) (hj : j ≤ k) : ∀ v ∈ I,
      iteratedDerivWithin j P J (R v) = ((BdBondi.radial D r)^[j] f) (u,v) := by
    induction j with
    | zero =>
      intro v hv
      change f (u,Function.invFunOn R I (R v)) = f (u,v)
      rw [hLeft hv]
    | succ j ih =>
      intro v hv
      let g := (BdBondi.radial D r)^[j] f
      have hg : ContDiffOn ℝ 1 g D := (Prio4.firstStrip_radialIterate_restrict hD hD
        Subset.rfl j 1 (hr.of_le (by exact_mod_cast (show 1+j+1 ≤ 4 by omega)))
        (hf.of_le (by exact_mod_cast (show 1+j ≤ k by omega)))
        (fun p hp => (hPos p hp).ne')).1
      have hDiffP : DifferentiableWithinAt ℝ (iteratedDerivWithin j P J) J (R v) :=
        hP.differentiableOn_iteratedDerivWithin
          (by exact_mod_cast (show j < k by omega)) hJ _ (hRJ hv)
      have hComp := hDiffP.hasDerivWithinAt.comp v (hRd v hv) hRJ
      have hDeriv := GammaCe.trace_hasDerivWithinAt hMap (hg.differentiableOn (by norm_num) _ (hMap hv))
      have hEq := (hI v hv).eq_deriv _ hDeriv
        (hComp.congr_of_mem (fun z hz => (ih (by omega) z hz).symm) hv)
      rw [iteratedDerivWithin_succ,Function.iterate_succ_apply']
      exact (eq_div_iff (hPos _ (hMap hv)).ne').mpr hEq.symm
  intro v hv j hj
  unfold exteriorBondiRadialAt
  rw [hSlice]
  change iteratedDerivWithin j P (R '' I) (R v) = _
  rw [hImage]
  exact hJet j hj v hv

end CriticalCollapse.Cond
