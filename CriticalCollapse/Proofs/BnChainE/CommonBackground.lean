module

public import CriticalCollapse.Proofs.BnChainA.LandedBackgroundContinuity
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology DoubleNull B0 B0x287 Elem BnChainA

/-- Graph node BND-DATA, positive background slope on both sides of V=0
. Transport the landed interior monotonicity
through the power chart and restrict the exterior positive derivative
back to the full background domain, using within-domain derivatives. -/
theorem bndData_background_slope {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (huIn : uIn < 0) (hV0 : 0 < V0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ)
    (hMono : ∀ p ∈ b0D uIn,
      1/2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p)
    (hExt : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) r p) :
    ∀ p ∈ b0P n uIn V0, 0 < partialV (b0P n uIn V0) r p := by
  obtain ⟨_,hDer,_⟩ := Prio9.bn06_backgroundChart hn huIn hV0 hs
  intro p hp
  by_cases hneg : p.2 < 0
  · have hi : p ∈ toUV n '' b0D uIn := by
      rw [toUV_image_b0D (show 1 ≤ n by omega)]
      exact ⟨hp.1,hp.2.1,hp.2.2.1,hneg⟩
    obtain ⟨q,hq,rfl⟩ := hi
    have hJac := (CovRootA.centreChartJacobian hn hq.2.2).1
    have hpos : 0 < partialV (b0D uIn) (fun q => r (toUV n q)) q :=
      (by norm_num : (0:ℝ) < 1/2).trans_le (hMono q hq)
    rw [hDer q hq] at hpos
    exact (div_pos_iff_of_pos_right hJac).mp hpos
  · have he : p ∈ regionExt uIn V0 := ⟨hp.1,hp.2.1,le_of_not_gt hneg,hp.2.2.2⟩
    have hsub : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
      ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
    rw [← Model2.partialV_subset hsub (CovRootA.uniqueDiffOn_regionExt hV0) he
      (hs.2.2.2.1.differentiableOn (by norm_num) p hp)]
    exact hExt p he

/-- Graph node BND-DATA, fixed source common chart
.
The actual smooth common coordinate transports the C3 background
and its positive outgoing slope. Both fields and the image domain
are explicit; no joint-jet regularity is assumed. -/
theorem bndData_common_background {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 vStar : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (huIn : uIn < 0) (hV0 : 0 < V0) (hvStar : vStar < 0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ)
    (hslope : ∀ p ∈ b0P n uIn V0, 0 < partialV (b0P n uIn V0) r p) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc (b0VGamma n uIn) V0
    let G := Function.invFunOn H J
    let D := (fun p : ℝ × ℝ => (p.1,H p.2)) '' b0P n uIn V0
    let Ωξ := fun p : ℝ × ℝ => Ω (p.1,G p.2)/derivWithin H J (G p.2)
    let rξ := fun p : ℝ × ℝ => r (p.1,G p.2)
    let φξ := fun p : ℝ × ℝ => φ (p.1,G p.2)
    IsDoubleNullSolution 3 Λ D Ωξ rξ φξ ∧
      ∀ p ∈ D, 0 < partialV D rξ p := by
  intro H J G D Ωξ rξ φξ
  have hn1 : 1 ≤ n := by omega
  have hAB : b0VGamma n uIn < V0 := (b0Vchart_neg (n := n) huIn).trans hV0
  have hH := (bnc01_common_compact_charts hn1 hvStar hAB).1
  change IsIncrDiffeoOn 4 H G J (Icc (H (b0VGamma n uIn)) (H V0)) at hH
  let I := Ico uIn 0
  have hid : IsIncrDiffeoOn 4 (fun u : ℝ => u) (fun u : ℝ => u) I I :=
    { ordConnected := ordConnected_Ico
      ordConnected' := ordConnected_Ico
      nontrivial := ⟨uIn,⟨le_rfl,huIn⟩,uIn/2,⟨by linarith,by linarith⟩,by linarith⟩
      mapsTo := fun _ h => h
      mapsTo_inv := fun _ h => h
      leftInvOn := fun _ _ => rfl
      rightInvOn := fun _ _ => rfl
      contDiffOn := contDiffOn_id
      contDiffOn_inv := contDiffOn_id
      strictMonoOn := fun _ _ _ _ h => h }
  have hsub : b0P n uIn V0 ⊆ I ×ˢ J := by
    intro p hp
    refine ⟨⟨hp.1,hp.2.1⟩,?_,hp.2.2.2⟩
    exact ((b0Vchart_le_iff hn1 huIn hp.2.1).mpr hp.1).trans hp.2.2.1
  have hR : IsNullReparam 4 (fun u : ℝ => u) (fun u : ℝ => u) H G I I J
      (Icc (H (b0VGamma n uIn)) (H V0)) (b0P n uIn V0) D :=
    ⟨hid,hH,hsub,rfl⟩
  have hrule : ∀ p ∈ b0P n uIn V0, rξ (p.1,H p.2)=r p := by
    intro p hp
    dsimp only [rξ]
    rw [hH.leftInvOn (hsub hp).2]
  have hφrule : ∀ p ∈ b0P n uIn V0, φξ (p.1,H p.2)=φ p := by
    intro p hp
    dsimp only [φξ]
    rw [hH.leftInvOn (hsub hp).2]
  have hΩrule : ∀ p ∈ b0P n uIn V0,
      Ωξ (p.1,H p.2)=Ω p/(derivWithin (fun u : ℝ => u) I p.1 * derivWithin H J p.2) := by
    intro p hp
    have hid' := (hasDerivWithinAt_id p.1 I).derivWithin (hid.uniqueDiffOn _ (hsub hp).1)
    change derivWithin (fun u : ℝ => u) I p.1=1 at hid'
    dsimp only [Ωξ]
    rw [hH.leftInvOn (hsub hp).2,hid',one_mul]
  refine ⟨(isDoubleNullSolution_reparam_iff hR hrule hφrule hΩrule).mpr hs,?_⟩
  rintro p ⟨q,hq,rfl⟩
  have he := (partials_r_of_reparam hR (by norm_num) hs.2.1
    (hs.2.2.2.1.of_le (by norm_num)) hrule hq).2
  rw [he]
  exact mul_pos (hH.symm.derivWithin_pos (by norm_num) (hH.mapsTo (hsub hq).2)) (hslope q hq)

end CriticalCollapse.BnChainE
