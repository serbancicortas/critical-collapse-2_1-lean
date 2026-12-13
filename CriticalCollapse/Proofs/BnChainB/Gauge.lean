module

public import CriticalCollapse.Proofs.BnChainB.EqualRadius
public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function DoubleNull

/-- Graph node BN-11(i), the actual area-radius model gauge
. Its C4 inverse is constructed from
C4 radius and the positive within-cone derivative. -/
theorem bn11_model_gauge {u a b : ℝ} {r : ℝ × ℝ → ℝ}
    (hab : a < b) (hr : ContDiffOn ℝ 4 (fun x => r (u,x)) (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < derivWithin (fun y => r (u,y)) (Icc a b) x)
    (hcentre : r (u,a) = 0) :
    let G := fun x => 2*r (u,x)
    IsIncrDiffeoOn 4 G (Function.invFunOn G (Icc a b)) (Icc a b)
      (Icc 0 (2*r (u,b))) ∧ G a = 0 := by
  intro G
  have hG : ContDiffOn ℝ 4 G (Icc a b) := contDiffOn_const.mul hr
  have hGp : ∀ x ∈ Icc a b, 0 < derivWithin G (Icc a b) x := by
    intro x hx
    have he := ((hr.differentiableOn (by norm_num) x hx).hasDerivWithinAt.const_mul 2).derivWithin
      (uniqueDiffOn_Icc hab x hx)
    change derivWithin G (Icc a b) x = _ at he
    rw [he]
    exact mul_pos (by norm_num) (hpos x hx)
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Icc ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩ hG (by norm_num) hGp
  have hGa : G a = 0 := by dsimp [G]; rw [hcentre]; ring
  have himage : G '' Icc a b = Icc 0 (2*r (u,b)) := by
    rw [hG.continuousOn.image_Icc_of_monotoneOn hab.le hd.strictMonoOn.monotoneOn,hGa]
  exact ⟨by rwa [← himage],hGa⟩

/-- Graph node BN-11(ii), the source coordinate composition H=G o g^-1
. Both forward and inverse C4 regularity
are proved, and the common-cone identity is retained. -/
theorem bn11_composed_gauge {I J K : Set ℝ} {G Gi g gi : ℝ → ℝ}
    (hG : IsIncrDiffeoOn 4 G Gi I K) (hg : IsIncrDiffeoOn 4 g gi I J) :
    IsIncrDiffeoOn 4 (G ∘ gi) (g ∘ Gi) J K ∧
      ∀ x ∈ I, (G ∘ gi) (g x) = G x := by
  refine ⟨{
    ordConnected := hg.ordConnected'
    ordConnected' := hG.ordConnected'
    nontrivial := hg.nontrivial'
    mapsTo := hG.mapsTo.comp hg.mapsTo_inv
    mapsTo_inv := hg.mapsTo.comp hG.mapsTo_inv
    leftInvOn := ?_
    rightInvOn := ?_
    contDiffOn := hG.contDiffOn.comp hg.contDiffOn_inv hg.mapsTo_inv
    contDiffOn_inv := hg.contDiffOn.comp hG.contDiffOn_inv hG.mapsTo_inv
    strictMonoOn := ?_ },?_⟩
  · intro y hy
    simp only [comp_apply]
    rw [hG.leftInvOn (hg.mapsTo_inv hy),hg.rightInvOn hy]
  · intro y hy
    simp only [comp_apply]
    rw [hg.leftInvOn (hG.mapsTo_inv hy),hG.rightInvOn hy]
  · intro y hy z hz hyz
    exact hG.strictMonoOn (hg.mapsTo_inv hy) (hg.mapsTo_inv hz)
      (hg.symm.strictMonoOn hy hz hyz)
  · intro x hx
    exact congrArg G (hg.leftInvOn hx)

/-- Graph node BN-11(iv), exact initial-cone radius and scalar trace
. The inverse of 2r and the inverse of r
are identified on the actual common radial interval. -/
theorem bn11_initial_data {u a b rIn : ℝ} {r φ : ℝ × ℝ → ℝ}
    (hG : IsIncrDiffeoOn 4 (fun x => 2*r (u,x))
      (Function.invFunOn (fun x => 2*r (u,x)) (Icc a b)) (Icc a b) (Icc 0 (2*r (u,b))))
    (hR : BijOn (fun x => r (u,x)) (Icc a b) (Icc 0 (r (u,b))))
    (hrIn : rIn ≤ r (u,b)) {W : ℝ} (hW : W ∈ Icc 0 (2*rIn)) :
    let xi := Function.invFunOn (fun x => 2*r (u,x)) (Icc a b) W
    r (u,xi) = W/2 ∧ φ (u,xi) = coneDatum u a b r φ (W/2) := by
  intro xi
  have hW' : W ∈ Icc 0 (2*r (u,b)) := ⟨hW.1,hW.2.trans (by linarith)⟩
  have hρ : W/2 ∈ Icc 0 (r (u,b)) := ⟨by linarith [hW.1],by linarith [hW'.2]⟩
  have hxi : xi ∈ Icc a b := hG.mapsTo_inv hW'
  have hxiR : r (u,xi) = W/2 := by
    have he := hG.rightInvOn hW'
    change 2*r (u,xi) = W at he
    linarith
  have hradInv : Function.invFunOn (fun x => r (u,x)) (Icc a b) (W/2) ∈ Icc a b :=
    hR.surjOn.mapsTo_invFunOn hρ
  have heq : xi = Function.invFunOn (fun x => r (u,x)) (Icc a b) (W/2) :=
    hR.injOn hxi hradInv (hxiR.trans (hR.surjOn.rightInvOn_invFunOn hρ).symm)
  exact ⟨hxiR,by rw [heq]; rfl⟩

end CriticalCollapse.BnChainB
