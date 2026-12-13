module

public import CriticalCollapse.Proofs.NonColl.IncomingEqualRadius
public import CriticalCollapse.Proofs.BnChainB.CommonConeDatum

@[expose] public section

namespace CriticalCollapse.NonColl

open Set BnChainB

/-- Exterior contribution to BN-05e (BNASM-CLOSE §§5.1–5.2).
A transition defined only on the exterior transports its scalar jets
in area radius to the retained native cone, including the zero ray.
The whole-cone radial interval and the shorter exterior interval use
their own within-domain derivatives. -/
theorem bn05e_exteriorNativeConeDatum
    {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ} {a l x W : ℝ} {H : ℝ → ℝ}
    (hlx : l < x) (hW : 0 < W) (hD : UniqueDiffOn ℝ D)
    (hCone : MapsTo (fun v => (a,v)) (Icc l x) D)
    (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hSlope : ∀ v ∈ Icc l x, 0 < partialV D r (a,v))
    (hH : MapsTo H (Icc 0 W) (Icc l x))
    (hHcont : ContinuousOn H (Icc 0 W))
    (hHmono : StrictMonoOn H (Icc 0 W)) (hEnd : H W = x) :
    let rf := fun p : ℝ × ℝ => r (p.1,H p.2)
    let φf := fun p : ℝ × ℝ => φ (p.1,H p.2)
    let R := Icc (r (a,l)) (r (a,x))
    let S := Icc (r (a,H 0)) (r (a,x))
    let f := coneDatum a l x r φ
    let g := coneDatum a 0 W rf φf
    S ⊆ R ∧
    ∀ w ∈ Icc 0 W, ∀ j ≤ 2,
      iteratedDerivWithin j g S (r (a,H w)) = iteratedDerivWithin j f R (r (a,H w)) := by
  intro rf φf R S f g
  obtain ⟨hMono,hBij,hCont,_⟩ :=
    incomingConeBondiJetIdentities hlx hD hCone hr hφ hSlope
  have hMonoF : StrictMonoOn (fun w => rf (a,w)) (Icc 0 W) :=
    hMono.comp hHmono hH
  have hRne : r (a,l) < r (a,x) := hMono ⟨le_rfl,hlx.le⟩ ⟨hlx.le,le_rfl⟩ hlx
  have hLeft : (0 : ℝ) ∈ Icc 0 W := ⟨le_rfl,hW.le⟩
  have hRight : W ∈ Icc 0 W := ⟨hW.le,le_rfl⟩
  have hSne : r (a,H 0) < r (a,x) := by
    have he := hMonoF hLeft hRight hW
    simpa only [rf,hEnd] using he
  have hRS : S ⊆ R := Icc_subset_Icc_left (hBij.mapsTo (hH hLeft)).1
  have hContinuous : ContinuousOn (fun w => rf (a,w)) (Icc 0 W) := by
    have hLine := hr.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hCone
    exact hLine.comp hHcont hH
  have hImage : (fun w => rf (a,w)) '' Icc 0 W = S := by
    rw [hContinuous.image_Icc_of_monotoneOn hW.le hMonoF.monotoneOn]
    simp only [rf,hEnd,S]
  have hSurj : SurjOn (fun w => rf (a,w)) (Icc 0 W)
      (Icc (rf (a,0)) (rf (a,W))) := by
    rw [show Icc (rf (a,0)) (rf (a,W)) = S by simp only [rf,hEnd,S], ← hImage]
    exact surjOn_image _ _
  have hEqual := bn05_coneDatum_reparametrize (φ := φf) (φ' := φ) hMonoF hMono hH
    (fun _ _ => ⟨rfl,rfl⟩) hSurj
  have hEq : EqOn f g S := by
    simpa only [rf,hEnd] using hEqual.1
  refine ⟨hRS,?_⟩
  intro w hw j hj
  have hMem : r (a,H w) ∈ S := hImage ▸ mem_image_of_mem (fun w => rf (a,w)) hw
  rw [iteratedDerivWithin_congr hEq.symm hMem]
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [iteratedFDerivWithin_subset hRS (uniqueDiffOn_Icc hSne) (uniqueDiffOn_Icc hRne)
    (hCont.of_le (by exact_mod_cast hj)) hMem]

/-- Exterior input to the four-piece BN-05e assembly
(BNASM-CLOSE §§5.2–5.3). A fixed-width paired comparison in the
normalized exterior supplies the same positive-order estimates on
the full native radial interval. The physical radius difference is
kept in its weighted form for the separate exterior clause. -/
theorem bn05e_exteriorPaired_onNativeCone
    {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ} {a l x W : ℝ} {H : ℝ → ℝ}
    {f₀ r₀ : ℝ → ℝ} {J₀ : Set ℝ} {ε B K weight : ℝ}
    (hlx : l < x) (hW : 0 < W) (hD : UniqueDiffOn ℝ D)
    (hCone : MapsTo (fun v => (a,v)) (Icc l x) D)
    (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hSlope : ∀ v ∈ Icc l x, 0 < partialV D r (a,v))
    (hH : MapsTo H (Icc 0 W) (Icc l x))
    (hHcont : ContinuousOn H (Icc 0 W))
    (hHmono : StrictMonoOn H (Icc 0 W)) (hEnd : H W = x) :
    let rf := fun p : ℝ × ℝ => r (p.1,H p.2)
    let φf := fun p : ℝ × ℝ => φ (p.1,H p.2)
    let S := Icc (rf (a,0)) (rf (a,W))
    let g := coneDatum a 0 W rf φf
    (∀ w ∈ Icc 0 W,
      |rf (a,w) - r₀ w| ≤ B * ε * weight ∧
      ∀ j ∈ Icc (1 : ℕ) 2,
        |iteratedDerivWithin j g S (rf (a,w)) -
          (1-ε) * iteratedDerivWithin j f₀ J₀ (r₀ w)| ≤ K * ε) →
    let R := Icc (r (a,l)) (r (a,x))
    let f := coneDatum a l x r φ
    ∀ w ∈ Icc 0 W,
      |r (a,H w) - r₀ w| ≤ B * ε * weight ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
        |iteratedDerivWithin j f R (r (a,H w)) -
          (1-ε) * iteratedDerivWithin j f₀ J₀ (r₀ w)| ≤ K * ε := by
  intro rf φf S g hRows R f w hw
  have hJets := (bn05e_exteriorNativeConeDatum hlx hW hD hCone hr hφ hSlope
    hH hHcont hHmono hEnd).2
  have hS : S = Icc (r (a,H 0)) (r (a,x)) := by
    simp only [S,rf,hEnd]
  refine ⟨(hRows w hw).1,?_⟩
  intro j hj hj₂
  rw [← hJets w hw j hj₂, ← hS]
  exact (hRows w hw).2 j ⟨hj,hj₂⟩

end CriticalCollapse.NonColl
