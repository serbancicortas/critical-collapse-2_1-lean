module

public import CriticalCollapse.Proofs.BnChainA.LandedConeData
public import CriticalCollapse.Proofs.CextO.Forward
public import CriticalCollapse.Proofs.Model2.DiffeoOf

@[expose] public section

namespace CriticalCollapse.NonColl

open Set B0 B0x287 B0ChainB CextO DoubleNull Elem

/-- BN-02(v), BN-04 and BN-11(ii) (BRANCH-NEGATIVE L.104–115,
L.147–149, L.344–355). The outgoing traces of the prescribed backward
data determine the same area-radius datum used by the forward
development. The equality covers the complete matching cone through
the chosen old-coordinate cutoff. -/
theorem bn11_prescribedMatchingCone
    {n : ℕ} (hn : 4 ≤ n) {Λ a V₀ ε Vcut X : ℝ}
    {Ωbg rbg φbg rB φB : ℝ × ℝ → ℝ} {K : ℝ → ℝ}
    (hΛ : Λ < 0) (ha : a < 0) (hV₀ : 0 < V₀) (he : uEps ε ∈ Ico a 0)
    (hBackground :
      IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωbg rbg φbg ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ωbg) (b0D a) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV n p)) (b0D a) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV n p)) (b0D a)) ∧
      ∀ u ∈ Ico a 0, rbg (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n a V₀) Ωbg rbg (u,b0VGamma n u) = 0 ∧
        φbg (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n a V₀) rbg (u,b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hRight : ∀ p ∈ regionExt a V₀, 0 < partialV (regionExt a V₀) rbg p)
    (hcut : Vcut ∈ Icc 0 V₀)
    (hK : IsIncrDiffeoOn 4 K (Function.invFunOn K (forwardConeInterval n V₀ ε))
      (forwardConeInterval n V₀ ε) (Icc (uEps ε) X))
    (hTrace : ∀ V ∈ forwardConeInterval n V₀ ε,
      rB (uEps ε,K V) = rbg (uEps ε,V) ∧
      φB (uEps ε,K V) = (1-ε) * φbg (uEps ε,V)) :
    let t := uEps ε
    let b := K Vcut
    let R := forwardRadius rbg V₀ ε
    let d := forwardDatum n rbg φbg V₀ ε
    t < b ∧ rB (t,t) = 0 ∧ rB (t,b) ∈ Ioc 0 R ∧
    ContDiffOn ℝ 3 d (Icc 0 R) ∧
    (∀ ξ ∈ Icc t X, 0 < derivWithin (fun v => rB (t,v)) (Icc t X) ξ) ∧
    StrictMonoOn (fun ξ => rB (t,ξ)) (Icc t b) ∧
    ∀ ξ ∈ Icc t b, d (rB (t,ξ)) = φB (t,ξ) := by
  let t := uEps ε
  let L := b0VGamma n t
  let I := forwardConeInterval n V₀ ε
  let D := b0P n a V₀
  let r := fun V => rbg (t,V)
  let R := forwardRadius rbg V₀ ε
  let b := K Vcut
  let Ki := Function.invFunOn K I
  have hI : I = Icc L V₀ := rfl
  have hL : L < 0 := b0Vchart_neg he.2
  have hLV : L < V₀ := hL.trans hV₀
  have hLm : L ∈ I := hI.symm ▸ ⟨le_rfl,hLV.le⟩
  have hVm : V₀ ∈ I := hI.symm ▸ ⟨hLV.le,le_rfl⟩
  have hCm : Vcut ∈ I := hI.symm ▸ ⟨hL.le.trans hcut.1,hcut.2⟩
  have hLine : MapsTo (fun V => (t,V)) I D := by
    intro V hV
    have hV' : V ∈ Icc L V₀ := hI ▸ hV
    exact ⟨he.1,he.2,hV'.1,hV'.2⟩
  have hbg := hBackground.1
  have hr0 := (hBackground.2.2 _ he).1
  have hLeft := b0Mono_fromSolution_of_inputs hn hΛ ha hV₀ hBackground
  obtain ⟨_,hPaper,_⟩ := Prio9.bn06_backgroundChart hn ha hV₀ hbg
  have hRightSub : regionExt a V₀ ⊆ D := fun q hq =>
    ⟨hq.1,hq.2.1,(b0Vchart_neg (n := n) hq.2.1).le.trans hq.2.2.1,hq.2.2.2⟩
  have hReg : ContDiffOn ℝ 4 r I := hbg.2.2.2.1.comp (by fun_prop) hLine
  have hPos : ∀ V ∈ I, 0 < derivWithin r I V := by
    intro V hV
    have hDer := GammaCe.trace_hasDerivWithinAt (fun _ hW => hLine hW)
      (hbg.2.2.2.1.differentiableOn (by norm_num) _ (hLine hV))
    change HasDerivWithinAt r (partialV D rbg (t,V)) I V at hDer
    rw [hDer.derivWithin (IsIncrDiffeoOn.uniqueDiffOn hK V hV)]
    by_cases hneg : V < 0
    · have hn1 : 1 ≤ n := by omega
      let v := b0vOfV n V
      have hv : v < 0 := b0vOfV_neg hneg
      have hVeq : b0Vchart n v = V := b0Vchart_b0vOfV hn1 hneg
      have hV' : V ∈ Icc L V₀ := hI ▸ hV
      have htv : t ≤ v := (b0Vchart_le_iff hn1 he.2 hv).mp (hVeq.symm ▸ hV'.1)
      have hp : (t,v) ∈ b0D a := ⟨he.1,htv,hv⟩
      have hP := hPaper (t,v) hp
      have hR : 0 < partialV (b0D a) (rbg ∘ toUV n) (t,v) :=
        (by norm_num : (0:ℝ) < 1/2).trans_le (hLeft _ hp).2.1
      change 0 < partialV (b0D a) (fun q => rbg (toUV n q)) (t,v) at hR
      rw [hP] at hR
      have hJ := (CovRootA.centreChartJacobian hn hv).1
      have hPV := (div_pos_iff_of_pos_right hJ).mp hR
      change 0 < partialV D rbg (t,b0Vchart n v) at hPV
      simpa only [hVeq] using hPV
    · have hp : (t,V) ∈ regionExt a V₀ :=
        ⟨he.1,he.2,le_of_not_gt hneg,(show V ∈ Icc L V₀ from hI ▸ hV).2⟩
      rw [← Model2.partialV_subset hRightSub (CovRootA.uniqueDiffOn_regionExt hV₀) hp
        (hbg.2.2.2.1.differentiableOn (by norm_num) _ (hLine hV))]
      exact hRight _ hp
  have hRad := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    hK.ordConnected hK.nontrivial hReg (by norm_num) hPos
  have hC : ContinuousOn r (Icc L V₀) := hI ▸ hReg.continuousOn
  have hM : MonotoneOn r (Icc L V₀) := hI ▸ hRad.strictMonoOn.monotoneOn
  have hImage : r '' I = Icc 0 R := by
    calc
      r '' I = r '' Icc L V₀ := congrArg (fun S => r '' S) hI
      _ = Icc (r L) (r V₀) := hC.image_Icc_of_monotoneOn hLV.le hM
      _ = Icc 0 R := congrArg (fun x => Icc x R) hr0
  have hDatum : ContDiffOn ℝ 3 (forwardDatum n rbg φbg V₀ ε) (Icc 0 R) := by
    have hφ : ContDiffOn ℝ 3 (fun V => φbg (t,V)) I :=
      hbg.2.2.2.2.1.comp (by fun_prop) hLine
    rw [← hImage]
    exact contDiffOn_const.mul (hφ.comp (hRad.contDiffOn_inv.of_le (by norm_num))
      hRad.mapsTo_inv)
  have htMem : t ∈ Icc t X := ⟨le_rfl,(hK.mapsTo hLm).1.trans (hK.mapsTo hLm).2⟩
  have hKL : K L = t := by
    apply le_antisymm _ (hK.mapsTo hLm).1
    have hPre : Ki t ∈ I := hK.mapsTo_inv htMem
    exact (hK.strictMonoOn.monotoneOn hLm hPre (show Ki t ∈ Icc L V₀ from hI ▸ hPre).1).trans_eq
      (hK.rightInvOn htMem)
  have htb : t < b := hKL ▸ hK.strictMonoOn hLm hCm (hL.trans_le hcut.1)
  have hSub : Icc t b ⊆ Icc t X := Icc_subset_Icc le_rfl (hK.mapsTo hCm).2
  have hEq : EqOn (fun ξ => rB (t,ξ)) (r ∘ Ki) (Icc t X) := by
    intro ξ hξ
    have h := (hTrace (Ki ξ) (hK.mapsTo_inv hξ)).1
    rwa [hK.rightInvOn hξ] at h
  have hDR : ∀ ξ ∈ Icc t X, 0 < derivWithin (fun v => rB (t,v)) (Icc t X) ξ := by
    intro ξ hξ
    rw [derivWithin_congr hEq (hEq hξ)]
    have hD := ((hReg.differentiableOn (by norm_num) _ (hK.mapsTo_inv hξ)).hasDerivWithinAt).comp ξ
      ((hK.contDiffOn_inv.differentiableOn (by norm_num) ξ hξ).hasDerivWithinAt)
      hK.mapsTo_inv
    rw [hD.derivWithin (hK.uniqueDiffOn' ξ hξ)]
    exact mul_pos (hPos _ (hK.mapsTo_inv hξ)) (hK.symm.derivWithin_pos (by norm_num) hξ)
  have hRange : rB (t,b) ∈ Ioc 0 R := by
    change rB (t,K Vcut) ∈ Ioc 0 R
    rw [(hTrace _ hCm).1]
    exact ⟨hr0 ▸ hRad.strictMonoOn hLm hCm (hL.trans_le hcut.1),
      hRad.strictMonoOn.monotoneOn hCm hVm hcut.2⟩
  refine ⟨htb,?_,hRange,hDatum,hDR,?_,?_⟩
  · change rB (t,t) = 0
    exact (congrArg (fun v => rB (t,v)) hKL).symm.trans ((hTrace L hLm).1.trans hr0)
  · intro x hx y hy hxy
    rw [hEq (hSub hx), hEq (hSub hy)]
    exact hRad.strictMonoOn (hK.mapsTo_inv (hSub hx)) (hK.mapsTo_inv (hSub hy))
      (hK.symm.strictMonoOn (hSub hx) (hSub hy) hxy)
  · intro ξ hξ
    have h := hTrace (Ki ξ) (hK.mapsTo_inv (hSub hξ))
    rw [hK.rightInvOn (hSub hξ)] at h
    rw [h.1, forwardDatum, forwardAreaInverse,
      hRad.strictMonoOn.injOn.leftInvOn_invFunOn (hK.mapsTo_inv (hSub hξ)), h.2]

end CriticalCollapse.NonColl
