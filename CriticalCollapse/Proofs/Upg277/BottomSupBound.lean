module

public import CriticalCollapse.Proofs.Upg277.BottomHolderBound
public import CriticalCollapse.Proofs.Upg277.JetInterpolation
public import CriticalCollapse.Proofs.CextO2.OldSup

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b ZClass CextO2
open scoped ENNReal

/-- Graph node C3-UPG(iv), numerical edge conversion (619–622): a finite numerical Holder cap controls all edge pairs. -/
theorem holder1_pairs_of_le {I : Set ℝ} {f : ℝ → ℝ} {β H : ℝ}
    (hH : 0 ≤ H) (hh : holderSemi1 β I f ≤ ENNReal.ofReal H) :
    ∀ x ∈ I, ∀ y ∈ I, |f x-f y| ≤ H*|x-y|^β := by
  intro x hx y hy
  have hfin := hh.trans_lt ENNReal.ofReal_lt_top
  exact (abs_sub_le_holderSemi1 hfin.ne hx hy).trans
    (mul_le_mul_of_nonneg_right
      (by simpa only [ENNReal.toReal_ofReal hH] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hh)
      (Real.rpow_nonneg (abs_nonneg _) _))

/-- Graph node C3-UPG(iv), actual bottom sup inputs (619–622): lower-order T2 and the old tracked Holder sizes give
all three required top tangential sup caps, affine in those sizes.
No third/fourth derivative compactness cap is selected. -/
theorem c3Upg_far_bottom_sup_le {Λ R α a τ eta C P W T : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hα : 1/2 < α ∧ α < 1) (hη : 0 < eta) (hητ : eta ≤ τ) (hτa : τ < a)
    (hD : centreTriangle 0 a ⊆ D) (hC : 0 ≤ C)
    (hP : 0 ≤ P) (hW : 0 ≤ W) (hT : 0 ≤ T)
    (hreg : ContDiffOn ℝ 3 Ω (centreTriangle 0 τ) ∧
      ContDiffOn ℝ 4 r (centreTriangle 0 τ) ∧ ContDiffOn ℝ 3 φ (centreTriangle 0 τ))
    (hTop : truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C)
    (hp : c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ) ≤ ENNReal.ofReal P)
    (hw : c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 τ))
      (pullbackRhoT (fun p => Real.log (Ω p))) ≤ ENNReal.ofReal W)
    (hr : c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) ≤ ENNReal.ofReal T) :
    let uB := τ-eta+eta/4
    let vB := τ-eta/2
    let q := (eta/8)^(-(1/2:ℝ))+(eta/16)^(-(1/2:ℝ))
    (∀ u ∈ Icc 0 uB, |iteratedDerivWithin 3 (fun u => φ (u,vB)) (Icc 0 uB) u| ≤
      6*C/uB+8*q*P*uB^α) ∧
    (∀ u ∈ Icc 0 uB, |iteratedDerivWithin 3 (fun u => Real.log (Ω (u,vB))) (Icc 0 uB) u| ≤
      6*C/uB+8*W*uB^(α-1/2)) ∧
    (∀ u ∈ Icc 0 uB, |iteratedDerivWithin 4 (fun u => r (u,vB)) (Icc 0 uB) u| ≤
      6*C/uB+16*T*uB^(α-1/2)) := by
  dsimp only
  let uB := τ-eta+eta/4
  let vB := τ-eta/2
  let I := Icc (0:ℝ) uB
  let q := (eta/8)^(-(1/2:ℝ))+(eta/16)^(-(1/2:ℝ))
  have hu : 0 < uB := by dsimp [uB]; linarith
  have hτ : 0 < τ := hη.trans_le hητ
  have hOldD : centreTriangle 0 τ ⊆ D := fun p hp => hD ⟨hp.1,hp.2.1,hp.2.2.trans hτa.le⟩
  have hmap : MapsTo (fun u : ℝ => ((u,vB) : ℝ × ℝ)) I (centreTriangle 0 τ) := by
    intro x hx
    dsimp [I,uB,vB] at *
    exact ⟨hx.1,by linarith [hx.2],by linarith⟩
  have cp : ContDiffOn ℝ 3 (fun u => φ (u,vB)) I := hreg.2.2.comp (by fun_prop) hmap
  have cw : ContDiffOn ℝ 3 (fun u => Real.log (Ω (u,vB))) I :=
    (hreg.1.log (fun p hp => (hdev.2.2.2.2.2.1.2.2.2.2.2.1 p (hOldD hp)).ne')).comp (by fun_prop) hmap
  have cr : ContDiffOn ℝ 4 (fun u => r (u,vB)) I := hreg.2.1.comp (by fun_prop) hmap
  have low := ctxStrip_oldEdgeSup (u₀ := 0) (u₁ := uB) (v := vB) hdev (fun p hp => hD hp.1) ⟨hτ,hτa⟩ hC
    le_rfl hu (by dsimp [uB,vB]; linarith) (by dsimp [vB]; linarith) hTop
  have lows (x : ℝ) (hx : x ∈ I) :
      |iteratedDerivWithin 2 (fun u => φ (u,vB)) I x| ≤ 3*C ∧
      |iteratedDerivWithin 2 (fun u => Real.log (Ω (u,vB))) I x| ≤ 3*C ∧
      |iteratedDerivWithin 3 (fun u => r (u,vB)) I x| ≤ 3*C := by
    have hb1 : supNorm1 I (iteratedDerivWithin 2 (fun u => φ (u,vB)) I) ≤ ENNReal.ofReal (3*C) :=
      le_self_add.trans (le_self_add.trans low)
    have hb2 : supNorm1 I (iteratedDerivWithin 2 (fun u => Real.log (Ω (u,vB))) I) ≤ ENNReal.ofReal (3*C) :=
      le_add_self.trans (le_self_add.trans low)
    have hb3 : supNorm1 I (iteratedDerivWithin 3 (fun u => r (u,vB)) I) ≤ ENNReal.ofReal (3*C) := le_add_self.trans low
    exact ⟨(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ((le_iSup₂_of_le x hx le_rfl).trans hb1),
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ((le_iSup₂_of_le x hx le_rfl).trans hb2),
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ((le_iSup₂_of_le x hx le_rfl).trans hb3)⟩
  obtain ⟨bp,bw,br⟩ := c3Upg_far_bottom_holder_le hdev hα hη hητ hOldD hreg
    (hp.trans_lt ENNReal.ofReal_lt_top) (hr.trans_lt ENNReal.ofReal_lt_top) (hw.trans_lt ENNReal.ofReal_lt_top)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have bp' : holderSemi1 α I (iteratedDerivWithin 3 (fun u => φ (u,vB)) I) ≤ ENNReal.ofReal (8*q*P) := by
    apply (bp.trans (mul_le_mul_of_nonneg_left hp (by positivity))).trans_eq
    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hq)]
  have bw' : holderSemi1 (α-1/2) I (iteratedDerivWithin 3 (fun u => Real.log (Ω (u,vB))) I) ≤ ENNReal.ofReal (8*W) := by
    apply (bw.trans (mul_le_mul_of_nonneg_left hw (by positivity))).trans_eq
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  have br' : holderSemi1 (α-1/2) I (iteratedDerivWithin 4 (fun u => r (u,vB)) I) ≤ ENNReal.ofReal (16*T) := by
    apply (br.trans (mul_le_mul_of_nonneg_left hr (by positivity))).trans_eq
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
  have hsp := c3Upg_top_sup_of_lower_and_holder hu (by linarith only [hα.1])
    (show 0 ≤ 8*q*P by positivity)
    (cp.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hu))
    (fun x hx => YClass.hasDerivWithinAt_iter cp hu (by norm_num : 2 < 3) hx)
    (fun x hx => (lows x hx).1) (holder1_pairs_of_le (by positivity) bp')
  have hsw := c3Upg_top_sup_of_lower_and_holder hu (by linarith only [hα.1])
    (show 0 ≤ 8*W by positivity)
    (cw.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hu))
    (fun x hx => YClass.hasDerivWithinAt_iter cw hu (by norm_num : 2 < 3) hx)
    (fun x hx => (lows x hx).2.1) (holder1_pairs_of_le (by positivity) bw')
  have hsr := c3Upg_top_sup_of_lower_and_holder hu (by linarith only [hα.1])
    (show 0 ≤ 16*T by positivity)
    (cr.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc hu))
    (fun x hx => YClass.hasDerivWithinAt_iter cr hu (by norm_num : 3 < 4) hx)
    (fun x hx => (lows x hx).2.2) (holder1_pairs_of_le (by positivity) br')
  simpa only [sub_zero,show (2:ℝ)*(3*C)=6*C by ring] using And.intro hsp (And.intro hsw hsr)

end CriticalCollapse.Upg277
