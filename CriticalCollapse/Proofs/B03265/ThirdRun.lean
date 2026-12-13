module

public import CriticalCollapse.Proofs.B03265.ThirdInvariance
public import CriticalCollapse.Proofs.B03265.ThirdBanach
public import CriticalCollapse.Proofs.Rho260.C3Root

@[expose] public section
namespace CriticalCollapse.B03265
open Set YClass Gt18L2 Core239 Rho254 Rho260 ReadyD179 C3xCont212
open GtCt14 GtCore148 Loc4 Loc4b Loc4Tame157 Flat Abel ZClass

/-- Graph node C3-CT-MAIN/route-banach, steps 2-4
: the actual Banach
fixed point for the extended datum lies in B³ at exactly the source
capped width and affine top radius. The width has no M3 dependence. -/
theorem c3CtMainRouteBanach_trace (Λ α M : ℝ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) :
    ∀ (M3 ρ : ℝ) (φ : ℝ → ℝ), 0 < ρ → MemY3 α ρ φ →
      yNorm α ρ φ ≤ M → y3Norm α ρ φ ≤ M3 →
      let δ := rhoC3Delta Λ α M ρ
      let K := Inv216.ballRadius α (cE*M)
      let R := thirdRadius Λ α M M3
      0 < δ ∧ ∃ (F : ℝ → ℝ) (X : Triple),
        F ∈ thirdTraceBall (α-1/2) δ K R (φ 0) ∧ X ∈ classUJ Λ F 0 δ ∧
        EqOn F (abelInverse δ (fun v => ext3 (rhoHat ρ) φ (centreConeRadius X v)-
          centreCorrection δ X v)) (Icc 0 δ) ∧
        (∀ (G : ℝ → ℝ) (Y : Triple), G ∈ traceBall (α-1/2) δ K (φ 0) →
          Y ∈ classUJ Λ G 0 δ →
          EqOn G (abelInverse δ (fun v => ext3 (rhoHat ρ) φ (centreConeRadius Y v)-
            centreCorrection δ Y v)) (Icc 0 δ) → EqOn G F (Icc 0 δ)) := by
  classical
  intro M3 ρ φ hρ hφ hφM hφM3
  dsimp only
  let δ := rhoC3Delta Λ α M ρ
  let K := Inv216.ballRadius α (cE*M)
  let R := thirdRadius Λ α M M3
  let ψ := ext3 (rhoHat ρ) φ
  let L := 2*rhoHat ρ
  have hM : 0 ≤ M := yNorm_nonneg.trans hφM
  have hM3 : 0 ≤ M3 := y3Norm_nonneg.trans hφM3
  have hME : 0 ≤ cE*M := mul_nonneg (by norm_num [cE]) hM
  have hR : 1 ≤ R := (thirdRadius_bounds hα hM3).1
  have hK : 1 ≤ K := Inv216.ballRadius_ge_one hα.1 hME
  have hδ : 0 < δ := (rhoC3_constants_pos (Λ := Λ) hα hM hρ).2.2.1
  have hδ1 : δ ≤ 1 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨hL,hL1,hψ,hψ3,hψM,hψM3,hψ1,hψ0,_,hcap⟩ :=
    c3CtMainRhoExtension_data hα hρ hφ hφM hφM3
  change ψ 0 = φ 0 at hψ0
  have hdom : 17/32*δ ≤ L := hcap δ (min_le_right _ _)
  have hstar : δ ≤ deltaStar Λ α (cE*M) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have core := (gtCtCore_nonnegData Λ α hΛ hα (cE*M) hME).2
    L ψ δ hL hL1 hψ hψM hδ hstar hdom
  dsimp only at core
  obtain ⟨_,Sigma,hSigma,_,hctr,_⟩ := core
  let B := {F // F ∈ traceBall (α-1/2) δ K (ψ 0)}
  let H := {F // F ∈ thirdTraceBall (α-1/2) δ K R (ψ 0)}
  let low : H → B := fun F => ⟨F.1,F.2.1⟩
  let Θ : H → ℝ → ℝ := fun F => abelInverse δ (fun v =>
    ψ (centreConeRadius (Sigma (low F)) v)-centreCorrection δ (Sigma (low F)) v)
  have hm (F : H) : Θ F ∈ thirdTraceBall (α-1/2) δ K R (ψ 0) :=
    (thirdTraceBall_invariance hΛ hα hM hM3 hL hL1 hψ hψ3 hψM hψM3 hψ1
      hδ le_rfl hdom F.2 (hSigma (low F)).1).1
  let T : H → H := fun F => ⟨Θ F,hm F⟩
  have h0 : |ψ 0| ≤ cE*M := by
    have h := abs_le_ckNorm (hψ.1.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2))
      (j := 0) (by omega) (show (0:ℝ) ∈ Icc 0 L from ⟨le_rfl,hL.le⟩)
    exact h.trans hψ1
  have h0R : |ψ 0| ≤ R := by
    have h := abs_le_ckNorm hψ3.1 (j := 0) (by omega)
      (show (0:ℝ) ∈ Icc 0 L from ⟨le_rfl,hL.le⟩)
    exact h.trans ((le_add_of_nonneg_right (YClass.wSemi_nonneg (m := 3))).trans
      (hψM3.trans (thirdRadius_bounds hα hM3).2))
  have h0K : |ψ 0| ≤ K := by
    have hA := Inv216.cA2_ge_four hα.1
    have hk : cE*M ≤ K := by dsimp only [K,Inv216.ballRadius]; nlinarith
    exact h0.trans hk
  have hne : (thirdTraceBall (α-1/2) δ K R (ψ 0)).Nonempty :=
    ⟨fun _ => ψ 0,thirdTraceBall_const h0K h0R⟩
  obtain ⟨F,hfix⟩ := thirdTraceBall_fixedPoint hδ hδ1 (by linarith [hα.1])
    (by linarith [hα.2]) (zero_le_one.trans hR) hne T (fun F G =>
      (hctr (low F) (low G)).1.trans (hctr (low F) (low G)).2)
  refine ⟨hδ,F.1,Sigma (low F),?_,(hSigma (low F)).1,hfix,?_⟩
  · simpa only [hψ0] using F.2
  · intro G Y hG hY hGfix
    have hG' : G ∈ traceBall (α-1/2) δ K (ψ 0) := by
      simpa only [hψ0] using hG
    exact gtCtCore_fixedPoint_unique hΛ hα hL hL1 hψ hψM hδ hstar hdom
      hG' (low F).2 hY (hSigma (low F)).1 hGfix hfix

end CriticalCollapse.B03265
