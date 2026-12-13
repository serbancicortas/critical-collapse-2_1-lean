module

public import CriticalCollapse.Proofs.Upg277.CentreMainBound
public import CriticalCollapse.Proofs.Upg277.ConeInverseBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4 Loc4b YClass ZClass GtCore148 Core239 Rho260
open GtCt14 Rho254 ReadyD179 C3xCont212
open _root_.CriticalCollapse.Inv

/-- Graph node C3-UPG(iv), actual MAIN cone low chart
(603–604,619–622):
the low-order MAIN invariance theorem fixes all slope and C3 caps
of H=2r on the actual MAIN cone independently of the Y3 norm.
This supplies the low inputs of the first inverse gauge estimate. -/
theorem c3Upg_centreCone_low {Λ α M ρ : ℝ} {d F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hρ : 0 < ρ)
    (hd : MemY3 α ρ d) (hNorm : yNorm α ρ d ≤ M)
    (hF : F ∈ traceBall (α-1/2) (rhoC3Delta Λ α M ρ) (Inv216.ballRadius α (cE*M)) (d 0))
    (hX : X ∈ classUJ Λ F 0 (rhoC3Delta Λ α M ρ)) :
    let δ := rhoC3Delta Λ α M ρ
    let H := fun v => 2*X.1 (v/2,v/2)
    let B := 2*bigM2 Λ (Inv216.ballRadius α (cE*M))
    H 0=0 ∧ ∀ v ∈ Icc 0 δ,
      15/16 ≤ derivWithin H (Icc 0 δ) v ∧ derivWithin H (Icc 0 δ) v ≤ 17/16 ∧
      |iteratedDerivWithin 2 H (Icc 0 δ) v| ≤ 1 ∧
      |iteratedDerivWithin 3 H (Icc 0 δ) v| ≤ B := by
  dsimp only
  let δ := rhoC3Delta Λ α M ρ
  have hM : 0 ≤ M := yNorm_nonneg.trans hNorm
  have hδ : 0 < δ := (rhoC3_constants_pos (Λ := Λ) hα hM hρ).2.2.1
  obtain ⟨hL,hL1,hψ,_,hψM,_,_,hψ0,_,hcap⟩ :=
    c3CtMainRhoExtension_data hα hρ hd hNorm (le_rfl : y3Norm α ρ d ≤ y3Norm α ρ d)
  have hstar : δ ≤ deltaStar Λ α (cE*M) :=
    (min_le_left _ _).trans (by unfold rhoC3Delta0; exact min_le_left _ _)
  have hmin := hstar.trans (deltaStar_le_invariance Λ α (cE*M))
  have hdom : 17/32*δ ≤ 2*rhoHat ρ := hcap δ (min_le_right _ _)
  have hh := (Inv216.gtCtMainInvariance hΛ hα hL hL1 hψ hψM hδ hmin hdom hF.1
    (hF.2.1.trans hψ0.symm) hF.2.2).2 X hX
  obtain ⟨_,hzero,h1,h2,h3,_,_⟩ := hh.1
  refine ⟨by change 2*centreConeRadius X 0=0; rw [hzero]; ring,?_⟩
  intro v hv
  have he1 : derivWithin (fun v => 2*X.1 (v/2,v/2)) (Icc 0 δ) v =
      2*derivWithin (centreConeRadius X) (Icc 0 δ) v := by
    simpa only [iteratedDerivWithin_one,centreConeRadius] using
      iteratedDerivWithin_const_mul_field 2 (centreConeRadius X) (n := 1) (s := Icc 0 δ) (x := v)
  have he2 := iteratedDerivWithin_const_mul_field 2 (centreConeRadius X) (n := 2) (s := Icc 0 δ) (x := v)
  have he3 := iteratedDerivWithin_const_mul_field 2 (centreConeRadius X) (n := 3) (s := Icc 0 δ) (x := v)
  rw [he1,show (fun v => 2*X.1 (v/2,v/2))=(fun v => 2*centreConeRadius X v) from rfl,he2,he3]
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact ⟨by linarith [(h1 v hv).1],by linarith [(h1 v hv).2],by linarith [h2 v hv],
    mul_le_mul_of_nonneg_left (h3 v hv) (by norm_num)⟩

end CriticalCollapse.Upg277
