module

public import CriticalCollapse.Proofs.CondRR_64_B2.FourthJet
public import CriticalCollapse.Proofs.EpsChainB.FirstStripSmoothCorrectedChart
public import CriticalCollapse.Proofs.RrChainB.ChartInverse

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull EpsChainB RrChainB RrChainC

set_option autoImplicit false

/-- The pure outgoing identities on a side, using its own derivative
domains and the inverse defined on the full label interval. -/
theorem rr64B2_sideJets {B : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {H : ℝ → ℝ} {Λ z e a b : ℝ}
    (hza : z ≤ a) (hab : a < b) (hbe : b ≤ e)
    (hH : ContDiffOn ℝ 1 H (Icc z e)) (hSide : ContDiffOn ℝ 3 H (Icc a b))
    (hMap : MapsTo Prod.snd B (Icc a b)) (hSol : IsDoubleNullSolution 3 Λ B Ω r φ) :
    let I := Icc a b
    let χ := renormalizedV H e
    let inv := Function.invFunOn χ (Icc z e)
    let F := fun p : ℝ × ℝ => (p.1,χ p.2)
    let D := F '' B
    let w := fun q : ℝ × ℝ => (q.1,inv q.2)
    let L := fun p => Real.log (Ω p)-H p.2
    let LHat := fun q => Real.log (Ω (w q)*Real.exp (-H (inv q.2)))
    let rHat := r ∘ w
    let φHat := φ ∘ w
    ContDiffOn ℝ 3 LHat D ∧ ContDiffOn ℝ 4 rHat D ∧ ContDiffOn ℝ 3 φHat D ∧
    UniqueDiffOn ℝ D ∧
    ∀ p ∈ B,
      let g := Real.exp (-H p.2)
      let h₁ := derivWithin H I p.2
      let h₂ := iteratedDerivWithin 2 H I p.2
      let h₃ := iteratedDerivWithin 3 H I p.2
      let V := partialV B
      let Vhat := partialV D
      let third := fun f => g^3*(V (V (V f)) p-3*h₁*V (V f) p+(2*h₁^2-h₂)*V f p)
      Vhat (Vhat LHat) (F p) = g^2*(V (V L) p-h₁*V L p) ∧
      Vhat (Vhat (Vhat rHat)) (F p) = third r ∧
      Vhat (Vhat (Vhat φHat)) (F p) = third φ ∧
      Vhat (Vhat (Vhat LHat)) (F p) = third L ∧
      Vhat (Vhat (Vhat (Vhat rHat))) (F p) =
        g^4*(V (V (V (V r))) p-6*h₁*V (V (V r)) p+
          (11*h₁^2-4*h₂)*V (V r) p+(-6*h₁^3+7*h₁*h₂-h₃)*V r p) := by
  intro I χ inv F D w L LHat rHat φHat
  have hSub : I ⊆ Icc z e := Icc_subset_Icc hza hbe
  have hze := hza.trans_lt (hab.trans_le hbe)
  have hGlobal := rrF1ChDef_diffeomorphism hze 1 hH
  have hNt : I.Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  obtain ⟨hChi,hJac⟩ := firstStrip_correctedChart_sideDiffeo hH.continuousOn
    hSub ordConnected_Icc hNt hSide
  have hInv : EqOn inv (Function.invFunOn χ I) (χ '' I) := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hGlobal.leftInvOn (hSub hy)).trans (hChi.leftInvOn hy).symm
  let C : IsNullReparam 4 id id χ inv univ univ I (χ '' I) B D := {
    hf := {
      ordConnected := ordConnected_univ
      ordConnected' := ordConnected_univ
      nontrivial := nontrivial_univ
      mapsTo := fun _ _ => mem_univ _
      mapsTo_inv := fun _ _ => mem_univ _
      leftInvOn := fun _ _ => rfl
      rightInvOn := fun _ _ => rfl
      contDiffOn := contDiffOn_id
      contDiffOn_inv := contDiffOn_id
      strictMonoOn := strictMono_id.strictMonoOn _ }
    hg := { hChi with
      mapsTo_inv := fun y hy => hInv hy ▸ hChi.mapsTo_inv hy
      leftInvOn := fun y hy => hGlobal.leftInvOn (hSub hy)
      rightInvOn := fun y hy => by rw [hInv hy]; exact hChi.rightInvOn hy
      contDiffOn_inv := hChi.contDiffOn_inv.congr hInv }
    sub := fun _ hp => ⟨mem_univ _,hMap hp⟩
    image := rfl }
  let ΩHat := fun q => Ω (w q)*Real.exp (-H (inv q.2))
  have hi (p : ℝ × ℝ) (hp : p ∈ B) : inv (F p).2 = p.2 :=
    C.hg.leftInvOn (hMap hp)
  have hw (p : ℝ × ℝ) (hp : p ∈ B) : w (F p) = p := Prod.ext rfl (hi p hp)
  have hR (p : ℝ × ℝ) (hp : p ∈ B) : rHat (F p) = r p := congrArg r (hw p hp)
  have hΦ (p : ℝ × ℝ) (hp : p ∈ B) : φHat (F p) = φ p := congrArg φ (hw p hp)
  have hΩ (p : ℝ × ℝ) (hp : p ∈ B) : ΩHat (F p) = Ω p*Real.exp (-H p.2) := by
    dsimp only [ΩHat]
    rw [hw p hp,hi p hp]
  have hLC (p : ℝ × ℝ) (hp : p ∈ B) : LHat (F p) = L p := by
    change Real.log (ΩHat (F p)) = Real.log (Ω p)-H p.2
    rw [hΩ p hp]
    exact (rrF1ChDef_lapse (P := 1) (H := H p.2) (hSol.2.2.2.2.2.1 p hp)).1
  have hCorrected : IsDoubleNullSolution 3 Λ D ΩHat rHat φHat := by
    apply (isDoubleNullSolution_reparam_iff (k := 3) C hR hΦ ?_).mpr hSol
    intro p hp
    change ΩHat (F p) = Ω p / (derivWithin id univ p.1 * derivWithin χ I p.2)
    rw [hΩ p hp,hJac _ (hMap hp),derivWithin_univ,deriv_id,one_mul,Real.exp_neg,div_eq_mul_inv]
  have hLc : ContDiffOn ℝ 3 L B :=
    (hSol.2.2.1.log (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')).sub
      (hSide.comp contDiffOn_snd hMap)
  have hRc : ContDiffOn ℝ 3 r B := hSol.2.2.2.1.of_le (by norm_num)
  have hH₂ : ContDiffOn ℝ 2 H I := hSide.of_le (by norm_num)
  refine ⟨hCorrected.2.2.1.log (fun p hp => (hCorrected.2.2.2.2.2.1 p hp).ne'),
    hCorrected.2.2.2.1,hCorrected.2.2.2.2.1,hCorrected.2.1,?_⟩
  intro p hp g h₁ h₂ h₃ V Vhat third
  have hLJ := rr64b2Seam_correctedOutgoingJets C hSol.2.1 hH₂ hJac hLc hLC hp
  have hRJ := rr64b2Seam_correctedOutgoingJets C hSol.2.1 hH₂ hJac hRc hR hp
  have hΦJ := rr64b2Seam_correctedOutgoingJets C hSol.2.1 hH₂ hJac hSol.2.2.2.2.1 hΦ hp
  have hFourth := rr64B2_fourthOutgoingJet_of_third C hSol.2.1 hSide hJac hRc
    (rr64B2_radiusThirdOutgoingRegularity hSol) hR hp
  refine ⟨hLJ.2.1, ?_, ?_, ?_, hFourth⟩
  · simpa only [third,h₂,iteratedDerivWithin_succ,iteratedDerivWithin_zero] using hRJ.2.2
  · simpa only [third,h₂,iteratedDerivWithin_succ,iteratedDerivWithin_zero] using hΦJ.2.2
  · simpa only [third,h₂,iteratedDerivWithin_succ,iteratedDerivWithin_zero] using hLJ.2.2

end CriticalCollapse.Cond
