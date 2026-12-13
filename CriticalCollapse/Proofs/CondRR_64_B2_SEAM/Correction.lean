module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripSmoothCorrectedChart
public import CriticalCollapse.Proofs.RrChainB.ChartInverse

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull EpsChainB RrChainB

set_option autoImplicit false

/-- Restrict the integral gauge to one smooth side, retaining the
inverse defined on the whole strip interval. -/
theorem rr64b2Seam_sideDiffeomorphism {H : ℝ → ℝ} {z e a b : ℝ}
    (hza : z ≤ a) (hab : a < b) (hbe : b ≤ e)
    (hH : ContDiffOn ℝ 1 H (Icc z e)) (hHside : ContDiffOn ℝ 3 H (Icc a b)) :
    let F := renormalizedV H e
    let Fi := Function.invFunOn F (Icc z e)
    IsIncrDiffeoOn 4 F Fi (Icc a b) (F '' Icc a b) ∧
      ∀ y ∈ Icc a b, derivWithin F (Icc a b) y = Real.exp (H y) := by
  intro F Fi
  have hSub := Icc_subset_Icc hza hbe
  have hze := hza.trans_lt (hab.trans_le hbe)
  have hGlobal := rrF1ChDef_diffeomorphism hze 1 hH
  obtain ⟨hSide,hJac⟩ :=
    firstStrip_correctedChart_sideDiffeo hH.continuousOn hSub ordConnected_Icc
      (show (Icc a b).Nontrivial from ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩)
      hHside
  have hFi : EqOn Fi (Function.invFunOn F (Icc a b)) (F '' Icc a b) := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hGlobal.leftInvOn (hSub hy)).trans (hSide.leftInvOn hy).symm
  refine ⟨{ hSide with
    mapsTo_inv := fun y hy => hFi hy ▸ hSide.mapsTo_inv hy
    leftInvOn := fun y hy => hGlobal.leftInvOn (hSub hy)
    rightInvOn := fun y hy => by rw [hFi hy]; exact hSide.rightInvOn hy
    contDiffOn_inv := hSide.contDiffOn_inv.congr hFi },hJac⟩

/-- The normalized fields on a smooth side use the exact inverse
Jacobian of the integral gauge. -/
theorem rr64b2Seam_correctedSide
    {H : ℝ → ℝ} {z e a b Λ : ℝ} {B : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hza : z ≤ a) (hab : a < b) (hbe : b ≤ e)
    (hH : ContDiffOn ℝ 1 H (Icc z e)) (hHside : ContDiffOn ℝ 3 H (Icc a b))
    (hMap : MapsTo Prod.snd B (Icc a b)) (hSol : IsDoubleNullSolution 3 Λ B Ω r φ) :
    let F := renormalizedV H e
    let Fi := Function.invFunOn F (Icc z e)
    let P := fun p : ℝ × ℝ => (p.1,F p.2)
    let D := P '' B
    let w := fun q : ℝ × ℝ => (q.1,Fi q.2)
    let ΩHat := fun q => Ω (w q)*Real.exp (-H (Fi q.2))
    let rHat := r ∘ w
    let φHat := φ ∘ w
    IsNullReparam 4 id id F Fi univ univ (Icc a b) (F '' Icc a b) B D ∧
    IsDoubleNullSolution 3 Λ D ΩHat rHat φHat ∧
    (∀ y ∈ Icc a b, derivWithin F (Icc a b) y = Real.exp (H y)) ∧
    ∀ p ∈ B, rHat (P p) = r p ∧ φHat (P p) = φ p ∧
      ΩHat (P p) = derivWithin Fi (F '' Icc a b) (F p.2)*Ω p ∧
      Real.log (ΩHat (P p)) = Real.log (Ω p)-H p.2 := by
  intro F Fi P D w ΩHat rHat φHat
  obtain ⟨hF,hJac⟩ := rr64b2Seam_sideDiffeomorphism hza hab hbe hH hHside
  let C : IsNullReparam 4 id id F Fi univ univ (Icc a b) (F '' Icc a b) B D := {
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
    hg := hF
    sub := fun _ hp => ⟨mem_univ _,hMap hp⟩
    image := rfl }
  have hw (p : ℝ × ℝ) (hp : p ∈ B) : w (P p) = p := Prod.ext rfl (hF.leftInvOn (hMap hp))
  have hJacF : ∀ y ∈ Icc a b, derivWithin F (Icc a b) y = Real.exp (H y) := hJac
  have hO (p : ℝ × ℝ) (hp : p ∈ B) : ΩHat (P p) = Ω p*Real.exp (-H p.2) := by
    change Ω (w (P p))*Real.exp (-H (Fi (F p.2))) = _
    have hi : Fi (F p.2) = p.2 := hF.leftInvOn (hMap hp)
    rw [hw p hp,hi]
  have hr (p : ℝ × ℝ) (hp : p ∈ B) : rHat (P p) = r p := congrArg r (hw p hp)
  have hφ (p : ℝ × ℝ) (hp : p ∈ B) : φHat (P p) = φ p := congrArg φ (hw p hp)
  refine ⟨C,?_,hJac,?_⟩
  · apply (isDoubleNullSolution_reparam_iff (k := 3) C hr hφ ?_).mpr hSol
    intro p hp
    change ΩHat (P p) = Ω p / (derivWithin id univ p.1 * derivWithin F (Icc a b) p.2)
    rw [hO p hp,hJacF _ (hMap hp),derivWithin_univ,deriv_id,one_mul,Real.exp_neg,div_eq_mul_inv]
  · intro p hp
    have hInv := hF.derivWithin_inv_mul (by norm_num) (hMap hp)
    rw [hJac _ (hMap hp)] at hInv
    have hFactor : derivWithin Fi (F '' Icc a b) (F p.2) = Real.exp (-H p.2) := by
      rw [Real.exp_neg,← one_div]
      exact (eq_div_iff (Real.exp_ne_zero _)).2 hInv
    refine ⟨hr p hp,hφ p hp,?_,?_⟩
    · rw [hO p hp,hFactor,mul_comm]
    · rw [hO p hp]
      exact (rrF1ChDef_lapse (P := 1) (H := H p.2) (hSol.2.2.2.2.2.1 p hp)).1

end CriticalCollapse.Cond
