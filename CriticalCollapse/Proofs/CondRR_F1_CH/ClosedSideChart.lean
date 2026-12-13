module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripSmoothCorrectedChart
public import CriticalCollapse.Proofs.RrChainB.ChartInverse
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.Gt36.BondiFields
public import CriticalCollapse.Proofs.RrChainC.Bondi

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull EpsChainB RrChainB RrChainC Gt36

/-- Within-domain partials transform for any pullback pair. If a
field is nondifferentiable at a point, it is nondifferentiable at
the corresponding point in both charts. -/
private theorem sidePartials
    {χ inv : ℝ → ℝ} {J K : Set ℝ} {B D : Set (ℝ × ℝ)}
    (hChange : IsNullReparam 4 id id χ inv univ univ J K B D)
    (hB : UniqueDiffOn ℝ B) {f fHat : ℝ × ℝ → ℝ}
    (hField : ∀ q ∈ B, fHat (q.1, χ q.2) = f q)
    {q : ℝ × ℝ} (hq : q ∈ B) :
    partialU D fHat (q.1, χ q.2) = partialU B f q ∧
    partialV D fHat (q.1, χ q.2) = derivWithin inv K (χ q.2) * partialV B f q := by
  obtain ⟨hp, hInv⟩ := hChange.mem_image hq
  have hD := hChange.uniqueDiffOn_image (by norm_num) hB
  have hPull : EqOn fHat (fun p => f (p.1, inv p.2)) D := by
    intro p hp
    obtain ⟨hPre, hImage, _, _⟩ := hChange.mem hp
    change (p.1, χ (inv p.2)) = p at hImage
    have hEq := hField (p.1, inv p.2) hPre
    change fHat (p.1, χ (inv p.2)) = f (p.1, inv p.2) at hEq
    rwa [hImage] at hEq
  by_cases hd : DifferentiableWithinAt ℝ f B q
  · change (q.1, inv (χ q.2)) = q at hInv
    have hd' : DifferentiableWithinAt ℝ f B (q.1, inv (χ q.2)) := hInv.symm ▸ hd
    have hCalc := ((partials_of_reparam (k := 3) hChange (by norm_num) hD hp).1 hd').2
    have hp' : (q.1, χ q.2) ∈ D := hp
    rw [partialU_congr hPull hp', partialV_congr hPull hp']
    simpa only [id_eq, hInv, derivWithin_univ, deriv_id, one_mul] using hCalc
  · have hdHat : ¬ DifferentiableWithinAt ℝ fHat D (q.1, χ q.2) := by
      intro hh
      apply hd
      have hBack := ((partials_of_reparam (k := 3) hChange.symm (by norm_num) hB hq).1 hh).1
      exact hBack.congr (fun p hp => (hField p hp).symm) (hField q hq).symm
    simp only [partialU, partialV, fderivWithin_zero_of_not_differentiableWithinAt hd,
      fderivWithin_zero_of_not_differentiableWithinAt hdHat, zero_apply,
      mul_zero, and_self]

/-- T1 and T5 on a smooth closed side, using the inverse on the whole
outgoing interval in the transformed fields. The side derivatives use
the smooth restriction of that same chart. -/
theorem rrF1Ch_closedSideSolutionAndBondi
    {z Vend Λ : ℝ} {J : Set ℝ} {B : Set (ℝ × ℝ)}
    {H : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hz : z < Vend) (hH : ContinuousOn H (Icc z Vend)) (hJ : J ⊆ Icc z Vend)
    (hOrd : J.OrdConnected) (hNt : J.Nontrivial) (hSmooth : ContDiffOn ℝ 3 H J)
    (hMap : MapsTo Prod.snd B J)
    (hSol : IsDoubleNullSolution 3 Λ B Ω r φ) :
    let χ := renormalizedV H Vend
    let F := fun q : ℝ × ℝ => (q.1, χ q.2)
    let D := F '' B
    let inv := Function.invFunOn χ (Icc z Vend)
    let w := fun q : ℝ × ℝ => (q.1, inv q.2)
    let rHat := r ∘ w
    let φHat := φ ∘ w
    let ΩHat := fun q => Ω (w q) * Real.exp (-H (inv q.2))
    IsDoubleNullSolution 3 Λ D ΩHat rHat φHat ∧
      ∀ q ∈ B, ∀ k : ℕ,
        let radial := radialOperator B r
        let radialHat := radialOperator D rHat
        (radialHat^[k] (bondiGamma D ΩHat rHat)) (F q) =
          (radial^[k] (bondiGamma B Ω r)) q ∧
        (radialHat^[k] (bondiGammabar D rHat)) (F q) =
          (radial^[k] (bondiGammabar B r)) q ∧
        (radialHat^[k] φHat) (F q) = (radial^[k] φ) q ∧
        (radialHat^[k] (partialU D φHat)) (F q) = (radial^[k] (partialU B φ)) q := by
  intro χ F D inv w rHat φHat ΩHat
  obtain ⟨hg, hJac⟩ := firstStrip_correctedChart_sideDiffeo hH hJ hOrd hNt hSmooth
  have hGlobal := rrF1ChDef_diffeomorphism hz 0 (contDiffOn_zero.mpr hH)
  let invJ := Function.invFunOn χ J
  have hChange : IsNullReparam 4 id id χ invJ univ univ J (χ '' J) B D :=
    ⟨{
      ordConnected := ordConnected_univ
      ordConnected' := ordConnected_univ
      nontrivial := nontrivial_univ
      mapsTo := fun _ _ => mem_univ _
      mapsTo_inv := fun _ _ => mem_univ _
      leftInvOn := fun _ _ => rfl
      rightInvOn := fun _ _ => rfl
      contDiffOn := contDiffOn_id
      contDiffOn_inv := contDiffOn_id
      strictMonoOn := strictMono_id.strictMonoOn _ },
      hg, fun _ hq => ⟨mem_univ _, hMap hq⟩, rfl⟩
  have hInv (q : ℝ × ℝ) (hq : q ∈ B) : inv (χ q.2) = q.2 :=
    hGlobal.leftInvOn (hJ (hMap hq))
  have hw (q : ℝ × ℝ) (hq : q ∈ B) : w (F q) = q := Prod.ext rfl (hInv q hq)
  have hrHat (q : ℝ × ℝ) (hq : q ∈ B) : rHat (F q) = r q := congrArg r (hw q hq)
  have hφHat (q : ℝ × ℝ) (hq : q ∈ B) : φHat (F q) = φ q := congrArg φ (hw q hq)
  have hΩHat (q : ℝ × ℝ) (hq : q ∈ B) :
      ΩHat (F q) = Ω q * Real.exp (-H q.2) := by
    change Ω (w (F q)) * Real.exp (-H (inv (χ q.2))) = _
    rw [hw q hq, hInv q hq]
  refine ⟨?_, ?_⟩
  · apply isDoubleNullSolution_of_reparam hChange hrHat hφHat _ hSol
    intro q hq
    change ΩHat (q.1, χ q.2) = _
    rw [show ΩHat (q.1, χ q.2) = _ from hΩHat q hq, hJac _ (hMap hq),
      derivWithin_univ, deriv_id, one_mul, Real.exp_neg, div_eq_mul_inv]
  · have hInvJac (q : ℝ × ℝ) (hq : q ∈ B) :
        derivWithin invJ (χ '' J) (χ q.2) = Real.exp (-H q.2) := by
      rw [hg.derivWithin_inv_eq (by norm_num) (hg.mapsTo (hMap hq)),
        hg.leftInvOn (hMap hq), hJac _ (hMap hq), Real.exp_neg]
    have hPartial {f fHat : ℝ × ℝ → ℝ} (hField : ∀ q ∈ B, fHat (F q) = f q)
        (q : ℝ × ℝ) (hq : q ∈ B) :
        partialU D fHat (F q) = partialU B f q ∧
        partialV D fHat (F q) = Real.exp (-H q.2) * partialV B f q := by
      have hEq := sidePartials hChange hSol.2.1 hField hq
      rw [hInvJac q hq] at hEq
      exact hEq
    have hΓ (q : ℝ × ℝ) (hq : q ∈ B) :
        bondiGamma D ΩHat rHat (F q) = bondiGamma B Ω r q := by
      unfold bondiGamma
      rw [hΩHat q hq, (hPartial hrHat q hq).2, mul_comm (Ω q)]
      exact (rrF1Ch_bondiQuotients (ru := partialU B r q) (Real.exp_ne_zero _)).1
    have hΓb (q : ℝ × ℝ) (hq : q ∈ B) :
        bondiGammabar D rHat (F q) = bondiGammabar B r q :=
      congrArg (-2 * ·) (hPartial hrHat q hq).1
    have hIter {f fHat : ℝ × ℝ → ℝ} (hField : ∀ q ∈ B, fHat (F q) = f q) (k : ℕ) :
        ∀ q ∈ B, ((radialOperator D rHat)^[k] fHat) (F q) =
          ((radialOperator B r)^[k] f) q := by
      induction k with
      | zero => exact hField
      | succ k ih =>
        intro q hq
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change (partialV D rHat (F q))⁻¹ *
            partialV D ((radialOperator D rHat)^[k] fHat) (F q) =
          (partialV B r q)⁻¹ * partialV B ((radialOperator B r)^[k] f) q
        rw [(hPartial hrHat q hq).2, (hPartial ih q hq).2]
        simp [mul_inv_rev, Real.exp_ne_zero, mul_assoc]
    intro q hq k
    exact ⟨hIter hΓ k q hq, hIter hΓb k q hq, hIter hφHat k q hq,
      hIter (fun p hp => (hPartial hφHat p hp).1) k q hq⟩

end CriticalCollapse.Cond
