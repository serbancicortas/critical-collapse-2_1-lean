module

public import CriticalCollapse.Proofs.Core239.VcZero
public import CriticalCollapse.Proofs.Core239.Translation
public import CriticalCollapse.Proofs.Core239.IntervalTranslation

@[expose] public section
namespace CriticalCollapse.Core239
open Set YClass GtCt14 Loc4 Abel GtCore148 ReadyD179 Inv216 Flat CentreExt SmallSet2.Unique
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-VC, all existence clauses:
at an arbitrary centre vertex, a pinned continuation attains the cone
data, agrees on the entire old closed triangle, is a frozen C²
double-null solution, and has finite Z₂ and scalar X-alpha regularity.
The C²,β trace class is written in the normalized coordinate x=v-t₀;
intervalData_of_shift proves its native within-domain interpretation.
Unrestricted uniqueness is a separate remaining clause of the node. -/
theorem ctxVc_existence {Λ α t₀ η L M : ℝ} {F ψ : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1) (hη : 0 < η)
    (hF : MemC2Holder (α - 1 / 2) η (fun t => F (t₀ + t)))
    (hX : X ∈ classUJ Λ F t₀ η) (hψ : MemY α L ψ) (hψM : yNorm α L ψ ≤ M)
    (hcone : ∀ v ∈ Icc t₀ (t₀ + η),
      X.2.2 ((v - t₀) / 2, (t₀ + v) / 2) = ψ (C3xCont212.coneRadius t₀ X v))
    (hgap : C3xCont212.coneRadius t₀ X (t₀ + η) < L)
    (hsmall : η ≤ vcEtaBar Λ α (kappa2 t₀ η F + 1)) :
    ∃ (ε : ℝ) (G : ℝ → ℝ) (Y : Triple), 0 < ε ∧
      ε = vcEpsilon Λ α (kappa2 t₀ η F)
        (holderSemi (α - 1 / 2) η (iteratedDerivWithin 2 (fun t => F (t₀ + t)) (Icc 0 η)))
        M (L - C3xCont212.coneRadius t₀ X (t₀ + η)) hα (le_max_left _ _) (sub_pos.mpr hgap) ∧
      MemC2Holder (α - 1 / 2) (η + ε) (fun t => G (t₀ + t)) ∧
      EqOn G F (Icc t₀ (t₀ + η)) ∧ Y ∈ classUJ Λ G t₀ (η + ε) ∧
      (EqOn Y.1 X.1 (deltaJ t₀ η) ∧ EqOn Y.2.1 X.2.1 (deltaJ t₀ η) ∧
        EqOn Y.2.2 X.2.2 (deltaJ t₀ η)) ∧
      (∀ v ∈ Icc t₀ (t₀ + (η + ε)),
        Y.2.2 ((v - t₀) / 2, (t₀ + v) / 2) = ψ (C3xCont212.coneRadius t₀ Y v)) ∧
      IsDoubleNullSolution 2 Λ (centreTriangle t₀ (t₀ + (η + ε)))
        (fun q => Real.exp (toNullField Y.2.1 q)) (toNullField Y.1) (toNullField Y.2.2) ∧
      zTwo α (deltaJ t₀ (η + ε)) Y < ⊤ ∧
      ContDiffOn ℝ 2 Y.2.2 (deltaJ t₀ (η + ε)) ∧
      BddAbove (fieldCkSet 2 (deltaJ t₀ (η + ε)) Y.2.2) ∧
      BddAbove (fieldHolderSet 2 (α - 1 / 2) (deltaJ t₀ (η + ε)) Y.2.2) ∧
      BddAbove (fieldWeightedSet 2 α (deltaJ t₀ (η + ε)) Y.2.2) := by
  let F₀ := fun t => F (t₀ + t)
  let X₀ := shiftTriple t₀ X
  have hX₀ : X₀ ∈ classUJ Λ F₀ 0 η := by
    simpa only [sub_self] using classUJ_shift (s := t₀) hη hX
  have hk : kappa2 0 η F₀ = kappa2 t₀ η F := by
    unfold kappa2
    rw [fC2Norm_shift]
  have hpoint (x : ℝ) : timeShift t₀ (x / 2, x / 2) =
      ((t₀ + x - t₀) / 2, (t₀ + (t₀ + x)) / 2) := by
    ext <;> dsimp [timeShift] <;> ring
  have hcone₀ : ∀ v ∈ Icc 0 η, X₀.2.2 (v / 2, v / 2) = ψ (centreConeRadius X₀ v) := by
    intro x hx
    change X.2.2 (timeShift t₀ (x / 2, x / 2)) = ψ (X.1 (timeShift t₀ (x / 2, x / 2)))
    rw [hpoint]
    exact hcone (t₀ + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hr : centreConeRadius X₀ η = C3xCont212.coneRadius t₀ X (t₀ + η) := by
    change X.1 (timeShift t₀ (η / 2, η / 2)) = _
    rw [hpoint]
    rfl
  obtain ⟨ε, G₀, Y₀, hε, heps, hG₀, hpin₀, hG₀K, hY₀, heq₀, hconeY₀, _, _, _⟩ :=
    ctxVc_pinnedContinuation_zero hΛ hα hη hF hX₀ hψ hψM hcone₀
      (by rwa [hr]) (by rwa [hk])
  have heps' : ε = vcEpsilon Λ α (kappa2 t₀ η F)
      (holderSemi (α - 1 / 2) η (iteratedDerivWithin 2 (fun t => F (t₀ + t)) (Icc 0 η)))
      M (L - C3xCont212.coneRadius t₀ X (t₀ + η)) hα (le_max_left _ _) (sub_pos.mpr hgap) := by
    simpa only [kappa2, fC2Norm_shift, hr] using! heps
  let G := fun t => G₀ (-t₀ + t)
  let Y := shiftTriple (-t₀) Y₀
  have hY : Y ∈ classUJ Λ G t₀ (η + ε) := by
    simpa only [zero_sub, neg_neg] using classUJ_shift (s := -t₀) (by linarith : 0 < η + ε) hY₀
  have hGid : (fun t => G (t₀ + t)) = G₀ := by
    ext t
    simp [G]
  have hG : MemC2Holder (α - 1 / 2) (η + ε) (fun t => G (t₀ + t)) := by rwa [hGid]
  have hpin : EqOn G F (Icc t₀ (t₀ + η)) := by
    intro t ht
    have hx : -t₀ + t ∈ Icc (0 : ℝ) η := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hh := hpin₀ hx
    simpa only [F₀, G, add_neg_cancel_left] using hh
  have hback (p : ℝ × ℝ) (hp : p ∈ deltaJ t₀ η) : timeShift (-t₀) p ∈ deltaJ 0 η := by
    have hm := timeShift_maps 0 (-t₀) η
    have hm' : MapsTo (timeShift (-t₀)) (deltaJ t₀ η) (deltaJ 0 η) := by
      simpa only [zero_sub, neg_neg] using hm
    exact hm' hp
  have heq : EqOn Y.1 X.1 (deltaJ t₀ η) ∧ EqOn Y.2.1 X.2.1 (deltaJ t₀ η) ∧
      EqOn Y.2.2 X.2.2 (deltaJ t₀ η) := by
    refine ⟨?_, ?_, ?_⟩ <;> intro p hp
    · simpa [Y, X₀, shiftTriple, shiftField, timeShift] using heq₀.1 (hback p hp)
    · simpa [Y, X₀, shiftTriple, shiftField, timeShift] using heq₀.2.1 (hback p hp)
    · simpa [Y, X₀, shiftTriple, shiftField, timeShift] using heq₀.2.2 (hback p hp)
  have hconeY : ∀ v ∈ Icc t₀ (t₀ + (η + ε)),
      Y.2.2 ((v - t₀) / 2, (t₀ + v) / 2) = ψ (C3xCont212.coneRadius t₀ Y v) := by
    intro v hv
    have hp : timeShift (-t₀) ((v - t₀) / 2, (t₀ + v) / 2) = ((v - t₀) / 2, (v - t₀) / 2) := by
      apply Prod.ext
      · rfl
      · dsimp [timeShift]
        ring
    change Y₀.2.2 (timeShift (-t₀) ((v - t₀) / 2, (t₀ + v) / 2)) =
      ψ (Y₀.1 (timeShift (-t₀) ((v - t₀) / 2, (t₀ + v) / 2)))
    rw [hp]
    exact hconeY₀ (v - t₀) ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hGD := intervalData_of_shift hG
  have hFH : ZClass.holderSemi1 (α - 1 / 2) (Icc t₀ (t₀ + (η + ε)))
      (iteratedDerivWithin 2 G (Icc t₀ (t₀ + (η + ε)))) < ⊤ := hGD.2.1.trans_lt ENNReal.ofReal_lt_top
  have hGK : fC2Norm t₀ (η + ε) G ≤ kappa2 t₀ η F + 1 := by
    apply hGD.2.2.trans
    rw [hGid]
    simpa only [kappa2, fC2Norm_shift] using! hG₀K
  have hebar : ε ≤ vcEtaBar Λ α (kappa2 t₀ η F + 1) := by
    rw [heps']
    exact (ctxVc_epsilonProperties Λ α (kappa2 t₀ η F)
      (holderSemi (α - 1 / 2) η (iteratedDerivWithin 2 F₀ (Icc 0 η)))
      M (L - C3xCont212.coneRadius t₀ X (t₀ + η)) hα (le_max_left _ _) (sub_pos.mpr hgap)).2.1
  have hK : 1 ≤ kappa2 t₀ η F + 1 := by
    have hbase : 1 ≤ kappa2 t₀ η F := le_max_left _ _
    linarith
  have hw := ctxVc_widthBounds hα hK (by linarith : 0 ≤ η + ε)
    (by linarith : η + ε ≤ 2 * vcEtaBar Λ α (kappa2 t₀ η F + 1))
  have hz := C3xH2_198.c3xH2_solutionBound hΛ hα.1 hα.2 (by linarith : 0 < η + ε)
    hGD.1 hFH hK hGK (le_refl (etaJ t₀ (η + ε) α 2 G)) hw.2.1 hY
  have hclasses := C3xH2_198.c3xH2_classes hΛ hα.1 hα.2 (by linarith : 0 < η + ε)
    hGD.1 hFH hK hGK (le_refl (etaJ t₀ (η + ε) α 2 G)) hw.2.1 hY
  exact ⟨ε, G, Y, hε, heps', hG, hpin, hY, heq, hconeY,
    classUJ_isDoubleNullSolution hΛ (by linarith) hY,
    hz.trans_lt ENNReal.ofReal_lt_top, hclasses.2.2⟩

end CriticalCollapse.Core239
