module

public import CriticalCollapse.Proofs.Bnc238.Identity

/-!
# BNC09-00#corrector: the corrector equation

`Z_h = DΦ₀_X Z_h + R_h + DΦ₀_X(0, 0, A[G_h]) − (0, 0, A[G_h]) + (0, 0, A[G_h])` on `Δ_{I₁}`,
from the identity of L.120 and the linearity of `DΦ₀_X`.
-/

@[expose] public section

namespace CriticalCollapse.Bnc238

open Set Loc4 Loc4b GtCt14 Abel SmallSet2.Unique

/-- Graph node BNC09-00#corrector: under the hypotheses of
`bnc0900Corrector_identity`, the corrector `Z_h = D_h − Y − (0, 0, A[G_h])` satisfies on
`Δ_{I₁}` the equation `Z_h = DΦ₀_X Z_h + R_h + DΦ₀_X(0, 0, A[G_h])`. -/
theorem bnc0900Corrector_ZhEquation {Λ : ℝ} (hΛ : Λ < 0) {M : ℝ}
    {t₀ δ : ℝ} (hδ : 0 < δ) (hδ14 : δ ≤ delta14 M) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    {X Y : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hY : ContDiffOn ℝ 3 Y.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ 2 Y.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ 2 Y.2.2 (deltaJ t₀ δ))
    (hYfix : EqOn Y.1 (bnc0900Psi Λ t₀ δ F X Y).1 (deltaJ t₀ δ) ∧
      EqOn Y.2.1 (bnc0900Psi Λ t₀ δ F X Y).2.1 (deltaJ t₀ δ) ∧
      EqOn Y.2.2 (bnc0900Psi Λ t₀ δ F X Y).2.2 (deltaJ t₀ δ))
    {h t₁ δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hsub : Icc t₁ (t₁ + δ₁) ⊆ Icc t₀ (t₀ + δ))
    (hsubh : ∀ x ∈ Icc t₁ (t₁ + δ₁), x + h ∈ Icc t₀ (t₀ + δ)) :
    EqOn (bnc0900Zh t₀ δ F h X Y).1
        (fun p => (linPhi0 Λ t₁ δ₁ X (bnc0900Zh t₀ δ F h X Y)).1 p +
          (bnc0900Rh Λ t₁ δ₁ h X).1 p +
          (linPhi0 Λ t₁ δ₁ X (fun _ => 0, fun _ => 0, centreA (bnc0900Gh t₀ δ F h))).1 p)
        (deltaJ t₁ δ₁) ∧
      EqOn (bnc0900Zh t₀ δ F h X Y).2.1
        (fun p => (linPhi0 Λ t₁ δ₁ X (bnc0900Zh t₀ δ F h X Y)).2.1 p +
          (bnc0900Rh Λ t₁ δ₁ h X).2.1 p +
          (linPhi0 Λ t₁ δ₁ X (fun _ => 0, fun _ => 0, centreA (bnc0900Gh t₀ δ F h))).2.1 p)
        (deltaJ t₁ δ₁) ∧
      EqOn (bnc0900Zh t₀ δ F h X Y).2.2
        (fun p => (linPhi0 Λ t₁ δ₁ X (bnc0900Zh t₀ δ F h X Y)).2.2 p +
          (bnc0900Rh Λ t₁ δ₁ h X).2.2 p +
          (linPhi0 Λ t₁ δ₁ X (fun _ => 0, fun _ => 0, centreA (bnc0900Gh t₀ δ F h))).2.2 p)
        (deltaJ t₁ δ₁) := by
  have hid := bnc0900Corrector_identity hΛ hδ hδ14 hF hMF hX hY hYfix hδ₁ hsub hsubh
  obtain ⟨hDsub, -⟩ := deltaJ_shift_subset hδ₁ hsub hsubh
  have hXh := classUJ_tripleShift hδ hX hδ₁ hsub hsubh
  have hX1 := classUJ_restrict hδ hX hδ₁ hsub
  obtain ⟨r1, w1, f1, -⟩ := id hX1
  obtain ⟨rh, wh, fh, -⟩ := id hXh
  have hRpos1 := (SmallSet2.Unique.ctxRepr_radiusFactor hδ₁ hX1).2.2
  have hG := bnc0900Gh_contDiffOn hδ hF hsub hsubh
  have hAG : ContDiffOn ℝ 2 (centreA (bnc0900Gh t₀ δ F h)) (deltaJ t₁ δ₁) :=
    (centreA_props hδ₁ hG).1
  have regW : ContDiffOn ℝ 3 (fun p => (bnc0900Dh h X).1 p - Y.1 p) (deltaJ t₁ δ₁) ∧
      ContDiffOn ℝ 2 (fun p => (bnc0900Dh h X).2.1 p - Y.2.1 p) (deltaJ t₁ δ₁) ∧
      ContDiffOn ℝ 2 (fun p => (bnc0900Dh h X).2.2 p - Y.2.2 p) (deltaJ t₁ δ₁) :=
    ⟨((rh.sub r1).div_const h).sub (hY.1.mono hDsub),
      ((wh.sub w1).div_const h).sub (hY.2.1.mono hDsub),
      ((fh.sub f1).div_const h).sub (hY.2.2.mono hDsub)⟩
  have regA : ContDiffOn ℝ 3 (fun _ : ℝ × ℝ => (0 : ℝ)) (deltaJ t₁ δ₁) ∧
      ContDiffOn ℝ 2 (fun _ : ℝ × ℝ => (0 : ℝ)) (deltaJ t₁ δ₁) ∧
      ContDiffOn ℝ 2 (centreA (bnc0900Gh t₀ δ F h)) (deltaJ t₁ δ₁) :=
    ⟨contDiffOn_const, contDiffOn_const, hAG⟩
  have lin := linPhi0_sub (Λ := Λ) hδ₁ ⟨r1, w1, f1⟩ hRpos1
    (Y := (fun p => (bnc0900Dh h X).1 p - Y.1 p, fun p => (bnc0900Dh h X).2.1 p - Y.2.1 p,
      fun p => (bnc0900Dh h X).2.2 p - Y.2.2 p))
    (Y' := (fun _ => 0, fun _ => 0, centreA (bnc0900Gh t₀ δ F h))) regW regA
    (Z := bnc0900Zh t₀ δ F h X Y) (by
      simp only [bnc0900Zh, sub_zero])
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have e := hid.1 hp
    have l := lin.1 hp
    simp only at e l ⊢
    change (bnc0900Dh h X).1 p - Y.1 p = _
    rw [e, ← l]
    ring
  · have e := hid.2.1 hp
    have l := lin.2.1 hp
    simp only at e l ⊢
    change (bnc0900Dh h X).2.1 p - Y.2.1 p = _
    rw [e, ← l]
    ring
  · have e := hid.2.2 hp
    have l := lin.2.2 hp
    simp only at e l ⊢
    change (bnc0900Dh h X).2.2 p - Y.2.2 p - centreA (bnc0900Gh t₀ δ F h) p = _
    rw [e, ← l]
    ring

end CriticalCollapse.Bnc238
