module

public import CriticalCollapse.Proofs.Bnc255.Contraction

/-! # BNC09-00: the bound for the linearized fixed point

Source: L.91–96, L.112–113.
-/

@[expose] public section

namespace CriticalCollapse.Bnc255

open Set Filter Topology Loc4 Loc4b GtCt14 Abel SmallSet2.Unique Bnc238

/-- The admissible choice `C₂(M)` in, obtained by absorption
in the affine fixed-point equation and conversion to the source sum norm.
It depends only on `M`, before the interval and the datum are selected. -/
def bnc0900DerivativeConstant (M : ℝ) : ℝ := 3 * (2 * linOpConstant M + 1)

/-- Graph node BNC09-00: differentiation of the datum
costs one of the three available within-interval derivatives. -/
theorem bnc0900_datumDerivative_norm {t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) :
    fC2Norm t₀ δ (derivWithin F (Icc t₀ (t₀ + δ))) ≤ fC3Norm t₀ δ F := by
  apply fC2Norm_le_of_pointwise ENNReal.toReal_nonneg
  intro j hj x hx
  rw [← iteratedDerivWithin_succ']
  exact abs_iteratedDerivWithin_le_fC3Norm hδ hF (by omega) hx

/-- Graph node BNC09-00: the fixed point of
the affine linearized map has the source sum-norm bound `C₂(M)‖F‖C³`. -/
theorem bnc0900_fixedPoint_bound {Λ M t₀ δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14' M) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    {X Y : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hY : Y ∈ bnc0900BPrime t₀ δ F)
    (hfix : EqOn Y.1 (bnc0900Psi Λ t₀ δ F X Y).1 (deltaJ t₀ δ) ∧
      EqOn Y.2.1 (bnc0900Psi Λ t₀ δ F X Y).2.1 (deltaJ t₀ δ) ∧
      EqOn Y.2.2 (bnc0900Psi Λ t₀ δ F X Y).2.2 (deltaJ t₀ δ)) :
    topTripleDistance (deltaJ t₀ δ) Y zeroTriple ≤
      bnc0900DerivativeConstant M * fC3Norm t₀ δ F := by
  let D := deltaJ t₀ δ
  let F' := derivWithin F (Icc t₀ (t₀ + δ))
  let A : Triple := (fun _ => 0, fun _ => 0, centreA F')
  let α := fC2Norm t₀ δ F'
  have hα : 0 ≤ α := fC2Norm_nonneg _ _ _
  have cF' : ContDiffOn ℝ 2 F' (Icc t₀ (t₀ + δ)) :=
    hF.derivWithin (uniqueDiffOn_Icc (by linarith)) (by norm_num)
  have ca : ContDiffOn ℝ 2 (centreA F') D := (centreA_props hδ cF').1
  have aB : A ∈ bnc0900BPrime t₀ δ F := by
    simp [A, F', bnc0900BPrime, LocBnc149.bnc0900ClassV, partialU_zero_fun,
      partialV_zero_fun, contDiffOn_const]
  have a0 : TripleDist D A zeroTriple α :=
    ⟨JetDist.refl hα, JetDist.refl hα, LocBnc149.bnc09Corrector_averageC2Bound hδ cF'⟩
  have cy := bPrime_regular hδ hF hY
  have cA := bPrime_regular hδ hF aB
  have cpA := bPrime_regular hδ hF (bnc0900_psi_maps hδ hF hX aB)
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hm : 0 ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F)]
  have hd14 := (delta14'_spec hm hδ14).1
  obtain ⟨-, hdM, -, -, -, -, -, hXB, -, -⟩ := bnc0900_subtriangle_setup
    hΛ hδ hd14 hF hMF hX (h := 0) hδ (Subset.refl _) (by simp)
  have hC : 0 ≤ linOpConstant M := (linOpConstant_pos M hm).le
  have L := linPhi0_dataBound hδ hdM (hF.of_le (by norm_num)) hMF hXB hα ca a0.2.2
    (fun t ht => (centreA_props hδ cF').2.1 t ht |>.2)
  have ed : EqOn (fun p => (bnc0900Psi Λ t₀ δ F X A).1 p - A.1 p)
        (linPhi0 Λ t₀ δ X A).1 D ∧
      EqOn (fun p => (bnc0900Psi Λ t₀ δ F X A).2.1 p - A.2.1 p)
        (linPhi0 Λ t₀ δ X A).2.1 D ∧
      EqOn (fun p => (bnc0900Psi Λ t₀ δ F X A).2.2 p - A.2.2 p)
        (linPhi0 Λ t₀ δ X A).2.2 D := by
    refine ⟨fun p _ => ?_, fun p _ => ?_, fun p _ => ?_⟩ <;>
      dsimp only [bnc0900Psi, A, F'] <;> ring
  have dA : TripleDist D (bnc0900Psi Λ t₀ δ F X A) A (linOpConstant M * α) :=
    ⟨jetDist_of_sub hu cpA.1 cA.1 (L.1.congr ed.1.symm (fun _ _ => rfl)),
      jetDist_of_sub hu cpA.2.1 cA.2.1 (L.2.1.congr ed.2.1.symm (fun _ _ => rfl)),
      jetDist_of_sub hu cpA.2.2 cA.2.2 (L.2.2.congr ed.2.2.symm (fun _ _ => rfl))⟩
  obtain ⟨E, hE, hy0⟩ := exists_tripleDist_zero hδ cy
  have dYA : TripleDist D Y A (2 * (linOpConstant M * α)) := by
    apply tripleDist_affine_bound (by positivity : 0 ≤ E + α) (mul_nonneg hC hα)
      (hy0.trans a0.symm)
    intro e he H
    have C := bnc0900_psi_contraction hΛ hδ hδ14 hF hMF hX hY aB H
    have C' : TripleDist D Y (bnc0900Psi Λ t₀ δ F X A) (e / 2) :=
      ⟨C.1.congr hfix.1.symm (fun _ _ => rfl),
        C.2.1.congr hfix.2.1.symm (fun _ _ => rfl),
        C.2.2.congr hfix.2.2.symm (fun _ _ => rfl)⟩
    exact C'.trans dA
  have dy0 : TripleDist D Y zeroTriple ((2 * linOpConstant M + 1) * α) := by
    convert dYA.trans a0 using 1; ring
  have hs := topTripleDistance_le hu (by positivity) cy
    ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const⟩ dy0
  have hαF : α ≤ fC3Norm t₀ δ F := bnc0900_datumDerivative_norm hδ hF
  exact hs.trans (by
    dsimp only [bnc0900DerivativeConstant]
    nlinarith [mul_le_mul_of_nonneg_left hαF (by positivity : 0 ≤ 3 * (2 * linOpConstant M + 1))])

end CriticalCollapse.Bnc255
