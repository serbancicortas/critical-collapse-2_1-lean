module

public import CriticalCollapse.Proofs.Bnc255.Affine

/-! # BNC09-00: contraction and existence for the linearized map

Source: L.103–113.
-/

@[expose] public section

namespace CriticalCollapse.Bnc255

open Set Filter Topology Loc4 Loc4b GtCt14 Abel SmallSet2.Unique Bnc238

/-- Graph node BNC09-00: the difference of two
images under the affine map is the linearized operator of the difference. -/
theorem bnc0900_psi_sub {Λ t₀ δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ))) {X Y Z : Triple}
    (hX : X ∈ classUJ Λ F t₀ δ)
    (hY : Y ∈ bnc0900BPrime t₀ δ F) (hZ : Z ∈ bnc0900BPrime t₀ δ F) :
    EqOn (fun p => (bnc0900Psi Λ t₀ δ F X Y).1 p - (bnc0900Psi Λ t₀ δ F X Z).1 p)
      (linPhi0 Λ t₀ δ X (fun p => Y.1 p - Z.1 p,
        fun p => Y.2.1 p - Z.2.1 p, fun p => Y.2.2 p - Z.2.2 p)).1 (deltaJ t₀ δ) ∧
    EqOn (fun p => (bnc0900Psi Λ t₀ δ F X Y).2.1 p - (bnc0900Psi Λ t₀ δ F X Z).2.1 p)
      (linPhi0 Λ t₀ δ X (fun p => Y.1 p - Z.1 p,
        fun p => Y.2.1 p - Z.2.1 p, fun p => Y.2.2 p - Z.2.2 p)).2.1 (deltaJ t₀ δ) ∧
    EqOn (fun p => (bnc0900Psi Λ t₀ δ F X Y).2.2 p - (bnc0900Psi Λ t₀ δ F X Z).2.2 p)
      (linPhi0 Λ t₀ δ X (fun p => Y.1 p - Z.1 p,
        fun p => Y.2.1 p - Z.2.1 p, fun p => Y.2.2 p - Z.2.2 p)).2.2 (deltaJ t₀ δ) := by
  have e := linPhi0_sub (Λ := Λ) hδ ⟨hX.1, hX.2.1, hX.2.2.1⟩
    (ctxRepr_radiusFactor hδ hX).2.2 (bPrime_regular hδ hF hY)
    (bPrime_regular hδ hF hZ) rfl
  refine ⟨e.1, e.2.1, fun p hp => ?_⟩
  dsimp only [bnc0900Psi]
  linarith [e.2.2 hp]

/-- Graph node BNC09-00: on the affine source
space the linearized map halves the full classical jet distance. -/
theorem bnc0900_psi_contraction {Λ M t₀ δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14' M) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    {X Y Z : Triple} (hX : X ∈ classUJ Λ F t₀ δ)
    (hY : Y ∈ bnc0900BPrime t₀ δ F) (hZ : Z ∈ bnc0900BPrime t₀ δ F)
    {ε : ℝ} (h : TripleDist (deltaJ t₀ δ) Y Z ε) :
    TripleDist (deltaJ t₀ δ) (bnc0900Psi Λ t₀ δ F X Y)
      (bnc0900Psi Λ t₀ δ F X Z) (ε / 2) := by
  have hm : 0 ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F)]
  obtain ⟨hd14, -, hhalf⟩ := delta14'_spec hm hδ14
  obtain ⟨-, hdM, -, -, -, -, -, hXB, -, -⟩ := bnc0900_subtriangle_setup
    hΛ hδ hd14 hF hMF hX (h := 0) hδ (Subset.refl _) (by simp)
  let D := deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have cy := bPrime_regular hδ hF hY
  have cz := bPrime_regular hδ hF hZ
  have cpy := bPrime_regular hδ hF (bnc0900_psi_maps hδ hF hX hY)
  have cpz := bPrime_regular hδ hF (bnc0900_psi_maps hδ hF hX hZ)
  have hp : ((0 : ℝ), t₀) ∈ D := mem_deltaJ_gamma hδ ⟨le_rfl, by linarith⟩
  have he : 0 ≤ ε := (abs_nonneg _).trans (h.1.zero _ hp)
  have hd : TripleDist D (fun p => Y.1 p - Z.1 p, fun p => Y.2.1 p - Z.2.1 p,
      fun p => Y.2.2 p - Z.2.2 p) zeroTriple ε :=
    ⟨jetDist_sub hu cy.1 cz.1 h.1, jetDist_sub hu cy.2.1 cz.2.1 h.2.1,
      jetDist_sub hu cy.2.2 cz.2.2 h.2.2⟩
  have L := linPhi0_contraction hδ hdM (hF.of_le (by norm_num)) hMF hXB he
    ⟨cy.1.sub cz.1, cy.2.1.sub cz.2.1, cy.2.2.sub cz.2.2⟩
    (bnc0900_bPrime_sub hδ hF hY hZ) hd
  have e := bnc0900_psi_sub hδ hF hX hY hZ
  have H : TripleDist D (bnc0900Psi Λ t₀ δ F X Y) (bnc0900Psi Λ t₀ δ F X Z)
      (linOpConstant M * δ * ε) :=
    ⟨jetDist_of_sub hu cpy.1 cpz.1 (L.1.congr e.1.symm (fun _ _ => rfl)),
      jetDist_of_sub hu cpy.2.1 cpz.2.1 (L.2.1.congr e.2.1.symm (fun _ _ => rfl)),
      jetDist_of_sub hu cpy.2.2 cpz.2.2 (L.2.2.congr e.2.2.symm (fun _ _ => rfl))⟩
  exact H.mono (by nlinarith [mul_le_mul_of_nonneg_right hhalf he])

/-- Graph node BNC09-00: the linearized map has
a fixed point in the stated affine class, without a fixed-point premise. -/
theorem bnc0900_fixedPoint_exists {Λ M t₀ δ : ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14' M) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀ + δ)))
    (hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M)
    {X : Triple} (hX : X ∈ classUJ Λ F t₀ δ) :
    ∃ Y ∈ bnc0900BPrime t₀ δ F,
      EqOn Y.1 (bnc0900Psi Λ t₀ δ F X Y).1 (deltaJ t₀ δ) ∧
      EqOn Y.2.1 (bnc0900Psi Λ t₀ δ F X Y).2.1 (deltaJ t₀ δ) ∧
      EqOn Y.2.2 (bnc0900Psi Λ t₀ δ F X Y).2.2 (deltaJ t₀ δ) := by
  obtain ⟨hT, hc, hu, -, hcl⟩ := sideTriangle_facts t₀ hδ
  exact picard_fixedPoint hT hc hu hcl (bnc0900BPrime t₀ δ F)
    (bnc0900Psi Λ t₀ δ F X) (fun Y hY => bPrime_regular hδ hF hY)
    (fun Ys Y hYs cr cw cf hl => bnc0900_bPrime_closed hδ hF Ys Y hYs cr cw cf hl)
    (fun Y hY => bnc0900_psi_maps hδ hF hX hY)
    (fun Y hY Z hZ _ h => bnc0900_psi_contraction hΛ hδ hδ14 hF hMF hX hY hZ h)
    (bnc0900_bPrime_nonempty t₀ δ F)

end CriticalCollapse.Bnc255
