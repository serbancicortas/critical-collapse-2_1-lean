module

public import CriticalCollapse.Proofs.MiscBGB.PhysicalSource
public import CriticalCollapse.Proofs.MiscBGB.BackgroundGluing

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Elem Ri211
open scoped ContDiff

/-- Graph node BG-STRIP (STRIP-UNIQ section 2.3): the actual source
background equals every enlarged-cone Prop. 3.1 solution, at every admissible
C-epsilon point and on the original region. The physical construction,
all matching jets, field equations and centre data are instantiated internally.
The cutoff precedes the cone, epsilon and all comparison fields. -/
theorem bgStrip {n : ℕ} (hn : 4 ≤ n) {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ UBG > 0, UBG ≤ 1 ∧ UBG ≤ bgSourceCutoff hn hLambda ∧ UBG ≤ u9SourceCutoff hn hLambda ∧
      UBG ≤ ((4 : ℝ) ^ (zC (b0c n) - 1) * |Lambda| ^ (1 / b0c n ^ 2)) ^
        (-(1 / (b0c n ^ 2 + 1))) ∧
    ∃ epsBG > 0, epsBG ≤ 1 / 16 ∧
      ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ UBG →
      ∀ OmegaX rX phiX : ℝ × ℝ → ℝ,
      let c := b0c n
      let D := regionK (c ^ 2) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ 2)) uIn
      let RI := regionK (c ^ 2) ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ 2)) uIn
      let Ob := bgSourceLapse hn hLambda uIn
      let rb := bgSourceRadius hn hLambda uIn
      let phib := bgSourceScalar hn hLambda uIn
      IsDoubleNullSolution 2 Lambda D OmegaX rX phiX →
      HasCenterData D (phiCenterLog c) OmegaX rX phiX →
      EqOn OmegaX Ob D ∧ EqOn rX rb D ∧ EqOn phiX phib D ∧
      (∀ eps u : ℝ, 0 < eps → eps ≤ epsBG → u ∈ Icc uIn (Elem.uEps eps) →
        OmegaX (u, NCData.vCurveEps c Lambda eps u) = Ob (u, NCData.vCurveEps c Lambda eps u) ∧
        rX (u, NCData.vCurveEps c Lambda eps u) = rb (u, NCData.vCurveEps c Lambda eps u) ∧
        phiX (u, NCData.vCurveEps c Lambda eps u) = phib (u, NCData.vCurveEps c Lambda eps u)) ∧
      RI ⊆ D ∧ EqOn OmegaX Ob RI ∧ EqOn rX rb RI ∧ EqOn phiX phib RI := by
  have H := bgStrip_of_graph_gluing hn hLambda (bgSourceCutoff_pos hn hLambda)
    (OmegaI := bgSourceLapse hn hLambda) (rI := bgSourceRadius hn hLambda)
    (phiI := bgSourceScalar hn hLambda) (OmegaII := bgSourceLapse hn hLambda)
    (rII := bgSourceRadius hn hLambda) (phiII := bgSourceScalar hn hLambda)
    (fun uIn hu => (bgSource_spec hn hLambda uIn hu).2.2)
  simpa only [sourceGluedField, Set.piecewise_same] using H


/-- Graph node BG-STRIP (STRIP-UNIQ section 2.3, review R-2):
the complete raw identification also gives both prescribed outgoing-lapse
conversion identities on the Region II part. The chart relation comes from
the constructed source, with no separate chart or gluing assumption. -/
theorem bgStrip_chart {n : ℕ} (hn : 4 ≤ n) {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ UBG > 0, UBG ≤ 1 ∧ UBG ≤ bgSourceCutoff hn hLambda ∧ UBG ≤ u9SourceCutoff hn hLambda ∧
      UBG ≤ ((4 : ℝ) ^ (zC (b0c n) - 1) * |Lambda| ^ (1 / b0c n ^ 2)) ^
        (-(1 / (b0c n ^ 2 + 1))) ∧
    ∃ epsBG > 0, epsBG ≤ 1 / 16 ∧
      ∀ uIn : ℝ, uIn < 0 → |uIn| ≤ UBG →
      ∀ OmegaX rX phiX : ℝ × ℝ → ℝ,
      let c := b0c n
      let D := regionK (c ^ 2) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ 2)) uIn
      let RI := regionK (c ^ 2) ((4 : ℝ) ^ zC c * |Lambda| ^ (1 / c ^ 2)) uIn
      let Ob := bgSourceLapse hn hLambda uIn
      let rb := bgSourceRadius hn hLambda uIn
      let phib := bgSourceScalar hn hLambda uIn
      IsDoubleNullSolution 2 Lambda D OmegaX rX phiX →
      HasCenterData D (phiCenterLog c) OmegaX rX phiX →
      EqOn OmegaX Ob D ∧ EqOn rX rb D ∧ EqOn phiX phib D ∧
      (∀ eps u : ℝ, 0 < eps → eps ≤ epsBG → u ∈ Icc uIn (Elem.uEps eps) →
        OmegaX (u, NCData.vCurveEps c Lambda eps u) = Ob (u, NCData.vCurveEps c Lambda eps u) ∧
        rX (u, NCData.vCurveEps c Lambda eps u) = rb (u, NCData.vCurveEps c Lambda eps u) ∧
        phiX (u, NCData.vCurveEps c Lambda eps u) = phib (u, NCData.vCurveEps c Lambda eps u)) ∧
      RI ⊆ D ∧ EqOn OmegaX Ob RI ∧ EqOn rX rb RI ∧ EqOn phiX phib RI ∧
      (∀ p ∈ D ∩ B0.regionII n Lambda uIn,
        OmegaX p = bgSourceOutgoingLapse hn hLambda uIn (B0.toUV n p) /
          (2 * (n : ℝ) * |B0.b0Vchart n p.2| ^ (2 * (n : ℝ) - 1)) ∧
        rX p = bgSourceOutgoingRadius hn hLambda uIn (B0.toUV n p) ∧
        phiX p = bgSourceOutgoingScalar hn hLambda uIn (B0.toUV n p) ∧
        (2 * (n : ℝ) * |B0.b0Vchart n p.2| ^ (2 * (n : ℝ) - 1)) * OmegaX p =
          bgSourceOutgoingLapse hn hLambda uIn (B0.toUV n p)) := by
  obtain ⟨UBG,hU,hU1,hUB,hUS,hcap,e,he,he16,H⟩ := bgStrip hn hLambda
  refine ⟨UBG,hU,hU1,hUB,hUS,hcap,e,he,he16,?_⟩
  intro uIn huIn hcut OmegaX rX phiX c D RI Ob rb phib hs hd
  obtain ⟨hO,hr,hp,hcurve,hsub,hO0,hr0,hp0⟩ := H uIn huIn hcut OmegaX rX phiX hs hd
  refine ⟨hO,hr,hp,hcurve,hsub,hO0,hr0,hp0,?_⟩
  intro p hpp
  have hu : uIn ∈ Ico (-bgSourceCutoff hn hLambda) 0 := by
    refine ⟨?_,huIn⟩
    have hh := hcut.trans hUB
    rw [abs_of_neg huIn] at hh
    linarith
  have hc := (bgSource_spec hn hLambda uIn hu).2.1.2.2.1 p hpp.2
  have hv0 : B0.b0Vchart n p.2 < 0 := B0.b0Vchart_neg (n := n) hpp.2.2.2.2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hJ : 2 * (n : ℝ) * |B0.b0Vchart n p.2| ^ (2 * (n : ℝ) - 1) ≠ 0 :=
    (mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hv0.ne) _)).ne'
  refine ⟨?_,(hr hpp.1).trans hc.2.1.symm,(hp hpp.1).trans hc.2.2.symm,?_⟩
  · apply (eq_div_iff hJ).2
    rw [hO hpp.1]
    exact (mul_comm _ _).trans hc.1.symm
  · rw [hO hpp.1]
    exact hc.1.symm

end CriticalCollapse.MiscBGB
