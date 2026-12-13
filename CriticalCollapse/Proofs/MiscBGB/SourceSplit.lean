module

public import CriticalCollapse.Proofs.MiscBGB.CurveInclusion
public import CriticalCollapse.Proofs.MiscBGB.StripCorner

@[expose] public section

namespace CriticalCollapse.MiscBGB
open Set NCData Ri211

/-- IIF-BG actual first-strip geometry (II-F-CLOSE section 2.1): every
source point lies either in background Region I (and hence in the
enlarged Region I where BG-STRIP applies) or in background Region II.
The thresholds are fixed before epsilon, u_in and the point. -/
theorem iifBg_firstStrip_source_split {n : ℕ} (hn : 4 ≤ n) {c Lambda : ℝ}
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hLambda : Lambda < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ e0 > 0, e0 ≤ 1 / 16 ∧
      ∀ eps uIn u v : ℝ, 0 < eps → eps ≤ e0 → |uIn| ≤ U →
        u ∈ Icc uIn (Elem.uEps eps) →
        vCurveEps c Lambda eps u ≤ v → v ≤ vCurveEps c Lambda eps (Elem.uEps eps) →
        (u, v) ∈ regionI c Lambda uIn ∪ regionII c Lambda uIn ∧
        ((u, v) ∈ regionI c Lambda uIn →
          (u, v) ∈ regionK (c ^ 2) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ 2)) uIn) := by
  obtain ⟨U, hU, hU1, e0, he0, he16, hCurve⟩ := bgStrip_curve_inclusion hn hc hLambda
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc2 : 0 < c ^ 2 := by
    have hf : 1 / (2 * (n : ℝ)) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    rw [hc]
    linarith only [hf]
  refine ⟨U, hU, hU1, e0, he0, he16, ?_⟩
  intro eps uIn u v he hecut huIn hu hvlo hvhi
  have hcu := hCurve eps uIn u he hecut huIn hu
  have huE := Elem.uEps_neg he
  have hce0 : cEps c eps ≠ 0 := by
    unfold cEps
    exact mul_ne_zero (by have := hecut.trans he16; linarith) (by intro h; have hh := hc2; rw [h] at hh; norm_num at hh)
  have hvE := vCurveEps_neg c Lambda eps (Elem.uEps eps) hLambda hce0 huE
  have huneg : u < 0 := hu.2.trans_lt huE
  have hvneg : v < 0 := hvhi.trans_lt hvE
  have huv : u ≤ v := hcu.2.2.1.trans hvlo
  constructor
  · rcases le_total v (vCurve c Lambda u) with hv | hv
    · exact Or.inl ⟨hu.1, huneg, huv, hv⟩
    · exact Or.inr ⟨hu.1, huneg, hv, hvneg⟩
  · intro hp
    apply u9Bg_original_subset hLambda
    rwa [Ria279.regionI_eq_regionK hc2] at hp

/-- S2-C0/S2-K20 corrected background domain (arXiv v1 L.2693; BDFAM-CLOSE
section 2.6): the negative part of strip 2 lies in the UNION of background
Regions I and II. Region-I points are in the enlarged region where the
uniform BG-STRIP/U9 estimates apply. No Region-II-only containment is
claimed at the lower outgoing corner. -/
theorem s2_background_source_split {n : ℕ} (hn : 4 ≤ n) {c Lambda : ℝ}
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hLambda : Lambda < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ e0 > 0, e0 ≤ 1 / 16 ∧
      ∀ eps uIn u v : ℝ, 0 < eps → eps ≤ e0 → |uIn| ≤ U →
        u ∈ Icc uIn (Elem.uEps eps) →
        v ∈ Ico (vCurveEps c Lambda eps (Elem.uEps eps)) 0 →
        (u, v) ∈ regionI c Lambda uIn ∪ regionII c Lambda uIn ∧
        ((u, v) ∈ regionI c Lambda uIn →
          (u, v) ∈ regionK (c ^ 2) ((4 : ℝ) ^ (zC c - 1) * |Lambda| ^ (1 / c ^ 2)) uIn) := by
  obtain ⟨U, hU, hU1, e0, he0, he16, hCurve⟩ := bgStrip_curve_inclusion hn hc hLambda
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc2 : 0 < c ^ 2 := by
    have hf : 1 / (2 * (n : ℝ)) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    rw [hc]
    linarith only [hf]
  refine ⟨U, hU, hU1, e0, he0, he16, ?_⟩
  intro eps uIn u v he hecut huIn hu hv
  have huE := Elem.uEps_neg he
  have hcorner := hCurve eps uIn (Elem.uEps eps) he hecut huIn ⟨hu.1.trans hu.2, le_rfl⟩
  have huneg : u < 0 := hu.2.trans_lt huE
  have huv : u ≤ v := hu.2.trans (hcorner.2.2.1.trans hv.1)
  constructor
  · rcases le_total v (vCurve c Lambda u) with hvC | hvC
    · exact Or.inl ⟨hu.1, huneg, huv, hvC⟩
    · exact Or.inr ⟨hu.1, huneg, hvC, hv.2⟩
  · intro hp
    apply u9Bg_original_subset hLambda
    rwa [Ria279.regionI_eq_regionK hc2] at hp

end CriticalCollapse.MiscBGB
