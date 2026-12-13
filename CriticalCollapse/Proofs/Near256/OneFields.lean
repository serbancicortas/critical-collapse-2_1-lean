module

public import CriticalCollapse.Proofs.Near256.SegmentFields

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO CextO2 CextO3 ZClass Loc4 Loc4b DoubleNull
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-NEAR, level-one scalar
piece bound with the ambient first jet restricted to the piece. -/
theorem segment_one_piece {E Q : Set (ℝ × ℝ)} {F G W : ℝ × ℝ → ℝ} {α P : ℝ}
    (hQE : Q ⊆ E) (hQ : UniqueDiffOn ℝ Q) (hE : UniqueDiffOn ℝ E)
    (hF : ContDiffOn ℝ 1 F E) (hTop : topOne α Q W G F ≤ ENNReal.ofReal P)
    (d : Fin 1 → Fin 2) :
    zSemi α Q (fun p => fieldPartial 1 E F p d) ≤ ENNReal.ofReal P := by
  obtain ⟨b,hb⟩ := fieldPartial_one_canonical hE hF d
  have hp : EqOn (pd E b F) (pd Q b F) Q := by
    intro p hp
    cases b
    · exact (Model2.partialV_subset hQE hQ hp (hF.differentiableOn (by norm_num) p (hQE hp))).symm
    · exact (Model2.partialU_subset hQE hQ hp (hF.differentiableOn (by norm_num) p (hQE hp))).symm
  have he : EqOn (fun p => fieldPartial 1 E F p d) (pd Q b F) Q :=
    fun p hq => (hb (hQE hq)).trans (hp hq)
  apply (zSemi_mono_congr (Subset.refl Q) he α).trans
  apply le_trans ?_ hTop
  cases b
  · exact (le_max_right _ _).trans (le_self_add.trans le_self_add)
  · exact (le_max_left _ _).trans (le_self_add.trans le_self_add)

/-- Graph node CTX-NEAR, level-one radius
piece bound: all ambient second radius jets have the source Hölder cap. -/
theorem segment_radius_two_piece {E Q : Set (ℝ × ℝ)} {F G W : ℝ × ℝ → ℝ} {α P : ℝ}
    (hQE : Q ⊆ E) (hQ : UniqueDiffOn ℝ Q) (hE : UniqueDiffOn ℝ E)
    (hacc : E ⊆ closure (interior E)) (hG : ContDiffOn ℝ 2 G E)
    (hTop : topOne α Q W G F ≤ ENNReal.ofReal P) (d : Fin 2 → Fin 2) :
    holderSemi (α-1/2) Q (fun p => fieldPartial 2 E G p d) ≤ ENNReal.ofReal P := by
  obtain ⟨i,hi⟩ := fieldPartial_two_canonical hE hacc hG d
  have he : EqOn (fun p => fieldPartial 2 E G p d) (secondPartials Q G i) Q :=
    fun p hp => (hi (hQE hp)).trans ((secondPartials_subset hQE hQ hE hG i hp).symm)
  apply (holderSemi_mono_congr (Subset.refl Q) he (α-1/2)).trans
  apply le_trans ?_ hTop
  fin_cases i
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans le_add_self)
  · exact (le_max_right _ _).trans ((le_max_left _ _).trans le_add_self)
  · exact (le_max_right _ _).trans le_add_self

/-- Graph node CTX-NEAR, level-one
segment field bounds from the old/far model top₁ caps. -/
theorem ctxNear_segment_one_field_bounds {ε τ α P : ℝ} {F G W : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hτ : 3*ε < τ) (hα : 1/2 < α) (hP : 0 ≤ P)
    (hF : ContDiffOn ℝ 1 F (rhoTDomain (centreTriangle 0 τ)))
    (hG : ContDiffOn ℝ 2 G (rhoTDomain (centreTriangle 0 τ)))
    (hA : topOne α (rhoTDomain (centreTriangle 0 (τ-ε))) W G F ≤ ENNReal.ofReal P)
    (hB : topOne α (rhoTDomain (farBand ε τ)) W G F ≤ ENNReal.ofReal P) :
    (∀ d : Fin 1 → Fin 2, zSemi α (coneSegment (τ-3*ε) τ)
      (fun p => fieldPartial 1 (rhoTDomain (centreTriangle 0 τ)) F p d) ≤ ENNReal.ofReal (12*P)) ∧
    (∀ d : Fin 2 → Fin 2, holderSemi (α-1/2) (coneSegment (τ-3*ε) τ)
      (fun p => fieldPartial 2 (rhoTDomain (centreTriangle 0 τ)) G p d) ≤ ENNReal.ofReal (6*P)) := by
  let E := rhoTDomain (centreTriangle 0 τ)
  let A := rhoTDomain (centreTriangle 0 (τ-ε))
  let B := rhoTDomain (farBand ε τ)
  have ht : 0 < τ := by linarith
  have he : 0 < τ-ε := by linarith
  have hAE : A ⊆ E := fun p hp => ⟨hp.1,hp.2.1,by linarith [hp.2.2]⟩
  have hBE : B ⊆ E := fun p hp => ⟨hp.1.1,by linarith [hp.1.2,hp.2.1],hp.2.2⟩
  have uE := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle ht)
  have uA := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle he)
  have uB := uniqueDiffOn_rhoTDomain (farBand_uniqueDiff hε hτ)
  have hacc : E ⊆ closure (interior E) := by
    rw [show E = deltaJ 0 τ from by simpa only [zero_add] using C3Gauge.loc4Gauge_deltaJ 0 τ]
    exact subset_closure_interior_deltaJ 0 ht
  have hfa := segment_one_piece hAE uA uE hF hA
  have hfb := segment_one_piece hBE uB uE hF hB
  have hga := segment_radius_two_piece hAE uA uE hacc hG hA
  have hgb := segment_radius_two_piece hBE uB uE hacc hG hB
  constructor
  · intro d
    calc zSemi α (coneSegment (τ-3*ε) τ) (fun p => fieldPartial 1 E F p d)
        ≤ 6*(zSemi α A (fun p => fieldPartial 1 E F p d)+
          zSemi α B (fun p => fieldPartial 1 E F p d)) := ctxNear_segment_zSemi hε.le hτ.le hα _
      _ ≤ 6*(ENNReal.ofReal P+ENNReal.ofReal P) := mul_le_mul_right (add_le_add (hfa d) (hfb d)) _
      _ = ENNReal.ofReal (12*P) := by
        rw [← ENNReal.ofReal_add hP hP,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
  · intro d
    calc holderSemi (α-1/2) (coneSegment (τ-3*ε) τ) (fun p => fieldPartial 2 E G p d)
        ≤ 3*(holderSemi (α-1/2) A (fun p => fieldPartial 2 E G p d)+
          holderSemi (α-1/2) B (fun p => fieldPartial 2 E G p d)) :=
            ctxNear_segment_holder hε.le hτ.le (by linarith) _
      _ ≤ 3*(ENNReal.ofReal P+ENNReal.ofReal P) := mul_le_mul_right (add_le_add (hga d) (hgb d)) _
      _ = ENNReal.ofReal (6*P) := by
        rw [← ENNReal.ofReal_add hP hP,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

end CriticalCollapse.Near256
