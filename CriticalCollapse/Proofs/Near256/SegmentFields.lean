module

public import CriticalCollapse.Proofs.Near256.Canonical
public import CriticalCollapse.Proofs.Near256.SegmentGeometry
public import CriticalCollapse.Proofs.CextO2.CentreTrace

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO CextO2 CextO3 ZClass Loc4 Loc4b DoubleNull
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-NEAR, top₂ component:
the canonical third-radius sup is included in the source top₂ sum. -/
theorem abs_thirdR_le_topTwo {S : Set (ℝ × ℝ)} {ω r φ : ℝ × ℝ → ℝ}
    {α P : ℝ} (hP : 0 ≤ P) (hTop : topTwo α S ω r φ ≤ ENNReal.ofReal P)
    {p : ℝ × ℝ} (hp : p ∈ S) (i : Fin 4) : |thirdPartials S r i p| ≤ P := by
  have hn {n : ℕ} (v : Fin (n+1) → (ℝ × ℝ → ℝ)) : 0 ≤ maxAbsPartials v p :=
    (abs_nonneg (v 0 p)).trans (Finset.le_sup' (fun i : Fin (n+1) => |v i p|) (Finset.mem_univ (0 : Fin (n+1))))
  have hi : |thirdPartials S r i p| ≤ maxAbsPartials (thirdPartials S r) p :=
    Finset.le_sup' (fun i => |thirdPartials S r i p|) (Finset.mem_univ i)
  have hpoint : ENNReal.ofReal |thirdPartials S r i p| ≤
      supNorm S (fun p => maxAbsPartials (secondPartials S φ) p+
        maxAbsPartials (secondPartials S ω) p+maxAbsPartials (thirdPartials S r) p) := by
    apply le_trans (ENNReal.ofReal_le_ofReal ?_) (le_iSup₂_of_le p hp le_rfl)
    exact (show |thirdPartials S r i p| ≤ maxAbsPartials (secondPartials S φ) p+
      maxAbsPartials (secondPartials S ω) p+maxAbsPartials (thirdPartials S r) p by
        linarith only [hi, hn (secondPartials S φ),hn (secondPartials S ω)]).trans (le_abs_self _)
  exact (ENNReal.ofReal_le_ofReal_iff hP).mp
    ((hpoint.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans hTop)

/-- Graph node CTX-NEAR: a piece's top₂ controls
ambient second scalar jets, with all boundary derivatives restricted correctly. -/
theorem segment_two_piece {E Q : Set (ℝ × ℝ)} {F G W : ℝ × ℝ → ℝ} {α P : ℝ}
    (hQE : Q ⊆ E) (hQ : UniqueDiffOn ℝ Q) (hE : UniqueDiffOn ℝ E)
    (hacc : E ⊆ closure (interior E)) (hF : ContDiffOn ℝ 2 F E)
    (hP : 0 ≤ P) (hTop : topTwo α Q W G F ≤ ENNReal.ofReal P) (d : Fin 2 → Fin 2) :
    (∀ p ∈ Q, |fieldPartial 2 E F p d| ≤ P) ∧
    zSemi α Q (fun p => fieldPartial 2 E F p d) ≤ ENNReal.ofReal P := by
  obtain ⟨i,hi⟩ := fieldPartial_two_canonical hE hacc hF d
  have he : EqOn (fun p => fieldPartial 2 E F p d) (secondPartials Q F i) Q :=
    fun p hp => (hi (hQE hp)).trans ((secondPartials_subset hQE hQ hE hF i hp).symm)
  refine ⟨fun p hp => ?_, ?_⟩
  · have heq : fieldPartial 2 E F p d = secondPartials Q F i p := he hp
    rw [heq]; exact abs_secondPhi_le_topTwo hP hTop hp i
  · exact (zSemi_mono_congr (Subset.refl Q) he α).trans ((topTwo_z_component_le i).trans hTop)

/-- Graph node CTX-NEAR: a piece's top₂ controls
ambient third radius jets, using the source unweighted radius seminorm. -/
theorem segment_three_piece {E Q : Set (ℝ × ℝ)} {F G W : ℝ × ℝ → ℝ} {α P : ℝ}
    (hQE : Q ⊆ E) (hQ : UniqueDiffOn ℝ Q) (hE : UniqueDiffOn ℝ E)
    (hacc : E ⊆ closure (interior E)) (hG : ContDiffOn ℝ 3 G E)
    (hP : 0 ≤ P) (hTop : topTwo α Q W G F ≤ ENNReal.ofReal P) (d : Fin 3 → Fin 2) :
    (∀ p ∈ Q, |fieldPartial 3 E G p d| ≤ P) ∧
    holderSemi (α-1/2) Q (fun p => fieldPartial 3 E G p d) ≤ ENNReal.ofReal P := by
  obtain ⟨i,hi⟩ := fieldPartial_three_canonical hE hacc hG d
  have he : EqOn (fun p => fieldPartial 3 E G p d) (thirdPartials Q G i) Q :=
    fun p hp => (hi (hQE hp)).trans ((thirdPartials_subset hQE hQ hE hG i hp).symm)
  refine ⟨fun p hp => ?_, ?_⟩
  · have heq : fieldPartial 3 E G p d = thirdPartials Q G i p := he hp
    rw [heq]; exact abs_thirdR_le_topTwo hP hTop hp i
  · exact (holderSemi_mono_congr (Subset.refl Q) he (α-1/2)).trans
      (((topTwo_holder_components_le (α := α)).2.2 i).trans hTop)

/-- Graph node CTX-NEAR: on the exact
cone segment, the old/far top₂ bounds give scalar second-jet sup and
weighted bounds, and radius third-jet sup and unweighted bounds. -/
theorem ctxNear_segment_field_bounds {ε τ α P : ℝ} {F G W : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (hτ : 3*ε < τ) (hα : 1/2 < α) (hP : 0 ≤ P)
    (hF : ContDiffOn ℝ 2 F (rhoTDomain (centreTriangle 0 τ)))
    (hG : ContDiffOn ℝ 3 G (rhoTDomain (centreTriangle 0 τ)))
    (hA : topTwo α (rhoTDomain (centreTriangle 0 (τ-ε))) W G F ≤ ENNReal.ofReal P)
    (hB : topTwo α (rhoTDomain (farBand ε τ)) W G F ≤ ENNReal.ofReal P) :
    (∀ d : Fin 2 → Fin 2,
      (∀ p ∈ coneSegment (τ-3*ε) τ, |fieldPartial 2 (rhoTDomain (centreTriangle 0 τ)) F p d| ≤ P) ∧
      zSemi α (coneSegment (τ-3*ε) τ)
        (fun p => fieldPartial 2 (rhoTDomain (centreTriangle 0 τ)) F p d) ≤ ENNReal.ofReal (12*P)) ∧
    (∀ d : Fin 3 → Fin 2,
      (∀ p ∈ coneSegment (τ-3*ε) τ, |fieldPartial 3 (rhoTDomain (centreTriangle 0 τ)) G p d| ≤ P) ∧
      holderSemi (α-1/2) (coneSegment (τ-3*ε) τ)
        (fun p => fieldPartial 3 (rhoTDomain (centreTriangle 0 τ)) G p d) ≤ ENNReal.ofReal (6*P)) := by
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
  have hfa := segment_two_piece hAE uA uE hacc hF hP hA
  have hfb := segment_two_piece hBE uB uE hacc hF hP hB
  have hga := segment_three_piece hAE uA uE hacc hG hP hA
  have hgb := segment_three_piece hBE uB uE hacc hG hP hB
  constructor
  · intro d
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases ctxNear_segment_cover hε.le hτ.le hp with ha | hb
      · exact (hfa d).1 p ha
      · exact (hfb d).1 p hb
    · calc zSemi α (coneSegment (τ-3*ε) τ) (fun p => fieldPartial 2 E F p d)
          ≤ 6*(zSemi α A (fun p => fieldPartial 2 E F p d)+
            zSemi α B (fun p => fieldPartial 2 E F p d)) := ctxNear_segment_zSemi hε.le hτ.le hα _
        _ ≤ 6*(ENNReal.ofReal P+ENNReal.ofReal P) :=
          mul_le_mul_right (add_le_add (hfa d).2 (hfb d).2) _
        _ = ENNReal.ofReal (12*P) := by
          rw [← ENNReal.ofReal_add hP hP, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  · intro d
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases ctxNear_segment_cover hε.le hτ.le hp with ha | hb
      · exact (hga d).1 p ha
      · exact (hgb d).1 p hb
    · calc holderSemi (α-1/2) (coneSegment (τ-3*ε) τ) (fun p => fieldPartial 3 E G p d)
          ≤ 3*(holderSemi (α-1/2) A (fun p => fieldPartial 3 E G p d)+
            holderSemi (α-1/2) B (fun p => fieldPartial 3 E G p d)) :=
              ctxNear_segment_holder hε.le hτ.le (by linarith) _
        _ ≤ 3*(ENNReal.ofReal P+ENNReal.ofReal P) :=
          mul_le_mul_right (add_le_add (hga d).2 (hgb d).2) _
        _ = ENNReal.ofReal (6*P) := by
          rw [← ENNReal.ofReal_add hP hP, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring

end CriticalCollapse.Near256
