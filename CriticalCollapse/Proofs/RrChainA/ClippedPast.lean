module

public import CriticalCollapse.Proofs.Ria279.ClippedEpsDomainSeven
public import CriticalCollapse.Proofs.Geom.BPast
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set NCData Geom Ria279 CentreExt

/-- R63B-3, RR-63B-STEPS L129,L161–165: the clipped domain is the
past of its root point in the mixed characteristic chart. -/
theorem r63b3_clippedPast_eq {uIn seam top u v : ℝ} (hu : uIn ≤ u) (hv : v ≤ top) :
    clippedDelta7 u v seam = kM uIn seam top ∩ bCone (u,v) := by
  ext p
  constructor
  · intro hp
    obtain ⟨h₁,h₂,h₃⟩ := hp
    exact ⟨⟨hu.trans h₁,(le_min_iff.mp h₂).2,(le_min_iff.mp h₂).1,h₃.trans hv⟩,h₁,h₃⟩
  · rintro ⟨hq,hpast⟩
    exact ⟨hpast.1,le_min hq.2.2.1 hq.2.1,hpast.2⟩

/-- R63B-3, RR-63B-STEPS L129,L161–165: the actual closed epsilon
region is a compact backward-past test set in the mixed chart whose
top edge ends at the matching curve on the outgoing cone. -/
theorem r63b3_regionIEps_compactPast {uIn seam c Λ eps : ℝ} (hseam : seam < 0) :
    let K := kM uIn seam (vCurveEps c Λ eps seam)
    let G := regionIEps uIn seam c Λ eps
    IsCompact G ∧ IsBPast K G := by
  dsimp only
  have hcoef : 0 ≤ Real.rpow 4 (zEps c eps) * Real.rpow |Λ| (1/(cEps c eps)^2) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hα : 0 ≤ alphaEps c eps := by unfold alphaEps; positivity
  have hexp : 0 ≤ 1+alphaEps c eps/(cEps c eps)^2 :=
    add_nonneg zero_le_one (div_nonneg hα (sq_nonneg _))
  have hcv : Continuous (vCurveEps c Λ eps) := by
    unfold vCurveEps
    exact continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hexp))
  have hsub : regionIEps uIn seam c Λ eps ⊆ kM uIn seam (vCurveEps c Λ eps seam) := by
    intro p hp
    have hU : |seam| ≤ |p.1| := by
      rw [abs_of_neg hseam,abs_of_neg (hp.2.1.trans_lt hseam)]
      exact neg_le_neg hp.2.1
    have hpow := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg seam) hU hexp) hcoef
    have htop : vCurveEps c Λ eps p.1 ≤ vCurveEps c Λ eps seam := by
      unfold vCurveEps
      nlinarith only [hpow]
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans htop⟩
  have heq : regionIEps uIn seam c Λ eps =
      kM uIn seam (vCurveEps c Λ eps seam) ∩ {p | p.2 ≤ vCurveEps c Λ eps p.1} :=
    Subset.antisymm (fun _ hp => ⟨hsub hp,hp.2.2.2⟩)
      (fun _ hp => ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,hp.2⟩)
  refine ⟨?_,hsub,?_⟩
  · rw [heq]
    exact (isCompact_kM _ _ _).inter_right (isClosed_le continuous_snd (hcv.comp continuous_fst))
  · intro p hp q hq hqp
    exact r63b3srcClipped_epsContainment7 hseam hp
      ⟨hqp.1,le_min hq.2.2.1 hq.2.1,hqp.2⟩

/-- R63B-3, RR-63B-STEPS L146,L153: a nondegenerate clipped past
lies in the closure of the interior of the solution domain. This
justifies mixed-derivative commutation even on its closed edges. -/
theorem r63b3_clippedPast_closureInterior {D : Set (ℝ × ℝ)} {u v seam : ℝ}
    (huv : u < v) (hus : u < seam) (hsub : clippedDelta7 u v seam ⊆ D) :
    clippedDelta7 u v seam ⊆ closure (interior D) := by
  have hconv : Convex ℝ (clippedDelta7 u v seam) := by
    rw [r63b3srcClipped_domain7]
    exact (convex_centreTriangle u v).inter
      (convex_halfSpace_le ⟨fun _ _ => rfl,fun _ _ => rfl⟩ seam)
  have hT : centreTriangle u (min v seam) ⊆ clippedDelta7 u v seam := fun _ hp =>
    ⟨hp.1,le_min hp.2.1 (hp.2.1.trans (hp.2.2.trans (min_le_right _ _))),
      hp.2.2.trans (min_le_left _ _)⟩
  have hN := (interior_centreTriangle_nonempty (lt_min huv hus)).mono (interior_mono hT)
  exact fun _ hp =>
    closure_mono (interior_mono hsub) (GT03.mem_closure_interior_of_convex hconv hN hp)

end CriticalCollapse.RrChainA
