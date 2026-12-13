module

public import CriticalCollapse.Proofs.RrChainA.ClippedPast
public import CriticalCollapse.Proofs.RrChainA.ClippedInitial
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
public import CriticalCollapse.Proofs.Riasm275.MetricCentreLimits

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter Geom CentreExt GarfExact Ria279 NCData Ri211 LocRi191

/-- R63B-3, RR-63B-STEPS L129,L161–165: a nondegenerate clipped past
has unique within-domain derivatives on all its closed edges. -/
theorem r63b3_clippedPast_uniqueDiff {u v seam : ℝ} (huv : u < v) (hus : u < seam) :
    UniqueDiffOn ℝ (clippedDelta7 u v seam) := by
  have hconv : Convex ℝ (clippedDelta7 u v seam) := by
    rw [r63b3srcClipped_domain7]
    exact (convex_centreTriangle u v).inter
      (convex_halfSpace_le ⟨fun _ _ => rfl,fun _ _ => rfl⟩ seam)
  have hT : centreTriangle u (min v seam) ⊆ clippedDelta7 u v seam := fun _ hp =>
    ⟨hp.1,le_min hp.2.1 (hp.2.1.trans (hp.2.2.trans (min_le_right _ _))),
      hp.2.2.trans (min_le_left _ _)⟩
  exact uniqueDiffOn_convex hconv
    ((interior_centreTriangle_nonempty (lt_min huv hus)).mono (interior_mono hT))

/-- R63B-3, RR-63B-STEPS L129,L161–165: the whole Region I epsilon
test set has unique within-domain derivatives, including the corner
where its top boundary meets the outgoing cone. -/
theorem r63b3_regionIEps_uniqueDiff {uIn seam c Λ eps : ℝ}
    (hIn : uIn < seam) (hs : seam < 0) (hΛ : Λ < 0) (hc : cEps c eps ≠ 0)
    (hsmall : curveCoeffEps c Λ eps*|uIn|^((cEps c eps)^2+1) < 1) :
    UniqueDiffOn ℝ (regionIEps uIn seam c Λ eps) := by
  let G := regionIEps uIn seam c Λ eps
  let K := curveCoeffEps c Λ eps
  let d := (cEps c eps)^2
  have hK : 0 < K := by
    unfold K curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have heq : G = regionK d K uIn ∩ {p | p.1 ≤ seam} := by
    ext p
    change (uIn ≤ p.1 ∧ p.1 ≤ seam ∧ p.1 ≤ p.2 ∧ p.2 ≤ vCurveEps c Λ eps p.1) ↔
      (uIn ≤ p.1 ∧ p.1 < 0 ∧ p.1 ≤ p.2 ∧ p.2 ≤ -(K*|p.1|^(d+2))) ∧ p.1 ≤ seam
    rw [rrP_curveFormula hc]
    exact ⟨fun h => ⟨⟨h.1,h.2.1.trans_lt hs,h.2.2.1,h.2.2.2⟩,h.2.1⟩,
      fun h => ⟨h.1.1,h.2,h.1.2.2.1,h.1.2.2.2⟩⟩
  have hconv : Convex ℝ G := by
    rw [heq]
    exact (Riasm275.MetricBridge.convex_region (sq_nonneg _) hK.le).inter
      (convex_halfSpace_le ⟨fun _ _ => rfl,fun _ _ => rfl⟩ seam)
  let f := fun u : ℝ => vCurveEps c Λ eps u
  have hcont : Continuous f := by
    have hf : f = fun u => -(K*|u|^(d+2)) := funext (rrP_curveFormula hc)
    rw [hf]
    exact (continuous_const.mul (continuous_abs.rpow_const
      (fun _ => Or.inr (show 0 ≤ d+2 by dsimp [d]; positivity)))).neg
  obtain ⟨u,huI,huS⟩ := exists_between hIn
  have hu0 := huS.trans hs
  have hPstrict : u < f u := by
    have habs : |u| ≤ |uIn| := by rw [abs_of_neg hu0,abs_of_neg (hIn.trans hs)]; linarith
    have hb := (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg u) habs (show 0 ≤ d+1 by dsimp [d]; positivity))
      hK.le).trans_lt hsmall
    change u < vCurveEps c Λ eps u
    rw [rrP_curveFormula hc]
    have h := mul_lt_mul_of_pos_right hb (abs_pos.mpr hu0.ne)
    have hpow : |u|^(d+1)*|u| = |u|^(d+2) := by
      conv_lhs => rhs; rw [← Real.rpow_one |u|]
      rw [← Real.rpow_add (abs_pos.mpr hu0.ne)]
      congr 1
      ring
    rw [mul_assoc,hpow,one_mul,abs_of_neg hu0] at h
    change u < -(K*|u|^(d+2))
    rw [abs_of_neg hu0]
    linarith only [h]
  obtain ⟨v,huv,hv⟩ := exists_between hPstrict
  let O : Set (ℝ × ℝ) :=
    {p | uIn < p.1 ∧ p.1 < seam ∧ p.1 < p.2 ∧ p.2 < f p.1}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_fst continuous_snd).inter
          (isOpen_lt continuous_snd (hcont.comp continuous_fst))))
  have hsub : O ⊆ G :=
    fun _ hp => ⟨hp.1.le,hp.2.1.le,hp.2.2.1.le,hp.2.2.2.le⟩
  exact uniqueDiffOn_convex hconv
    ⟨(u,v),hO.subset_interior_iff.mpr hsub ⟨huI,huS,huv,hv⟩⟩

/-- R63B-3, RR-63B-STEPS L146,L153: for a relatively open mixed
development, every point is in the closure of its interior. This includes
initial cone points and makes the mixed transports valid there. -/
theorem r63b3_mixedDomain_closureInterior {k : ℕ} {Λ uIn seam top : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (hIn : uIn < seam) (hTop : seam < top)
    (d : BackwardDevelopment k Λ (kM uIn seam top) (dataM uIn seam top)
      centerLine a Ωd rd φd) :
    d.domain ⊆ closure (interior d.domain) := by
  let K := kM uIn seam top
  obtain ⟨O,hO,hDO⟩ := d.relativeOpen
  have hK : K ⊆ closure (interior K) := by
    have hconv : Convex ℝ K := by
      have he : K = (Icc uIn seam ×ˢ Iic top) ∩ {p : ℝ × ℝ | p.1 - p.2 ≤ 0} := by
        ext p
        change (uIn ≤ p.1 ∧ p.1 ≤ seam ∧ p.1 ≤ p.2 ∧ p.2 ≤ top) ↔
          ((uIn ≤ p.1 ∧ p.1 ≤ seam) ∧ p.2 ≤ top) ∧ p.1-p.2 ≤ 0
        rw [sub_nonpos]
        tauto
      rw [he]
      exact ((convex_Icc _ _).prod (convex_Iic _)).inter
        (convex_halfSpace_le ((LinearMap.fst ℝ ℝ ℝ)-(LinearMap.snd ℝ ℝ ℝ)).isLinear 0)
    have hbox : Ioo uIn seam ×ˢ Ioo seam top ⊆ K :=
      fun _ h => ⟨h.1.1.le,h.1.2.le,h.1.2.le.trans h.2.1.le,h.2.2.le⟩
    have hNe := ((nonempty_Ioo.mpr hIn).prod (nonempty_Ioo.mpr hTop)).mono
      ((isOpen_Ioo.prod isOpen_Ioo).subset_interior_iff.mpr hbox)
    exact fun _ hp => GT03.mem_closure_interior_of_convex hconv hNe hp
  intro p hp
  have hp' : p ∈ O ∩ K := hDO ▸ hp
  rw [hDO,interior_inter,hO.interior_eq]
  exact mem_closure_iff_nhds.mpr (by
    intro U hU
    have hn := mem_closure_iff_nhds.mp (hK hp'.2) (U ∩ O) (inter_mem hU (hO.mem_nhds hp'.1))
    obtain ⟨q,hq,nq⟩ := hn
    exact ⟨q,hq.1,⟨hq.2,nq⟩⟩)

end CriticalCollapse.RrChainA
