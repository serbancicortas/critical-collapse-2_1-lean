module

public import CriticalCollapse.Proofs.RrChainA.ClippedClosure
public import CriticalCollapse.Proofs.RrChainA.CurveComparison
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Elem NCData RrChainA RiEps

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5, P₁/P₂). The two original
Region-I derivative domains have interior points on their respective
sides of the outgoing seam. Unique derivatives and interior limits
hold on both entire closed sides, including the centre corner. -/
theorem bncdCH_regionI_closed_sides {c Λ uIn t ε : ℝ}
    (hΛ : Λ < 0) (hce : cEps c ε ≠ 0) (hut : uIn < t) (ht : t < 0)
    (hWidth : ∀ u ∈ Icc uIn t, u < vCurveEps c Λ ε u) :
    let D := regionIEps uIn t c Λ ε
    let L := D ∩ {p : ℝ × ℝ | p.2 ≤ t}
    let R := D ∩ {p : ℝ × ℝ | t ≤ p.2}
    UniqueDiffOn ℝ L ∧ L ⊆ closure (interior L) ∧
    UniqueDiffOn ℝ R ∧ R ⊆ closure (interior R) := by
  intro D L R
  let K := curveCoeffEps c Λ ε
  let d := (cEps c ε)^2
  let f := vCurveEps c Λ ε
  have hK : 0 < K := rrP_curveCoefficient_pos hΛ
  have hForm : f = fun u => -(K*|u|^(d+2)) := funext (rrP_curveFormula hce)
  have hf : Continuous f := by
    rw [hForm]
    exact (continuous_const.mul (continuous_abs.rpow_const
      (fun _ => Or.inr (show 0 ≤ d+2 by dsimp [d]; positivity)))).neg
  let fstₗ : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  let sndₗ : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ
  have hD : D = Ri211.regionK d K uIn ∩ {p | fstₗ p ≤ t} := by
    ext p
    change (uIn ≤ p.1 ∧ p.1 ≤ t ∧ p.1 ≤ p.2 ∧ p.2 ≤ f p.1) ↔
      (uIn ≤ p.1 ∧ p.1 < 0 ∧ p.1 ≤ p.2 ∧ p.2 ≤ -(K*|p.1|^(d+2))) ∧ p.1 ≤ t
    rw [hForm]
    exact ⟨fun h => ⟨⟨h.1,h.2.1.trans_lt ht,h.2.2⟩,h.2.1⟩,
      fun h => ⟨h.1.1,h.2,h.1.2.2⟩⟩
  have hDConv : Convex ℝ D := by
    rw [hD]
    exact (Riasm275.MetricBridge.convex_region (sq_nonneg _) hK.le).inter
      (convex_halfSpace_le fstₗ.isLinear t)
  have hL : Convex ℝ L := hDConv.inter (convex_halfSpace_le sndₗ.isLinear t)
  have hR : Convex ℝ R := hDConv.inter (convex_halfSpace_ge sndₗ.isLinear t)
  let O := {p : ℝ × ℝ | uIn < p.1 ∧ p.1 < t ∧ p.1 < p.2 ∧ p.2 < f p.1}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_fst continuous_snd).inter
          (isOpen_lt continuous_snd (hf.comp continuous_fst))))
  have hOD : O ⊆ D := fun _ hp => ⟨hp.1.le,hp.2.1.le,hp.2.2.1.le,hp.2.2.2.le⟩
  obtain ⟨a,ha,hat⟩ := exists_between hut
  obtain ⟨v,hav,hv⟩ := exists_between (lt_min hat (hWidth a ⟨ha.le,hat.le⟩))
  have hOpenL : IsOpen (O ∩ {p : ℝ × ℝ | p.2 < t}) :=
    hO.inter (isOpen_lt continuous_snd continuous_const)
  have hSubL : O ∩ {p : ℝ × ℝ | p.2 < t} ⊆ L :=
    fun p hp => ⟨hOD hp.1,(show p.2 < t from hp.2).le⟩
  have hIntL : (interior L).Nonempty := ⟨(a,v),
    hOpenL.subset_interior_iff.mpr hSubL
      ⟨⟨ha,hat,hav,hv.trans_le (min_le_right _ _)⟩,hv.trans_le (min_le_left _ _)⟩⟩
  have hOT : IsOpen (f ⁻¹' Ioi t) := isOpen_Ioi.preimage hf
  have htCl : t ∈ closure (Ioo uIn t) := by rw [closure_Ioo hut.ne]; exact ⟨hut.le,le_rfl⟩
  obtain ⟨b,hbf,hbt⟩ := mem_closure_iff_nhds.mp htCl (f ⁻¹' Ioi t)
    (hOT.mem_nhds (hWidth t ⟨hut.le,le_rfl⟩))
  obtain ⟨w,htw,hw⟩ := exists_between (show t < f b from hbf)
  have hOpenR : IsOpen (O ∩ {p : ℝ × ℝ | t < p.2}) :=
    hO.inter (isOpen_lt continuous_const continuous_snd)
  have hSubR : O ∩ {p : ℝ × ℝ | t < p.2} ⊆ R :=
    fun p hp => ⟨hOD hp.1,(show t < p.2 from hp.2).le⟩
  have hIntR : (interior R).Nonempty := ⟨(b,w),
    hOpenR.subset_interior_iff.mpr hSubR ⟨⟨hbt.1,hbt.2,hbt.2.trans htw,hw⟩,htw⟩⟩
  exact ⟨uniqueDiffOn_convex hL hIntL,fun _ hp => GT03.mem_closure_interior_of_convex hL hIntL hp,
    uniqueDiffOn_convex hR hIntR,fun _ hp => GT03.mem_closure_interior_of_convex hR hIntR hp⟩

end CriticalCollapse.BnChainB
