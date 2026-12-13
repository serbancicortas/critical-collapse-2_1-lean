module

public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart
public import CriticalCollapse.Proofs.Model2.Restrict
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

namespace CriticalCollapse.Cond

open Set EpsChainB DoubleNull

/-- The closure of a nonempty strict half-space cut of a closed convex
domain is its weak half-space cut. Points on the cut are approached
along segments to a point on the strict side. -/
theorem rrF1Ch_closeHalfspace
    {T : Set (ℝ × ℝ)} {L : (ℝ × ℝ) →L[ℝ] ℝ} {σ : ℝ}
    (hT : IsClosed T) (hConvex : Convex ℝ T)
    (hNonempty : (T ∩ L ⁻¹' Iio σ).Nonempty) :
    closure (T ∩ L ⁻¹' Iio σ) = T ∩ L ⁻¹' Iic σ := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ hp => ⟨hp.1, hp.2.le⟩)
      (hT.inter (isClosed_Iic.preimage L.continuous))
  · intro p hp
    obtain ⟨q, hq, hqSide⟩ := hNonempty
    let f := fun x : ℝ => (1-x) • p + x • q
    have hf : Continuous f :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have h0 : (0 : ℝ) ∈ closure (Ioc 0 1) := by
      rw [closure_Ioc zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    have hMap : MapsTo f (Ioc 0 1) (T ∩ L ⁻¹' Iio σ) := by
      intro x hx
      have ha : 0 ≤ 1-x := sub_nonneg.mpr hx.2
      refine ⟨hConvex hp.1 hq ha hx.1.le (sub_add_cancel 1 x), ?_⟩
      have hpSide : L p ≤ σ := hp.2
      change L q < σ at hqSide
      change L ((1-x) • p + x • q) < σ
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc
        (1-x)*L p + x*L q < (1-x)*σ + x*σ :=
          add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hpSide ha)
            (mul_lt_mul_of_pos_left hqSide hx.1)
        _ = σ := by ring
    have hEnd : f 0 = p := by simp [f]
    rw [← hEnd]
    exact hf.continuousAt.continuousWithinAt.mem_closure h0 hMap

/-- Unique within-domain derivatives on the closure of an open cut of
an interior-dense convex domain, including the case of an empty cut. -/
theorem rrF1Ch_closedCutUniqueDiff
    {T O : Set (ℝ × ℝ)}
    (hConvex : Convex ℝ T) (hDense : T ⊆ closure (interior T))
    (hOpen : IsOpen O) (hConvexO : Convex ℝ O) :
    UniqueDiffOn ℝ (closure (T ∩ O)) := by
  intro p hp
  rw [uniqueDiffWithinAt_closure]
  have hNonempty : (T ∩ O).Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty.mp hEmpty, closure_empty] at hp
    exact hp
  obtain ⟨q, hqT, hqO⟩ := hNonempty
  have hCl : q ∈ closure (interior T ∩ O) := hOpen.closure_inter ⟨hDense hqT, hqO⟩
  have hInt : (interior (T ∩ O)).Nonempty := by
    rw [interior_inter, hOpen.interior_eq]
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty.mp hEmpty, closure_empty] at hCl
    exact hCl
  exact uniqueDiffWithinAt_convex (hConvex.inter hConvexO) hInt hp

/-- Closing a physical side commutes with passing to the negative power
chart. Both closures lie strictly in the negative outgoing half-plane. -/
theorem rrF1Ch_powerImageClosure
    {b cap : ℝ} {S : Set (ℝ × ℝ)}
    (hb : 0 < b) (hc : cap < 0) (hS : ∀ p ∈ S, p.2 ≤ cap) :
    let P := fun p : ℝ × ℝ => (p.1, negativePowerChart b p.2)
    P '' closure S = closure (P '' S) := by
  intro P
  let w := fun q : ℝ × ℝ => (q.1, negativePowerChart b⁻¹ q.2)
  have g := negativePowerChart_diffeomorphism hb 1
  have hSource : ∀ p ∈ closure S, p.2 ≤ cap :=
    closure_minimal hS (isClosed_le continuous_snd continuous_const)
  have hChartBound : ∀ q ∈ P '' S, q.2 ≤ negativePowerChart b cap := by
    rintro q ⟨p, hp, rfl⟩
    exact g.strictMonoOn.monotoneOn ((hS p hp).trans_lt hc) hc (hS p hp)
  have hImage : ∀ q ∈ closure (P '' S), q.2 ≤ negativePowerChart b cap :=
    closure_minimal hChartBound (isClosed_le continuous_snd continuous_const)
  have hImgNeg : ∀ q ∈ closure (P '' S), q.2 < 0 :=
    fun q hq => (hImage q hq).trans_lt (g.mapsTo hc)
  have hP : ContinuousOn P (closure S) :=
    continuous_fst.continuousOn.prodMk
      (g.contDiffOn.continuousOn.comp continuous_snd.continuousOn
        (fun p hp => (hSource p hp).trans_lt hc))
  have hw : ContinuousOn w (closure (P '' S)) :=
    continuous_fst.continuousOn.prodMk
      (g.contDiffOn_inv.continuousOn.comp continuous_snd.continuousOn hImgNeg)
  refine Subset.antisymm hP.image_closure ?_
  intro q hq
  have hwImage : w '' (P '' S) ⊆ S := by
    rintro p ⟨_, ⟨p₀, hp₀, rfl⟩, rfl⟩
    have heq : w (P p₀) = p₀ := Prod.ext rfl (g.leftInvOn ((hS p₀ hp₀).trans_lt hc))
    rw [heq]
    exact hp₀
  have hPre : w q ∈ closure S := closure_mono hwImage (hw.image_closure (mem_image_of_mem w hq))
  exact ⟨w q, hPre, Prod.ext rfl (g.rightInvOn (hImgNeg q hq))⟩

/-- The power-chart solution restricts to either closed physical side
after taking its image. The calculation uses the corresponding
strict outgoing cut, including an empty left side. -/
theorem rrF1Ch_solutionOnClosedPowerSide
    {b cap t Λ : ℝ} {S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hb : 0 < b) (hc : cap < 0) (ht : t < 0) (hS : ∀ p ∈ S, p.2 ≤ cap)
    (right : Bool) :
    let P := fun p : ℝ × ℝ => (p.1, negativePowerChart b p.2)
    let T := P '' S
    let σ := negativePowerChart b t
    let S₀ := S ∩ Prod.snd ⁻¹' (if right then Ioi t else Iio t)
    let O := Prod.snd ⁻¹' (if right then Ioi σ else Iio σ)
    IsClosed T → Convex ℝ T → T ⊆ closure (interior T) →
      IsDoubleNullSolution 3 Λ T Ω r φ →
      P '' closure S₀ = closure (T ∩ O) ∧
        IsDoubleNullSolution 3 Λ (P '' closure S₀) Ω r φ := by
  intro P T σ S₀ O hT hConvex hDense hSol
  have hMono := (negativePowerChart_diffeomorphism hb 1).strictMonoOn
  have hSide (p : ℝ × ℝ) (hp : p ∈ S) :
      p.2 ∈ (if right then Ioi t else Iio t) ↔ P p ∈ O := by
    have hpNeg := (hS p hp).trans_lt hc
    cases right
    · exact (hMono.lt_iff_lt hpNeg ht).symm
    · exact (hMono.lt_iff_lt ht hpNeg).symm
  have hImage : P '' S₀ = T ∩ O := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp.1, rfl⟩, (hSide p hp.1).mp hp.2⟩
    · rintro ⟨⟨p, hp, rfl⟩, hs⟩
      exact ⟨p, ⟨hp, (hSide p hp).mpr hs⟩, rfl⟩
  have hClosed : P '' closure S₀ = closure (T ∩ O) :=
    (rrF1Ch_powerImageClosure hb hc (fun p hp => hS p hp.1)).trans (congrArg closure hImage)
  have hOpen : IsOpen O := by
    cases right
    · exact isOpen_Iio.preimage continuous_snd
    · exact isOpen_Ioi.preimage continuous_snd
  have hConvexO : Convex ℝ O := by
    cases right
    · exact (convex_Iio σ).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
    · exact (convex_Ioi σ).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  exact ⟨hClosed, hClosed.symm ▸
    Model2.isDoubleNullSolution_mono hSol (closure_minimal inter_subset_left hT)
      (rrF1Ch_closedCutUniqueDiff hConvex hDense hOpen hConvexO)⟩

end CriticalCollapse.Cond
