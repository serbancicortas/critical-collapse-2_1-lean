module

public import CriticalCollapse.Proofs.P66ExtA.NativePrescribedCoverage
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Geom LocRi191 P66ExtA

/-- The radius wave equation propagates a positive outgoing slope
from the terminal edge on the whole closed rectangle. -/
theorem exteriorRectangle_partialV_pos {Λ a b lo hi : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0)
    (hs : IsDoubleNullSolution 3 Λ (kR a b lo hi) Ω r φ)
    (hr : ∀ p ∈ kR a b lo hi, 0 ≤ r p)
    (hEdge : ∀ w ∈ Icc lo hi, 0 < partialV (kR a b lo hi) r (b,w)) :
    ∀ p ∈ kR a b lo hi, 0 < partialV (kR a b lo hi) r p := by
  let P := kR a b lo hi
  have hV : ContDiffOn ℝ 3 (partialV P r) P :=
    Calc.contDiffOn_partialV hs.2.1 hs.2.2.2.1
  rintro ⟨u,w⟩ ⟨hu,hw⟩
  have hmap : MapsTo (fun t : ℝ => (t,w)) (Icc a b) P := fun t ht => ⟨ht,hw⟩
  have hderiv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => partialV P r (s,w))
        (partialU P (partialV P r) (t,w)) (Icc a b) t := by
    unfold partialU
    exact ((hV.differentiableOn (by norm_num)) _ (hmap ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivAt_id t).hasDerivWithinAt.prodMk (hasDerivWithinAt_const t _ w)) hmap
  have hanti : AntitoneOn (fun t => partialV P r (t,w)) (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hderiv t ht).continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).mono interior_subset)
    intro t ht
    have hp := hmap (interior_subset ht)
    have hwave := (hs.2.2.2.2.2.2 (t,w) hp).2.1
    have hsign : Λ * Ω (t,w) * r (t,w) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hΛ.le (hs.2.2.2.2.2.1 _ hp).le) (hr _ hp)
    linarith only [hwave, hsign]
  exact (hEdge w hw).trans_le (hanti hu ⟨hu.1.trans hu.2,le_rfl⟩ hu.2)

/-- A single attained mixed development pulls back to the full rectangle
through the prescribed seam. The pullback includes its outgoing data and
uses the same lapse on both sides of the zero label. -/
theorem exteriorFullRectangle_of_mixed
    {Λ a b S V₀ : ℝ} (hΛ : Λ < 0) (hab : a < b) (hSV : S < V₀)
    {T Ti K Ki : ℝ → ℝ}
    (hT : IsIncrDiffeoOn 4 T Ti (Icc S V₀) (Icc (T S) (T V₀)))
    (hK : IsIncrDiffeoOn 4 K Ki (Icc S V₀) (Icc (K S) (K V₀)))
    (hb : b < K S)
    {center : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b (K V₀)) (dataM a b (K V₀))
      centerLine center Ωd rd φd)
    (hDomain : d.domain = kM a b (K V₀))
    {R F G : ℝ → ℝ}
    (hData : ∀ v ∈ Icc S V₀,
      d.lapse (b,K v) * derivWithin K (Icc S V₀) v = G v ∧
      d.radius (b,K v) = R v ∧ d.scalar (b,K v) = F v)
    (hR : DifferentiableOn ℝ R (Icc S V₀))
    (hRV : ∀ v ∈ Icc S V₀, 0 < derivWithin R (Icc S V₀) v) :
    let P := kR a b (T S) (T V₀)
    let J := Icc (T S) (T V₀)
    let χ := K ∘ Ti
    let Ω := outgoingChartLapse J χ d.lapse
    let r := outgoingChartField χ d.radius
    let φ := outgoingChartField χ d.scalar
    IsDoubleNullSolution 3 Λ P Ω r φ ∧
    (∀ p ∈ P, 0 < r p ∧ 0 < partialV P r p) ∧
    (∀ u ∈ Icc a b, r (u,T S) = d.radius (u,K S) ∧
      φ (u,T S) = d.scalar (u,K S) ∧
      Ω (u,T S) * derivWithin T (Icc S V₀) S =
        d.lapse (u,K S) * derivWithin K (Icc S V₀) S) ∧
    (∀ v ∈ Icc S V₀, r (b,T v) = R v ∧ φ (b,T v) = F v ∧
      Ω (b,T v) = G v / derivWithin T (Icc S V₀) v) := by
  intro P J χ Ω r φ
  let I := Icc a b
  let J' := Icc (K S) (K V₀)
  let Q := kR a b (K S) (K V₀)
  have hχ : IsIncrDiffeoOn 4 χ (T ∘ Ki) J J' := exteriorOutgoingChart_compose hT hK
  have hV₀ : V₀ ∈ Icc S V₀ := ⟨hSV.le,le_rfl⟩
  have hS : S ∈ Icc S V₀ := ⟨le_rfl,hSV.le⟩
  have hQD : Q ⊆ d.domain := by
    rw [hDomain]
    exact fun p hp => ⟨hp.1.1,hp.1.2,hp.1.2.trans (hb.le.trans hp.2.1),hp.2.2⟩
  have hQ : UniqueDiffOn ℝ Q :=
    (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc (hK.strictMonoOn hS hV₀ hSV))
  have hId : IsIncrDiffeoOn 4 (id : ℝ → ℝ) id I I :=
    ⟨ordConnected_Icc,ordConnected_Icc,⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩,
      fun _ h => h,fun _ h => h,fun _ _ => rfl,fun _ _ => rfl,
      contDiffOn_id,contDiffOn_id,fun _ _ _ _ h => h⟩
  have hChart : IsNullReparam 4 id id χ (T ∘ Ki) I I J J' P Q := by
    refine ⟨hId,hχ,Subset.rfl,?_⟩
    ext p
    constructor
    · intro hp
      exact ⟨(p.1,(T ∘ Ki) p.2),⟨hp.1,hχ.mapsTo_inv hp.2⟩,
        Prod.ext rfl (hχ.rightInvOn hp.2)⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨hp.1,hχ.mapsTo hp.2⟩
  have hs : IsDoubleNullSolution 3 Λ P Ω r φ := by
    apply (isDoubleNullSolution_reparam_iff (k := 3) hChart
      (fun _ _ => rfl) (fun _ _ => rfl) ?_).mp
      (Model2.isDoubleNullSolution_mono d.solution hQD hQ)
    intro p hp
    have hid := (hasDerivWithinAt_id p.1 I).derivWithin (uniqueDiffOn_Icc hab p.1 hp.1)
    change d.lapse (p.1,χ p.2) =
      d.lapse (p.1,χ p.2)*derivWithin χ J p.2/(derivWithin id I p.1*derivWithin χ J p.2)
    rw [hid,one_mul,mul_div_cancel_right₀ _ (hχ.derivWithin_pos (by norm_num) hp.2).ne']
  have hPos (p : ℝ × ℝ) (hp : p ∈ P) : 0 < r p :=
    d.positive _ (hQD ⟨hp.1,hχ.mapsTo hp.2⟩)
      (ne_of_lt (hp.1.2.trans_lt (hb.trans_le (hχ.mapsTo hp.2).1)))
  have hAttained (v : ℝ) (hv : v ∈ Icc S V₀) :
      r (b,T v) = R v ∧ φ (b,T v) = F v ∧
      Ω (b,T v) = G v / derivWithin T (Icc S V₀) v := by
    obtain ⟨hΩ,hr,hφ⟩ := sourceChart_outgoingDatum_through_mixedChart hT hK hData (T v) (hT.mapsTo hv)
    change d.radius (b, K (Ti (T v))) = R v ∧ d.scalar (b, K (Ti (T v))) = F v ∧
      d.lapse (b, K (Ti (T v))) * derivWithin χ J (T v) = _
    rw [hT.leftInvOn hv] at hΩ hr hφ
    rw [hT.leftInvOn hv]
    exact ⟨hr,hφ,hΩ⟩
  have hMap : MapsTo (fun v : ℝ => (b,T v)) (Icc S V₀) P :=
    fun v hv => ⟨⟨hab.le,le_rfl⟩,hT.mapsTo hv⟩
  have hEdge (w : ℝ) (hw : w ∈ J) : 0 < partialV P r (b,w) := by
    let v := Ti w
    have hv : v ∈ Icc S V₀ := hT.mapsTo_inv hw
    have hTw : T v = w := hT.rightInvOn hw
    have hDer := (hT.contDiffOn.differentiableOn (by norm_num) v hv).hasDerivWithinAt
    have hrDer := (hs.2.2.2.1.differentiableOn (by norm_num) (b,T v) (hMap hv)).hasFDerivWithinAt
    have hr' := hrDer.comp_hasDerivWithinAt v
      ((hasDerivWithinAt_const v (Icc S V₀) b).prodMk hDer) hMap
    have hEq := (uniqueDiffOn_Icc hSV v hv).eq_deriv _ hr'
      ((hR v hv).hasDerivWithinAt.congr (fun z hz => (hAttained z hz).1) (hAttained v hv).1)
    rw [show (0,derivWithin T (Icc S V₀) v) =
      derivWithin T (Icc S V₀) v • ((0,1) : ℝ × ℝ) by simp] at hEq
    have hEq' : derivWithin T (Icc S V₀) v * partialV P r (b,T v) =
        derivWithin R (Icc S V₀) v := by
      simpa only [partialV,ContinuousLinearMap.map_smul,smul_eq_mul] using hEq
    rw [hTw] at hEq'
    exact (mul_pos_iff_of_pos_left (hT.derivWithin_pos (by norm_num) hv)).mp
      (hEq' ▸ hRV v hv)
  refine ⟨hs, fun p hp => ⟨hPos p hp,
    exteriorRectangle_partialV_pos hΛ hs (fun q hq => (hPos q hq).le) hEdge p hp⟩, ?_, hAttained⟩
  intro u hu
  have hTS := hT.mapsTo hS
  have hLo : χ (T S) = K S := congrArg K (hT.leftInvOn hS)
  have hDer : HasDerivWithinAt K (derivWithin K (Icc S V₀) S) (Icc S V₀) (Ti (T S)) := by
    rw [hT.leftInvOn hS]
    exact (hK.contDiffOn.differentiableOn (by norm_num) S hS).hasDerivWithinAt
  have hDinv := (hT.contDiffOn_inv.differentiableOn (by norm_num) (T S) hTS).hasDerivWithinAt
  have hDχ : HasDerivWithinAt χ
      (derivWithin K (Icc S V₀) S * derivWithin Ti J (T S)) J (T S) := by
    exact hDer.comp _ hDinv hT.mapsTo_inv
  have hD := hDχ.derivWithin (uniqueDiffOn_Icc (hT.strictMonoOn hS hV₀ hSV) _ hTS)
  have hInv := hT.derivWithin_inv_mul (by norm_num) hS
  refine ⟨congrArg (fun v => d.radius (u,v)) hLo,congrArg (fun v => d.scalar (u,v)) hLo,?_⟩
  change (d.lapse (u,χ (T S)) * derivWithin χ J (T S)) * derivWithin T (Icc S V₀) S = _
  change derivWithin Ti J (T S) * derivWithin T (Icc S V₀) S = 1 at hInv
  rw [hLo,hD,mul_assoc (d.lapse (u,K S)),mul_assoc _ (derivWithin Ti J (T S)),hInv,mul_one]

end CriticalCollapse.Cond
