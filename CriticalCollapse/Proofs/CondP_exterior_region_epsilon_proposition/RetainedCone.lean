module

public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import CriticalCollapse.Proofs.SmallB151.RegionIIGeom
public import CriticalCollapse.Proofs.B0.Regions
public import CriticalCollapse.Proofs.P66ExtB.RadialChart
public import CriticalCollapse.Proofs.RiiEps.BackgroundCarrier

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology DoubleNull B0

/-- On a closed outgoing segment, strict positivity of the within-domain
slope gives strict radial monotonicity, including at the endpoints. -/
theorem exteriorSlice_strictMono {D : Set (ℝ × ℝ)} {a L H : ℝ}
    {r : ℝ × ℝ → ℝ} (hr : DifferentiableOn ℝ r D)
    (hSeg : MapsTo (fun v : ℝ => (a,v)) (Icc L H) D)
    (hPos : ∀ v ∈ Icc L H, 0 < partialV D r (a,v)) :
    StrictMonoOn (fun v => r (a,v)) (Icc L H) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc L H)
    (hr.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hSeg)
  intro v hv
  change 0 < deriv (fun z => r (a,z)) v
  have hJ : Icc L H ∈ 𝓝 v := mem_of_superset (isOpen_interior.mem_nhds hv) interior_subset
  have hd := (hr (a,v) (hSeg (interior_subset hv))).hasFDerivWithinAt.comp_hasDerivWithinAt v
    ((hasDerivWithinAt_const v (Icc L H) a).prodMk (hasDerivWithinAt_id v (Icc L H))) hSeg
  have he : derivWithin (fun z => r (a,z)) (Icc L H) v = partialV D r (a,v) :=
    hd.derivWithin (uniqueDiffWithinAt_of_mem_nhds hJ)
  rw [← derivWithin_of_mem_nhds hJ, he]
  exact hPos v (interior_subset hv)

/-- A fixed radial margin at each end of the comparison interval absorbs
an O(ε) paired-radius error. The common-radius point is unique on the
background segment and may be found even when the perturbed radius at
zero falls below the background zero-label radius. -/
theorem exteriorRetainedCone_commonRadius
    {L H W B : ℝ} (hL : L < 0) (hW : 0 < W) (hWH : W < H) (hB : 0 < B)
    {R : ℝ → ℝ} (hR : ContinuousOn R (Icc L H)) (hmono : StrictMonoOn R (Icc L H)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ Rε : ℝ → ℝ,
      (∀ w ∈ Icc 0 W, |Rε w - R w| ≤ B * ε) →
      ∀ w ∈ Icc 0 W, ∃! v, v ∈ Icc L H ∧ Rε w = R v := by
  have hLH := hL.trans (hW.trans hWH)
  have h0 : (0 : ℝ) ∈ Icc L H := ⟨hL.le,(hW.trans hWH).le⟩
  have hLo : R L < R 0 := hmono ⟨le_rfl,hLH.le⟩ h0 hL
  have hHi : R W < R H := hmono ⟨(hL.trans hW).le,hWH.le⟩ ⟨hLH.le,le_rfl⟩ hWH
  let m := min (R 0 - R L) (R H - R W)
  have hm : 0 < m := lt_min (sub_pos.mpr hLo) (sub_pos.mpr hHi)
  refine ⟨m / B, div_pos hm hB, ?_⟩
  intro ε hε Rε hErr w hw
  have hSmall : B * ε < m := by
    rw [mul_comm]
    exact (lt_div_iff₀ hB).mp hε.2
  have hwJ : w ∈ Icc L H := ⟨hL.le.trans hw.1,hw.2.trans hWH.le⟩
  have hw0 := hmono.monotoneOn h0 hwJ hw.1
  have hwW := hmono.monotoneOn hwJ ⟨(hL.trans hW).le,hWH.le⟩ hw.2
  have he := abs_le.mp (hErr w hw)
  have hRange : Rε w ∈ Icc (R L) (R H) := by
    constructor
    · linarith only [min_le_left (R 0 - R L) (R H - R W), hSmall, hw0, he.1]
    · linarith only [min_le_right (R 0 - R L) (R H - R W), hSmall, hwW, he.2]
  rw [← hR.image_Icc_of_monotoneOn hLH.le hmono.monotoneOn] at hRange
  obtain ⟨v,hv,heq⟩ := hRange
  exact ⟨v,⟨hv,heq.symm⟩,fun z hz => hmono.injOn hz.1 hv (hz.2.symm.trans heq.symm)⟩

/-- The fixed exterior comparison interval has a common-radius point in
the actual frozen background carrier, including the Region II side of
its zero label. -/
theorem exteriorFrozenRetainedCone_commonRadius
    {n : ℕ} (hn : 1 ≤ n) {c Λ a V₀ W B : ℝ}
    (ha : a < 0) (hL : coordV n (vCurve c Λ a) < 0)
    (hW : 0 < W) (hWV : W < V₀) (hB : 0 < B)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (regionIIV n c Λ a ∪ regionExt a V₀) Ω r φ)
    (hr : ∀ p ∈ regionIIV n c Λ a ∪ regionExt a V₀,
      0 < partialV (regionIIV n c Λ a ∪ regionExt a V₀) r p) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ rε : ℝ × ℝ → ℝ,
      (∀ w ∈ Icc 0 W, |rε (a,w) - r (a,w)| ≤ B * ε) →
      ∀ w ∈ Icc 0 W, ∃! v, (a,v) ∈ regionIIV n c Λ a ∪ regionExt a V₀ ∧
        rε (a,w) = r (a,v) := by
  let D := regionIIV n c Λ a ∪ regionExt a V₀
  let L := coordV n (vCurve c Λ a)
  have hSlice (v : ℝ) : (a,v) ∈ D ↔ v ∈ Icc L V₀ := by
    constructor
    · rintro (h | h)
      · obtain ⟨_,_,hv,hv0⟩ := (SmallB151.regionIIV_iff hn c Λ a (a,v)).mp h
        exact ⟨hv,hv0.le.trans (hW.trans hWV).le⟩
      · exact ⟨hL.le.trans h.2.2.1,h.2.2.2⟩
    · intro hv
      rcases lt_or_ge v 0 with hv0 | hv0
      · exact Or.inl ((SmallB151.regionIIV_iff hn c Λ a (a,v)).mpr ⟨le_rfl,ha,hv.1,hv0⟩)
      · exact Or.inr ⟨le_rfl,ha,hv0,hv.2⟩
  have hMap : MapsTo (fun v : ℝ => (a,v)) (Icc L V₀) D := fun v hv => (hSlice v).mpr hv
  have hDiff := hs.2.2.2.1.differentiableOn (by norm_num)
  have hR : ContinuousOn (fun v => r (a,v)) (Icc L V₀) :=
    hDiff.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hMap
  obtain ⟨ε₀,hε₀,hRadius⟩ := exteriorRetainedCone_commonRadius hL hW hWV hB hR
    (exteriorSlice_strictMono hDiff hMap (fun v hv => hr _ (hMap hv)))
  refine ⟨ε₀,hε₀,fun ε hε rε hPair w hw => ?_⟩
  obtain ⟨v,hv,hUnique⟩ := hRadius ε hε (fun v => rε (a,v)) hPair w hw
  exact ⟨v,⟨(hSlice v).mpr hv.1,hv.2⟩,fun z hz => hUnique z ⟨(hSlice z).mp hz.1,hz.2⟩⟩

/-- The fixed incoming scalar profile in the convergence interface is
the trace of the corrected full-cone fields in radius coordinates. Its
first three derivatives admit a bound chosen before epsilon. -/
theorem exteriorIncoming_background_profile
    {n : ℕ} {Λ a V₀ W : ℝ} {center : ℝ → ℝ}
    (ha : a < 0) (hW : 0 < W) (hWV : W < V₀)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ)
    (hSlope : ∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) r p)
    (hr0 : r (a,b0VGamma n a) = 0) (hφ0 : φ (a,b0VGamma n a) = center a) :
    let J := Icc 0 (r (a,V₀))
    let f := RiiEps.backgroundConeData n a V₀ r φ
    ContDiffOn ℝ 3 f J ∧ f 0 = center a ∧
    0 < r (a,0) ∧ r (a,W) < r (a,V₀) ∧
    ∃ C > 0, r (a,V₀) ≤ C * |a| ∧
      ∀ j : ℕ, j ≤ 3 → ∀ ρ ∈ J, |iteratedDerivWithin j f J ρ| ≤ C := by
  intro J f
  let L := b0VGamma n a
  let I := Icc L V₀
  let R := fun v => r (a,v)
  let F := fun v => 2 * R v
  let D := b0P n a V₀
  have hL : L < 0 := b0Vchart_neg ha
  have hV := hW.trans hWV
  have hLV := hL.trans hV
  have hmap : MapsTo (fun v : ℝ => (a,v)) I D := fun _ hv => ⟨le_rfl,ha,hv.1,hv.2⟩
  have hR : ContDiffOn ℝ 4 R I := hs.2.2.2.1.comp (by fun_prop) hmap
  have hF : ContDiffOn ℝ 4 F I := contDiffOn_const.mul hR
  have hRp (v : ℝ) (hv : v ∈ I) : 0 < derivWithin R I v := by
    have hd := (hs.2.2.2.1.differentiableOn (by norm_num) (a,v) (hmap hv)).hasFDerivWithinAt
    have hDv := hd.comp_hasDerivWithinAt v
      ((hasDerivWithinAt_const v I a).prodMk (hasDerivWithinAt_id v I)) hmap
    change 0 < derivWithin (r ∘ Prod.mk a) I v
    rw [hDv.derivWithin (uniqueDiffOn_Icc hLV v hv)]
    exact hSlope _ (hmap hv)
  have hFp (v : ℝ) (hv : v ∈ I) : 0 < derivWithin F I v := by
    have hd := ((hR.differentiableOn (by norm_num) v hv).hasDerivWithinAt).const_mul 2
    rw [hd.derivWithin (uniqueDiffOn_Icc hLV v hv)]
    exact mul_pos (by norm_num) (hRp v hv)
  obtain ⟨_,_,hInv,hLeft,_,hInvReg⟩ := P66ExtB.radialChart_interval hLV hF hFp
  have h0F : F L = 0 := by simp [F,R,L,hr0]
  have h0Inv : Function.invFunOn F I 0 = L :=
    h0F ▸ hLeft (show L ∈ I from ⟨le_rfl,hLV.le⟩)
  have hScale : MapsTo (fun ρ : ℝ => 2 * ρ) J (Icc (F L) (F V₀)) := by
    intro ρ hρ
    rw [h0F]
    exact ⟨mul_nonneg (by norm_num) hρ.1, mul_le_mul_of_nonneg_left hρ.2 (by norm_num)⟩
  have hScalar := hs.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hf : ContDiffOn ℝ 3 f J :=
    (hScalar.comp (hInvReg.of_le (by norm_num)) hInv).comp (by fun_prop) hScale
  have hf0 : f 0 = center a := by
    change φ (a,Function.invFunOn F I (2 * 0)) = center a
    rw [mul_zero,h0Inv]
    exact hφ0
  have hMono := exteriorSlice_strictMono (hs.2.2.2.1.differentiableOn (by norm_num)) hmap
    (fun v hv => hSlope _ (hmap hv))
  have hR0 : 0 < R 0 := by
    exact lt_of_eq_of_lt hr0.symm (hMono ⟨le_rfl,hLV.le⟩ ⟨hL.le,hV.le⟩ hL)
  have hRW : R W < R V₀ := hMono ⟨(hL.trans hW).le,hWV.le⟩ ⟨hLV.le,le_rfl⟩ hWV
  have hRtop : 0 < R V₀ := hR0.trans (hMono ⟨hL.le,hV.le⟩ ⟨hLV.le,le_rfl⟩ hV)
  have hbnd (j : Fin 4) : ∃ M : ℝ, ∀ ρ ∈ J, |iteratedDerivWithin j.val f J ρ| ≤ M := by
    have hj : j.val ≤ 3 := by omega
    have hc := hf.continuousOn_iteratedDerivWithin (m := j.val) (by exact_mod_cast hj)
      (uniqueDiffOn_Icc hRtop)
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨M,fun ρ hρ => by simpa only [Real.norm_eq_abs] using hM ρ hρ⟩
  choose M hM using hbnd
  let C := 1 + R V₀ / |a| + ∑ j : Fin 4, max 0 (M j)
  have hSum : 0 ≤ ∑ j : Fin 4, max 0 (M j) := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hA : 0 < |a| := abs_pos.mpr ha.ne
  have hRat : 0 < R V₀ / |a| := div_pos hRtop hA
  refine ⟨hf,hf0,hR0,hRW,C,by dsimp [C]; linarith,?_,?_⟩
  · apply (div_le_iff₀ hA).mp
    dsimp [C]
    linarith
  · intro j hj ρ hρ
    let i : Fin 4 := ⟨j,by omega⟩
    have hi : max 0 (M i) ≤ ∑ z : Fin 4, max 0 (M z) :=
      Finset.single_le_sum (fun z _ => le_max_left (0 : ℝ) (M z)) (Finset.mem_univ i)
    exact (hM i ρ hρ).trans ((le_max_right _ _).trans (hi.trans (by dsimp [C]; linarith)))

/-- The retained-cone estimate transfers a paired scalar profile estimate
to equal radius using the background radial Lipschitz bound. -/
theorem exteriorRetainedCone_equalRadius_bound {J : Set ℝ}
    {F f : ℝ → ℝ} {Rε R : ℝ → ℝ} {w v ε B A : ℝ} {L : NNReal}
    (hf : LipschitzOnWith L f J) (hR : R w ∈ J) (hRε : Rε w ∈ J)
    (hEq : Rε w = R v) (hErr : |Rε w - R w| ≤ B * ε)
    (hPair : |F (Rε w) - f (R w)| ≤ A * ε) :
    |F (Rε w) - f (R v)| ≤ (A + (L : ℝ) * B) * ε := by
  have hL : |f (R w) - f (Rε w)| ≤ (L : ℝ) * |Rε w - R w| := by
    simpa only [Real.dist_eq, abs_sub_comm (R w) (Rε w)] using hf.dist_le_mul (R w) hR (Rε w) hRε
  rw [← hEq]
  calc
    |F (Rε w) - f (Rε w)| ≤ |F (Rε w) - f (R w)| + |f (R w) - f (Rε w)| :=
      abs_sub_le _ _ _
    _ ≤ A * ε + (L : ℝ) * (B * ε) :=
      add_le_add hPair (hL.trans (mul_le_mul_of_nonneg_left hErr L.coe_nonneg))
    _ = (A + (L : ℝ) * B) * ε := by ring

end CriticalCollapse.Cond
