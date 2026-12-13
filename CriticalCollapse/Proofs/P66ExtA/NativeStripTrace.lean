module

public import CriticalCollapse.Proofs.P66ExtA.NativePrescribedCoverage
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.P66ExtA

open Set DoubleNull Geom LocRi191

set_option autoImplicit false

/-- Proposition 6.6, TeX L.2789–2802 and STRIP2-CLOSE §4.6.
Attaining the upper-left corner of the second strip gives its full
closed pullback in the source outgoing coordinate. The same native
development supplies the lower radius trace and its tangential derivative
and attains the prescribed outgoing data in the strip chart. -/
theorem exteriorClosedStrip_of_native_corner
    {a b S V₀ lo W Λ : ℝ} (hab : a < b) (hlo : lo < 0) (hW : 0 < W)
    {F V H Hi : ℝ → ℝ}
    (hF : IsIncrDiffeoOn 4 F V (Icc S V₀) (Icc lo W))
    (hH : IsIncrDiffeoOn 4 H Hi (Icc S V₀) (Icc (H S) (H V₀)))
    (hVlo : V lo = S) (hb : b < H S)
    {c : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b (H V₀)) (dataM a b (H V₀)) centerLine c Ωd rd φd)
    (hCorner : (a,H (V 0)) ∈ d.domain)
    {G R Φ : ℝ → ℝ}
    (hData : ∀ v ∈ Icc S V₀, Ωd (b,H v)*derivWithin H (Icc S V₀) v = G v ∧
      rd (b,H v) = R v ∧ φd (b,H v) = Φ v) :
    let χ := H ∘ V
    let D := kR a b lo 0
    let Ω := outgoingChartLapse (Icc lo W) χ d.lapse
    let r := outgoingChartField χ d.radius
    let φ := outgoingChartField χ d.scalar
    MapsTo (fun p : ℝ × ℝ => (p.1,χ p.2)) D d.domain ∧
    IsDoubleNullSolution 3 Λ D Ω r φ ∧
    (∀ p ∈ D, 0 < r p) ∧
    (∀ w ∈ Icc lo 0, (r (b,w),Real.log (Ω (b,w)),φ (b,w)) =
      (R (V w),Real.log (G (V w)/derivWithin F (Icc S V₀) (V w)),Φ (V w))) ∧
    ∀ u ∈ Icc a b,
      r (u,lo) = d.radius (u,H S) ∧
      derivWithin (fun x => d.radius (x,H S)) (Icc a b) u =
        partialU d.domain d.radius (u,H S) := by
  intro χ D Ω r φ
  let I := Icc a b
  let J := Icc lo W
  let K := Icc (H S) (H V₀)
  let Q := kR a b (H S) (χ 0)
  have hχ : IsIncrDiffeoOn 4 χ (F ∘ Hi) J K := exteriorOutgoingChart_compose hF hH
  have hzero : (0 : ℝ) ∈ J := ⟨hlo.le,hW.le⟩
  have hχlo : χ lo = H S := congrArg H hVlo
  have hLow : H S < χ 0 :=
    hχlo ▸ hχ.strictMonoOn (show lo ∈ J from ⟨le_rfl,hlo.le.trans hW.le⟩) hzero hlo
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hLow)
  have hSub : Q ⊆ d.domain := by
    intro p hp
    exact d.past.2 (a,χ 0) hCorner p
      ⟨hp.1.1,hp.1.2,(hp.1.2.trans hb.le).trans hp.2.1,
        hp.2.2.trans (hχ.mapsTo hzero).2⟩ ⟨hp.1.1,hp.2.2⟩
  have hJ : Icc lo (0 : ℝ) ⊆ J := Icc_subset_Icc le_rfl hW.le
  have hMap : MapsTo (fun p : ℝ × ℝ => (p.1,χ p.2)) D Q := by
    intro p hp
    exact ⟨hp.1,(hχ.mapsTo (hJ hp.2)).1,
      hχ.strictMonoOn.monotoneOn (hJ hp.2) hzero hp.2.2⟩
  have hId : IsIncrDiffeoOn 4 (id : ℝ → ℝ) id I I :=
    ⟨ordConnected_Icc,ordConnected_Icc,
      ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩,
      fun _ h => h,fun _ h => h,fun _ _ => rfl,fun _ _ => rfl,
      contDiffOn_id,contDiffOn_id,fun _ _ _ _ h => h⟩
  have hChart : IsNullReparam 4 id id χ (F ∘ Hi) I I J K D Q := by
    refine ⟨hId,hχ,fun p hp => ⟨hp.1,hJ hp.2⟩,?_⟩
    ext p
    constructor
    · intro hp
      have hpK : p.2 ∈ K := ⟨hp.2.1,hp.2.2.trans (hχ.mapsTo hzero).2⟩
      let w := (F ∘ Hi) p.2
      have hw : w ∈ J := hχ.mapsTo_inv hpK
      have hχw : χ w = p.2 := hχ.rightInvOn hpK
      have hw0 : w ≤ 0 := by
        by_contra! hw0
        exact (not_lt_of_ge hp.2.2) (hχw ▸ hχ.strictMonoOn hzero hw hw0)
      exact ⟨(p.1,w),⟨hp.1,hw.1,hw0⟩,Prod.ext rfl hχw⟩
    · rintro ⟨p,hp,rfl⟩
      exact hMap hp
  have hS : IsDoubleNullSolution 3 Λ D Ω r φ := by
    apply (isDoubleNullSolution_reparam_iff (k := 3) hChart
      (fun _ _ => rfl) (fun _ _ => rfl) ?_).mp (Model2.isDoubleNullSolution_mono d.solution hSub hQ)
    intro p hp
    have hid := (hasDerivWithinAt_id p.1 I).derivWithin (uniqueDiffOn_Icc hab p.1 hp.1)
    change d.lapse (p.1,χ p.2) =
      d.lapse (p.1,χ p.2)*derivWithin χ J p.2/(derivWithin id I p.1*derivWithin χ J p.2)
    rw [hid,one_mul,mul_div_cancel_right₀ _ (hχ.derivWithin_pos (by norm_num) (hJ hp.2)).ne']
  refine ⟨fun _ hp => hSub (hMap hp),hS,?_,?_,?_⟩
  · intro p hp
    exact d.positive _ (hSub (hMap hp)) (ne_of_lt
      (hp.1.2.trans_lt (hb.trans_le (hMap hp).2.1)))
  · intro w hw
    have hData' (v : ℝ) (hv : v ∈ Icc S V₀) :
        d.lapse (b,H v)*derivWithin H (Icc S V₀) v = G v ∧
        d.radius (b,H v) = R v ∧ d.scalar (b,H v) = Φ v := by
      have hHv := hH.mapsTo hv
      have hp : (b,H v) ∈ dataM a b (H V₀) :=
        Or.inr ⟨rfl,hb.le.trans hHv.1,hHv.2⟩
      rw [d.data.1 hp,d.data.2.1 hp,d.data.2.2 hp]
      exact hData v hv
    obtain ⟨hΩ,hr,hφ⟩ := sourceChart_outgoingDatum_through_mixedChart hF hH hData' w (hJ hw)
    exact Prod.ext hr (Prod.ext (congrArg Real.log hΩ) hφ)
  · intro u hu
    have hp : (u,H S) ∈ Q := ⟨hu,le_rfl,hLow.le⟩
    have hDiff := d.solution.2.2.2.1.differentiableOn (by norm_num) (u,H S) (hSub hp)
    have hDiffQ := hDiff.mono hSub
    have hD := Calc.hasDerivWithinAt_slice_partialU
      (show H S ∈ Icc (H S) (χ 0) from hp.2) hDiffQ
    exact ⟨by change d.radius (u,χ lo) = _; rw [hχlo],
      (hD.derivWithin (uniqueDiffOn_Icc hab u hu)).trans
        (Model2.partialU_subset hSub hQ hp hDiff)⟩

/-- Proposition 6.6, TeX L.2779 and L.2816. The inverse of the full
closed-strip chart restricts to the inverse on the positive outgoing
interval, with the same endpoint values. -/
theorem exteriorPositiveChart_of_full_chart
    {S V₀ lo W : ℝ} (hS : S ≤ 0) (hV₀ : 0 < V₀)
    {F V : ℝ → ℝ}
    (hF : IsIncrDiffeoOn 4 F V (Icc S V₀) (Icc lo W))
    (hZero : F 0 = 0) (hTop : F V₀ = W) :
    IsIncrDiffeoOn 4 F V (Icc 0 V₀) (Icc 0 W) ∧ V 0 = 0 ∧ V W = V₀ := by
  have hOld : Icc (0 : ℝ) V₀ ⊆ Icc S V₀ := Icc_subset_Icc hS le_rfl
  have h0 : (0 : ℝ) ∈ Icc S V₀ := ⟨hS,hV₀.le⟩
  have hEnd : V₀ ∈ Icc S V₀ := ⟨hS.trans hV₀.le,le_rfl⟩
  have h0' : (0 : ℝ) ∈ Icc lo W := hZero ▸ hF.mapsTo h0
  have hW' : W ∈ Icc lo W := hTop ▸ hF.mapsTo hEnd
  have hNew : Icc (0 : ℝ) W ⊆ Icc lo W := Icc_subset_Icc h0'.1 le_rfl
  have hi0 : V 0 = 0 := by simpa only [hZero] using hF.leftInvOn h0
  have hiW : V W = V₀ := hTop ▸ hF.leftInvOn hEnd
  refine ⟨⟨ordConnected_Icc,ordConnected_Icc,
    ⟨0,⟨le_rfl,hV₀.le⟩,V₀,⟨hV₀.le,le_rfl⟩,hV₀.ne⟩,
    ?_,?_,fun _ hx => hF.leftInvOn (hOld hx),fun _ hx => hF.rightInvOn (hNew hx),
    hF.contDiffOn.mono hOld,hF.contDiffOn_inv.mono hNew,hF.strictMonoOn.mono hOld⟩,hi0,hiW⟩
  · intro v hv
    exact ⟨hZero ▸ hF.strictMonoOn.monotoneOn h0 (hOld hv) hv.1,
      hTop ▸ hF.strictMonoOn.monotoneOn (hOld hv) hEnd hv.2⟩
  · intro w hw
    exact ⟨hi0 ▸ hF.symm.strictMonoOn.monotoneOn h0' (hNew hw) hw.1,
      hiW ▸ hF.symm.strictMonoOn.monotoneOn (hNew hw) hW' hw.2⟩

/-- Graph node EXT-RECT (EXTE-CLOSE §2). The lower derivative bound
of the prescribed outgoing map gives the D6 half-width margin,
the unique original-coordinate inverse and the displacement estimate.
Attaining the natural-width corner in the mixed development then gives
coverage at that fixed cutoff by backward-past closure. -/
theorem exteriorCommonWidth_of_native_top_corner
    {a b V₀ W κ₁ : ℝ} (hb : b < 0) (hV₀ : 0 < V₀)
    (hκ₁ : κ₁ ∈ Ioc (0 : ℝ) 1)
    {F V H Hi : ℝ → ℝ}
    (hF : IsIncrDiffeoOn 4 F V (Icc 0 V₀) (Icc 0 W))
    (hFzero : F 0 = 0)
    (hSlope : ∀ v ∈ Icc 0 V₀, κ₁ ≤ derivWithin F (Icc 0 V₀) v)
    (hH : IsIncrDiffeoOn 4 H Hi (Icc 0 V₀) (Icc (H 0) (H V₀)))
    (hbH : b ≤ H 0)
    {Dbg Dε : Set (ℝ × ℝ)} (hBg : Ico a 0 ×ˢ Icc 0 V₀ ⊆ Dbg)
    (hPast : IsBPast (kM a b (H V₀)) Dε) (hTop : (a,H V₀) ∈ Dε) :
    let T := κ₁*V₀/2
    0 < T ∧ T < V₀ ∧ 2*T ≤ W ∧ T < W ∧
    kR a b 0 T ⊆ Dbg ∩ outgoingChartDomain (Icc a b) (Icc 0 W) (H ∘ V) Dε ∧
    MapsTo V (Icc 0 T) (Icc 0 V₀) ∧
    ∀ w ∈ Icc 0 T,
      (∃! v, v ∈ Icc 0 V₀ ∧ F v = w) ∧ |V w-w| ≤ (κ₁⁻¹+1)*w := by
  intro T
  have hReg := hF.contDiffOn.differentiableOn (by norm_num)
  have hDeriv (v : ℝ) (hv : v ∈ interior (Icc 0 V₀)) : κ₁ ≤ deriv F v := by
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hv)]
    exact hSlope v (interior_subset hv)
  have hLower (v : ℝ) (hv : v ∈ Icc 0 V₀) : κ₁*v ≤ F v := by
    simpa only [hFzero,sub_zero] using (convex_Icc (0 : ℝ) V₀).mul_sub_le_image_sub_of_le_deriv
      hF.contDiffOn.continuousOn (hReg.mono interior_subset) hDeriv
      0 ⟨le_rfl,hV₀.le⟩ v hv hv.1
  have hT : 0 < T := div_pos (mul_pos hκ₁.1 hV₀) two_pos
  have hTV : T < V₀ := by dsimp [T]; nlinarith [mul_le_of_le_one_left hV₀.le hκ₁.2]
  have hTW : 2*T ≤ W := by
    calc
      2*T = κ₁*V₀ := by dsimp [T]; ring
      _ ≤ F V₀ := hLower _ ⟨hV₀.le,le_rfl⟩
      _ ≤ W := (hF.mapsTo ⟨hV₀.le,le_rfl⟩).2
  have hStrict : T < W := by linarith
  have hMap : MapsTo V (Icc 0 T) (Icc 0 V₀) := fun _ hw =>
    hF.mapsTo_inv ⟨hw.1,hw.2.trans hStrict.le⟩
  refine ⟨hT,hTV,hTW,hStrict,?_,hMap,?_⟩
  · intro p hp
    have hpH := hH.mapsTo (hMap hp.2)
    exact ⟨hBg ⟨⟨hp.1.1,hp.1.2.trans_lt hb⟩,hp.2.1,hp.2.2.trans hTV.le⟩,
      ⟨⟨hp.1,hp.2.1,hp.2.2.trans hStrict.le⟩,hPast.2 _ hTop _
        ⟨hp.1.1,hp.1.2,hp.1.2.trans (hbH.trans hpH.1),hpH.2⟩ ⟨hp.1.1,hpH.2⟩⟩⟩
  · intro w hw
    have hv := hMap hw
    have hInv := hF.rightInvOn (show w ∈ Icc 0 W from ⟨hw.1,hw.2.trans hStrict.le⟩)
    refine ⟨⟨V w,⟨hv,hInv⟩,fun _ hx => hF.strictMonoOn.injOn hx.1 hv (hx.2.trans hInv.symm)⟩,?_⟩
    have hvw : κ₁ * V w ≤ w := (hLower _ hv).trans_eq hInv
    have hDiv : V w ≤ κ₁⁻¹*w := by
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ hκ₁.1).2 (by simpa only [mul_comm] using hvw)
    calc
      |V w-w| ≤ |V w|+|w| := abs_sub _ _
      _ = V w+w := by rw [abs_of_nonneg hv.1,abs_of_nonneg hw.1]
      _ ≤ κ₁⁻¹*w+w := add_le_add_left hDiv _
      _ = (κ₁⁻¹+1)*w := by ring

/-- EXTE-CLOSE §2 and D6-CUTOFFS. The coefficient used to define the
live D6 cutoff is strictly larger than the reciprocal of the coarse
P66 Jacobian constant. A lower derivative bound using the D6
coefficient is needed for the half-width margin in this proof. -/
theorem exteriorD6_coefficient_gt_coarse_jacobian
    {κ CE q : ℝ} (hκ : 0 < κ) (hCE : 0 < CE) (hq : q ≤ 1) :
    let A := max (max CE (4/κ)) 1
    let κ₁ := min 1 (κ/(2*CE))*(4 : ℝ)^(-(q+2))
    2*(128*A^2)⁻¹ ≤ κ₁ ∧ (128*A^2)⁻¹ < κ₁ := by
  intro A κ₁
  have hA₁ : 1 ≤ A := le_max_right _ _
  have hA : 0 < A := one_pos.trans_le hA₁
  have hCEA : CE ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hκA : 4 ≤ A*κ := (div_le_iff₀ hκ).mp
    ((le_max_right _ _).trans (le_max_left _ _))
  have hsquare : (1 : ℝ) ≤ A^2 := by nlinarith
  have hRatio : (A^2)⁻¹ ≤ min 1 (κ/(2*CE)) := by
    refine le_min ((inv_le_one₀ (by positivity)).2 hsquare) ?_
    rw [← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hMul := mul_le_mul_of_nonneg_right hκA hA.le
    have hCA := mul_le_mul_of_nonneg_right hCEA (sq_nonneg A)
    nlinarith
  have hPow : (1/64 : ℝ) ≤ (4 : ℝ)^(-(q+2)) := by
    calc
      _ = (4 : ℝ)^(-(3 : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_ofNat]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hBound : 2*(128*A^2)⁻¹ ≤ κ₁ := by
    calc
      _ = (A^2)⁻¹*(1/64) := by field_simp; ring
      _ ≤ _ := mul_le_mul hRatio hPow (by norm_num) (by positivity)
  exact ⟨hBound,(show (128*A^2)⁻¹ < 2*(128*A^2)⁻¹ from by
    have hPos : 0 < (128*A^2)⁻¹ := by positivity
    linarith).trans_le hBound⟩

end CriticalCollapse.P66ExtA
