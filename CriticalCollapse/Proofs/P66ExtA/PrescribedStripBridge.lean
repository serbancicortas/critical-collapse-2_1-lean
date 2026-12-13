module

public import CriticalCollapse.Proofs.P66ExtA.NativeStripTrace
public import CriticalCollapse.Proofs.C3xCont212.Collar
public import CriticalCollapse.Proofs.P66ExtA.IntegralCoordinate
public import CriticalCollapse.Proofs.Rrx294.RenormalizedLapse

@[expose] public section
namespace CriticalCollapse.P66ExtA

open Set DoubleNull GammaCe Geom LocRi191 C3xCont212

set_option autoImplicit false

/-- The negative-strip fields of STRIP2-CLOSE §4 are the restrictions of the
fields formed with the full outgoing coordinate in TeX L.2779. At the zero
endpoint the inverse and the lapse Jacobian use their closed-interval values. -/
theorem exteriorStrip_negativeChart_eq_full
    {a b S V₀ : ℝ} (hS : S < 0) (hTop : 0 < V₀)
    {F V K J g : ℝ → ℝ}
    (hFzero : F 0 = 0)
    (hF : IsIncrDiffeoOn 4 F V (Icc S V₀) (Icc (F S) (F V₀)))
    (hFderiv : ∀ v ∈ Icc S V₀, derivWithin F (Icc S V₀) v = g v)
    (hK : ∀ v, HasDerivAt K (J v) v)
    (Ω r φ : ℝ × ℝ → ℝ) :
    let vneg := Function.invFunOn F (Icc S 0)
    let χ := K ∘ V
    let D := Icc a b ×ˢ Icc (F S) 0
    EqOn vneg V (Icc (F S) 0) ∧
    EqOn (fun p : ℝ × ℝ => Ω (p.1,K (vneg p.2)) *
      derivWithin K (Icc S 0) (vneg p.2) * Real.exp (-Real.log (g (vneg p.2))))
      (outgoingChartLapse (Icc (F S) (F V₀)) χ Ω) D ∧
    EqOn (fun p : ℝ × ℝ => r (p.1,K (vneg p.2))) (outgoingChartField χ r) D ∧
    EqOn (fun p : ℝ × ℝ => φ (p.1,K (vneg p.2))) (outgoingChartField χ φ) D := by
  intro vneg χ D
  have h0 : (0 : ℝ) ∈ Icc S V₀ := ⟨hS.le,hTop.le⟩
  have hLow : F S < 0 := by
    rw [← hFzero]
    exact hF.strictMonoOn ⟨le_rfl,hS.le.trans hTop.le⟩ h0 hS
  have hHigh : 0 < F V₀ := by
    rw [← hFzero]
    exact hF.strictMonoOn h0 ⟨hS.le.trans hTop.le,le_rfl⟩ hTop
  have hNew : Icc (F S) (0 : ℝ) ⊆ Icc (F S) (F V₀) := Icc_subset_Icc le_rfl hHigh.le
  have hOld (w : ℝ) (hw : w ∈ Icc (F S) 0) : V w ∈ Icc S 0 := by
    have hV := hF.mapsTo_inv (hNew hw)
    refine ⟨hV.1,?_⟩
    by_contra! h
    exact (not_lt_of_ge hw.2) (by
      simpa only [hFzero,hF.rightInvOn (hNew hw)] using hF.strictMonoOn h0 hV h)
  have hEq : EqOn vneg V (Icc (F S) 0) := by
    intro w hw
    have hInv := (hF.strictMonoOn.injOn.mono (Icc_subset_Icc le_rfl hTop.le)).leftInvOn_invFunOn
      (hOld w hw)
    simpa only [vneg,hF.rightInvOn (hNew hw)] using hInv
  refine ⟨hEq,?_,fun p hp => by simp only [outgoingChartField,χ,Function.comp_apply,hEq hp.2],
    fun p hp => by simp only [outgoingChartField,χ,Function.comp_apply,hEq hp.2]⟩
  intro p hp
  have hw := hNew hp.2
  have hv := hF.mapsTo_inv hw
  have hDerivative := (hK (V p.2)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hS (V p.2) (hOld p.2 hp.2))
  have hComp : derivWithin χ (Icc (F S) (F V₀)) p.2 =
      J (V p.2) * derivWithin V (Icc (F S) (F V₀)) p.2 :=
    (((hK (V p.2)).hasDerivWithinAt (s := Icc S V₀)).comp p.2
      (hF.symm.hasDerivWithinAt (by norm_num) hw) hF.mapsTo_inv).derivWithin
        (hF.uniqueDiffOn' p.2 hw)
  have hInv := hF.derivWithin_inv_mul (by norm_num) hv
  rw [hF.rightInvOn hw,hFderiv _ hv] at hInv
  have hg : 0 < g (V p.2) := hFderiv _ hv ▸ hF.derivWithin_pos (by norm_num) hv
  have hInv' : derivWithin V (Icc (F S) (F V₀)) p.2 = (g (V p.2))⁻¹ := by
    simpa only [one_div] using (eq_div_iff hg.ne').2 hInv
  simp only [outgoingChartLapse,χ,Function.comp_apply,hEq hp.2] at *
  rw [hDerivative,hComp,hInv',Real.exp_neg,Real.exp_log hg,
    mul_assoc]


/-- A physical strip covered by the mixed development yields a (C^3)
solution in the literal source coordinate. Its outgoing data on the
closed negative strip agree with the same profiles on the positive
outgoing cone, including the lapse normalization of TeX L.2690.
The radius and scalar are pulled back by the inverse source integral. -/
theorem exteriorStrip_normalized_from_mixed
    {a b eps Λ vC S V₀ q : ℝ} (hab : a < b) (hb : b < 0)
    (hS : S < 0) (hTop : 0 < V₀)
    {B : NonCollapsingInteriorData b eps Λ}
    (E : NonCollapsingExteriorData B vC S V₀)
    {K Ki J c : ℝ → ℝ}
    (hK : IsIncrDiffeoOn 4 K Ki (Icc S V₀) (Icc (K S) (K V₀)))
    (hJ : ∀ v, HasDerivAt K (J v) v)
    (hbK : b < K S)
    {Ω r φ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b (K V₀))
      (dataM a b (K V₀)) centerLine c Ω r φ)
    (hStrip : MapsTo (fun p : ℝ × ℝ => (p.1,K p.2)) (Icc a b ×ˢ Icc S 0) d.domain)
    (hTrace : ∀ v ∈ Icc S V₀, d.lapse (b,K v)*J v = E.OmegaEpsSq (b,v) ∧
      d.radius (b,K v) = E.radius (b,v) ∧ d.scalar (b,K v) = (1-eps)*E.phi (b,v)) :
    let g := fun v => (2*|b|^q/(E.OmegaSq (b,v)/partialV E.domain E.radius (b,v)))^(eps*(2-eps))
    let F := fun v => ∫ t in (0 : ℝ)..v, g t
    let V := Function.invFunOn F (Icc S V₀)
    let χ := K ∘ V
    let D := Icc a b ×ˢ Icc (F S) 0
    let Ωw := outgoingChartLapse (Icc (F S) (F V₀)) χ d.lapse
    let rw := outgoingChartField χ d.radius
    let φw := outgoingChartField χ d.scalar
    F S < 0 ∧ 0 < F V₀ ∧ F 0 = 0 ∧
    IsIncrDiffeoOn 4 F V (Icc S V₀) (Icc (F S) (F V₀)) ∧
    (∀ v ∈ Icc S V₀, derivWithin F (Icc S V₀) v = g v) ∧
    MapsTo (fun p : ℝ × ℝ => (p.1,χ p.2)) D d.domain ∧
    IsDoubleNullSolution 3 Λ D Ωw rw φw ∧
    (∀ p ∈ D, 0 < rw p) ∧
    (∀ w ∈ Icc (F S) (F V₀),
      rw (b,w) = E.radius (b,V w) ∧
      Real.log (Ωw (b,w)) = -eps*q*(2-eps)*Real.log |b|+Real.log (E.OmegaSq (b,V w)) ∧
      φw (b,w) = (1-eps)*E.phi (b,V w)) := by
  intro g F V χ D Ωw rw φw
  have hb0 : 0 < |b| := abs_pos.mpr hb.ne
  have hLine : ContDiffOn ℝ 3 (fun v : ℝ => (b,v)) (Icc S V₀) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hΩ := E.solution.2.2.1.comp hLine E.cone
  have hslope :=
    (contDiffOn_partialV (n := 3) E.solution.2.2.2.1 E.solution.2.1).comp hLine E.cone
  have hΓ := hΩ.div hslope (fun v hv => (E.dRadius_pos v hv).ne')
  have hΓpos (v : ℝ) (hv : v ∈ Icc S V₀) :
      0 < E.OmegaSq (b,v)/partialV E.domain E.radius (b,v) :=
    div_pos (E.solution.2.2.2.2.2.1 _ (E.cone v hv)) (E.dRadius_pos v hv)
  have hBase (v : ℝ) (hv : v ∈ Icc S V₀) :
      0 < 2*|b|^q/(E.OmegaSq (b,v)/partialV E.domain E.radius (b,v)) :=
    div_pos (mul_pos two_pos (Real.rpow_pos_of_pos hb0 _)) (hΓpos v hv)
  have hg : ContDiffOn ℝ 3 g (Icc S V₀) :=
    (contDiffOn_const.div hΓ (fun v hv => (hΓpos v hv).ne')).rpow_const_of_ne
      (fun v hv => (hBase v hv).ne')
  have hgPos (v : ℝ) (hv : v ∈ Icc S V₀) : 0 < g v :=
    Real.rpow_pos_of_pos (hBase v hv) _
  obtain ⟨h0,hST,hImage,hF,hMap,hLeft,hRight,hV,hFirst,_⟩ :=
    integralCoordinate_chart hS.le hTop hg hgPos
  change F 0 = 0 at h0
  have hMono : StrictMonoOn F (Icc S V₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc S V₀) hF.continuousOn
    intro v hv
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hv),hFirst v (interior_subset hv)]
    exact hgPos v (interior_subset hv)
  have hFchart : IsIncrDiffeoOn 4 F V (Icc S V₀) (Icc (F S) (F V₀)) := by
    refine ⟨ordConnected_Icc,ordConnected_Icc,
      ⟨S,⟨le_rfl,hS.le.trans hTop.le⟩,V₀,⟨hS.le.trans hTop.le,le_rfl⟩,(hS.trans hTop).ne⟩,
      ?_,hMap,hLeft,hRight,hF,hV,hMono⟩
    intro v hv
    exact hImage ▸ mem_image_of_mem F hv
  have hZ : (0 : ℝ) ∈ Icc S V₀ := ⟨hS.le,hTop.le⟩
  have hlo : F S < 0 := h0 ▸ hMono ⟨le_rfl,hS.le.trans hTop.le⟩ hZ hS
  have hhi : 0 < F V₀ := h0 ▸ hMono hZ ⟨hS.le.trans hTop.le,le_rfl⟩ hTop
  have hV0 : V 0 = 0 := by
    have h := hLeft hZ
    change V (F 0) = 0 at h
    simpa only [h0] using h
  have hVlo : V (F S) = S := hLeft ⟨le_rfl,hS.le.trans hTop.le⟩
  have hCovered : (a,K (V 0)) ∈ d.domain :=
    hV0.symm ▸ hStrip (show (a,0) ∈ Icc a b ×ˢ Icc S 0 from
      ⟨⟨le_rfl,hab.le⟩,hS.le,le_rfl⟩)
  have hTrace' (v : ℝ) (hv : v ∈ Icc S V₀) :
      d.lapse (b,K v)*derivWithin K (Icc S V₀) v = E.OmegaEpsSq (b,v) ∧
      d.radius (b,K v) = E.radius (b,v) ∧ d.scalar (b,K v) = (1-eps)*E.phi (b,v) := by
    rw [(hJ v).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (hS.trans hTop) v hv)]
    exact hTrace v hv
  have hData (v : ℝ) (hv : v ∈ Icc S V₀) :
      Ω (b,K v)*derivWithin K (Icc S V₀) v = E.OmegaEpsSq (b,v) ∧
      r (b,K v) = E.radius (b,v) ∧ φ (b,K v) = (1-eps)*E.phi (b,v) := by
    have hKv := hK.mapsTo hv
    have hMem : (b,K v) ∈ dataM a b (K V₀) := Or.inr ⟨rfl,hbK.le.trans hKv.1,hKv.2⟩
    simpa only [d.data.1 hMem,d.data.2.1 hMem,d.data.2.2 hMem] using hTrace' v hv
  obtain ⟨hMaps,hSol,hPos,_,_⟩ := exteriorClosedStrip_of_native_corner
    hab hlo hhi hFchart hK hVlo hbK d hCovered hData
  refine ⟨hlo,hhi,h0,hFchart,hFirst,hMaps,hSol,hPos,?_⟩
  intro w hw
  have hv := hMap hw
  obtain ⟨hLapse,hr,hφ⟩ :=
    sourceChart_outgoingDatum_through_mixedChart hFchart hK hTrace' w hw
  have hN := Rrx294.rrP_actualLapseNormalization (a := q) E hv hb0
  change E.OmegaEpsSq (b,V w)/g (V w) = _ at hN
  rw [hFirst _ hv,hN] at hLapse
  have hO := E.solution.2.2.2.2.2.1 _ (E.cone (V w) hv)
  refine ⟨hr,?_,hφ⟩
  change Real.log (d.lapse (b,K (V w))*derivWithin χ (Icc (F S) (F V₀)) w) = _
  rw [hLapse,Real.log_mul (Real.rpow_pos_of_pos hb0 _).ne' hO.ne',Real.log_rpow hb0]
  ring


/-- The rectangle supplied by P52P/P52P-TOP with the normalized source
profiles extends the same mixed development that supplied the negative
strip. The proof compares the lapse derivatives within the two chart
intervals at the common edge before applying mixed maximality. -/
theorem exteriorStrip_glue_normalized_rectangle
    {a b S V₀ F₀ W Λ : ℝ} (hab : a < b) (hW : 0 < W) (hlo : F₀ < 0)
    (hV₀ : 0 < V₀) (hΛ : Λ < 0)
    {F V K Ki : ℝ → ℝ}
    (hF : IsIncrDiffeoOn 4 F V (Icc S V₀) (Icc F₀ W))
    (hTop : F V₀ = W) (hLeft : F S = F₀)
    (hS : S < 0) (hbK : b < K S)
    (hK : IsIncrDiffeoOn 4 K Ki (Icc S V₀) (Icc (K S) (K V₀)))
    {c : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b (K V₀)) (dataM a b (K V₀)) centerLine c Ω r φ)
    (hMax : IsMaximalBackwardDevelopment d)
    (hStrip : MapsTo (fun p : ℝ × ℝ => (p.1,K (V p.2)))
      (Icc a b ×ˢ Icc F₀ 0) d.domain)
    {X : ℝ → ℝ × ℝ × ℝ} :
    let χ := K ∘ V
    let XB := fun u =>
      (outgoingChartField χ d.radius (u,0),
        Real.log (outgoingChartLapse (Icc F₀ W) χ d.lapse (u,0)),
        outgoingChartField χ d.scalar (u,0))
    let data := rectangleDatum b XB X
    (∀ w ∈ Icc 0 W, X w =
      (outgoingChartField χ d.radius (b,w),
        Real.log (outgoingChartLapse (Icc F₀ W) χ d.lapse (b,w)),
        outgoingChartField χ d.scalar (b,w))) →
    ∀ e : BackwardDevelopment 2 Λ (kR a b 0 W) (dataR a b 0 W) ∅ (fun _ => 0)
        (fun p => Real.exp (data p).2.1) (fun p => (data p).1) (fun p => (data p).2.2),
      e.domain = kR a b 0 W →
      IsDoubleNullSolution 3 Λ (kR a b 0 W) e.lapse e.radius e.scalar →
      d.domain = kM a b (K V₀) ∧
      outgoingChartDomain (Icc a b) (Icc 0 W) χ d.domain = kR a b 0 W ∧
      ∀ p ∈ kR a b 0 W,
        e.lapse p = outgoingChartLapse (Icc 0 W) χ d.lapse p ∧
        e.radius p = outgoingChartField χ d.radius p ∧
        e.scalar p = outgoingChartField χ d.scalar p := by
  intro χ XB data hX e he hSolution
  have hFull : IsIncrDiffeoOn 4 χ (F ∘ Ki) (Icc F₀ W) (Icc (K S) (K V₀)) :=
    exteriorOutgoingChart_compose hF hK
  have hχW : χ W = K V₀ := by
    have ht := hF.leftInvOn (show V₀ ∈ Icc S V₀ from ⟨hS.le.trans hV₀.le,le_rfl⟩)
    simpa only [χ,Function.comp_apply,hTop] using congrArg K ht
  have hZero : (0 : ℝ) ∈ Icc F₀ W := ⟨hlo.le,hW.le⟩
  have hLow : F₀ ∈ Icc F₀ W := ⟨le_rfl,hlo.le.trans hW.le⟩
  have hχlo : χ F₀ = K S := congrArg K (hLeft ▸ hF.leftInvOn ⟨le_rfl,hS.le.trans hV₀.le⟩)
  have hχ0 : K S < χ 0 := hχlo ▸ hFull.strictMonoOn hLow hZero hlo
  have hRightSub : Icc (0 : ℝ) W ⊆ Icc F₀ W := Icc_subset_Icc hlo.le le_rfl
  have hχloLt : χ F₀ < χ 0 := hχlo.symm ▸ hχ0
  have hχ : IsIncrDiffeoOn 4 χ (F ∘ Ki) (Icc 0 W) (Icc (χ 0) (χ W)) := by
    rw [← hχW,← hχlo] at hFull
    refine ⟨ordConnected_Icc,ordConnected_Icc,
      ⟨0,⟨le_rfl,hW.le⟩,W,⟨hW.le,le_rfl⟩,hW.ne⟩,?_,?_,
      fun _ hw => hFull.leftInvOn (hRightSub hw),
      fun _ hv => hFull.rightInvOn (Icc_subset_Icc hχloLt.le le_rfl hv),
      hFull.contDiffOn.mono hRightSub,
      hFull.contDiffOn_inv.mono (Icc_subset_Icc hχloLt.le le_rfl),
      hFull.strictMonoOn.mono hRightSub⟩
    · intro w hw
      exact ⟨hFull.strictMonoOn.monotoneOn hZero (hRightSub hw) hw.1,
        (hFull.mapsTo (hRightSub hw)).2⟩
    · intro v hv
      have hs := Icc_subset_Icc hχloLt.le le_rfl hv
      have h0 := hFull.leftInvOn hZero
      exact ⟨h0 ▸ hFull.symm.strictMonoOn.monotoneOn
        ⟨hχloLt.le,hv.1.trans hv.2⟩ hs hv.1,(hFull.mapsTo_inv hs).2⟩
  have hDeriv (w : ℝ) (hw : w ∈ Icc 0 W) :
      derivWithin χ (Icc F₀ W) w = derivWithin χ (Icc 0 W) w :=
    ((hFull.hasDerivWithinAt (by norm_num) (hRightSub hw)).mono hRightSub).derivWithin
      (uniqueDiffOn_Icc hW w hw) |>.symm
  have hAttained : ∀ p ∈ dataR a b 0 W,
      e.lapse p = outgoingChartLapse (Icc 0 W) χ d.lapse p ∧
      e.radius p = outgoingChartField χ d.radius p ∧
      e.scalar p = outgoingChartField χ d.scalar p := by
    intro p hp
    have hu : p.1 ∈ Icc a b := hp.elim (fun h => h.1.symm ▸ ⟨hab.le,le_rfl⟩) And.left
    have hw : p.2 ∈ Icc 0 W := hp.elim And.right (fun h => h.2.symm ▸ ⟨le_rfl,hW.le⟩)
    have hLapseIn : 0 < d.lapse (p.1,χ p.2) := by
      rcases hp with ho | hi
      · have hMap := hχ.mapsTo hw
        have hd : (b,χ p.2) ∈ dataM a b (K V₀) :=
          Or.inr ⟨rfl,(hbK.trans hχ0).le.trans hMap.1,hχW ▸ hMap.2⟩
        exact ho.1.symm ▸ d.solution.2.2.2.2.2.1 _ (d.contains hd)
      · exact d.solution.2.2.2.2.2.1 _
          (hStrip ⟨hu,hi.2.symm ▸ ⟨hlo.le,le_rfl⟩⟩)
    have hLapse : 0 < outgoingChartLapse (Icc F₀ W) χ d.lapse p :=
      mul_pos hLapseIn (hFull.derivWithin_pos (by norm_num) (hRightSub hw))
    have hLapseEq : outgoingChartLapse (Icc F₀ W) χ d.lapse p =
        outgoingChartLapse (Icc 0 W) χ d.lapse p := by
      simp only [outgoingChartLapse,hDeriv _ hw]
    have hD : data p = (outgoingChartField χ d.radius p,
        Real.log (outgoingChartLapse (Icc F₀ W) χ d.lapse p), outgoingChartField χ d.scalar p) := by
      by_cases hpb : p.1 = b
      · have hpEq : (b,p.2) = p := Prod.ext hpb.symm rfl
        simpa only [data,rectangleDatum,hpb,ite_true,hpEq] using hX p.2 hw
      · have hp0 : p.2 = 0 := hp.elim (fun h => False.elim (hpb h.1)) And.right
        have hpEq : (p.1,0) = p := Prod.ext rfl hp0.symm
        simp only [data,rectangleDatum,hpb,ite_false,XB,hpEq]
    exact ⟨by simpa only [e.data.1 hp,hD] using (Real.exp_log hLapse).trans hLapseEq,
      by simp only [e.data.2.1 hp,hD],by simp only [e.data.2.2 hp,hD]⟩
  have hSeam := hStrip (show (a,0) ∈ Icc a b ×ˢ Icc F₀ 0 by
    exact ⟨⟨le_rfl,hab.le⟩,hlo.le,le_rfl⟩)
  have extend {top : ℝ}
      (d' : BackwardDevelopment 3 Λ (kM a b top) (dataM a b top) centerLine c Ω r φ)
      (hMax' : IsMaximalBackwardDevelopment d') (htop : χ W = top)
      (hSeam' : (a,χ 0) ∈ d'.domain)
      (hAttained' : ∀ p ∈ dataR a b 0 W,
        e.lapse p = outgoingChartLapse (Icc 0 W) χ d'.lapse p ∧
        e.radius p = outgoingChartField χ d'.radius p ∧ e.scalar p = outgoingChartField χ d'.scalar p) :
      d'.domain = kM a b top ∧
      outgoingChartDomain (Icc a b) (Icc 0 W) χ d'.domain = kR a b 0 W ∧
      ∀ p ∈ kR a b 0 W,
        e.lapse p = outgoingChartLapse (Icc 0 W) χ d'.lapse p ∧
        e.radius p = outgoingChartField χ d'.radius p ∧
        e.scalar p = outgoingChartField χ d'.scalar p := by
    subst top
    exact exteriorMaximalCoverage_through_outgoingChart hab hW hΛ hχ (hbK.trans hχ0)
      d' hMax' hSeam' hSolution (fun p hp => e.positive p (he.symm ▸ hp) (by simp)) hAttained'
  exact extend d hMax hχW hSeam hAttained

end CriticalCollapse.P66ExtA
