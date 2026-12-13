module

public import CriticalCollapse.Proofs.P66ExtA.NativeExteriorCoverage
public import CriticalCollapse.Proofs.P66ExtA.PerturbedStripCoordinate

@[expose] public section

namespace CriticalCollapse.P66ExtA

open Set DoubleNull Geom LocRi191 C3xCont212

set_option autoImplicit false

/-- Two increasing outgoing charts on the same old-coordinate interval
give an increasing diffeomorphism between their closed images. -/
theorem exteriorOutgoingChart_compose
    {m : ℕ} {F V H Hi : ℝ → ℝ} {I J K : Set ℝ}
    (hF : IsIncrDiffeoOn m F V I J) (hH : IsIncrDiffeoOn m H Hi I K) :
    IsIncrDiffeoOn m (H ∘ V) (F ∘ Hi) J K := by
  refine ⟨hF.ordConnected', hH.ordConnected', hF.nontrivial',
    hH.mapsTo.comp hF.mapsTo_inv, hF.mapsTo.comp hH.mapsTo_inv, ?_, ?_,
    hH.contDiffOn.comp hF.contDiffOn_inv hF.mapsTo_inv,
    hF.contDiffOn.comp hH.contDiffOn_inv hH.mapsTo_inv,
    hH.strictMonoOn.comp hF.symm.strictMonoOn hF.mapsTo_inv⟩
  · intro w hw
    change F (Hi (H (V w))) = w
    rw [hH.leftInvOn (hF.mapsTo_inv hw), hF.rightInvOn hw]
  · intro w hw
    change H (V (F (Hi w))) = w
    rw [hF.leftInvOn (hH.mapsTo_inv hw), hH.rightInvOn hw]

/-- Identify the characteristic rectangle with the original maximal
mixed development using the prescribed data in old coordinates. The
old lapse is a density and the radius and scalar are composed as
functions. The mixed-chart pullback is used for both characteristic
edges and for the full-width conclusion. -/
theorem exteriorMaximalCoverage_from_prescribedOldDatum
    {a b V₀ W Λ : ℝ} (hab : a < b) (hW : 0 < W) (hΛ : Λ < 0)
    {F V H Hi : ℝ → ℝ}
    (hF : IsIncrDiffeoOn 4 F V (Icc 0 V₀) (Icc 0 W))
    (hH : IsIncrDiffeoOn 4 H Hi (Icc 0 V₀) (Icc (H 0) (H V₀)))
    (hVzero : V 0 = 0) (hVtop : V W = V₀) (hb : b < H 0)
    {c : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b (H V₀)) (dataM a b (H V₀)) centerLine c Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d) (hSeam : (a,H 0) ∈ d.domain)
    {G R Φ : ℝ → ℝ}
    (hData : ∀ v ∈ Icc 0 V₀, Ωd (b,H v)*derivWithin H (Icc 0 V₀) v = G v ∧
      rd (b,H v) = R v ∧ φd (b,H v) = Φ v) :
    let χ := H ∘ V
    let inTrace := fun u =>
      (outgoingChartField χ d.radius (u,0), Real.log (outgoingChartLapse (Icc 0 W) χ d.lapse (u,0)),
        outgoingChartField χ d.scalar (u,0))
    let X := fun w => (R (V w), Real.log (G (V w)/derivWithin F (Icc 0 V₀) (V w)), Φ (V w))
    let data := rectangleDatum b inTrace X
    ∀ e : BackwardDevelopment 2 Λ (kR a b 0 W) (dataR a b 0 W) ∅ (fun _ => 0)
        (fun p => Real.exp (data p).2.1) (fun p => (data p).1) (fun p => (data p).2.2),
      e.domain = kR a b 0 W →
      IsDoubleNullSolution 3 Λ (kR a b 0 W) e.lapse e.radius e.scalar →
      d.domain = kM a b (H V₀) ∧
      outgoingChartDomain (Icc a b) (Icc 0 W) χ d.domain = kR a b 0 W ∧
      ∀ p ∈ kR a b 0 W,
        e.lapse p = outgoingChartLapse (Icc 0 W) χ d.lapse p ∧
        e.radius p = outgoingChartField χ d.radius p ∧ e.scalar p = outgoingChartField χ d.scalar p := by
  intro χ inTrace X data e he hSolution
  have hχ := exteriorOutgoingChart_compose hF hH
  have hχ0 : χ 0 = H 0 := congrArg H hVzero
  have hχW : χ W = H V₀ := congrArg H hVtop
  have hX : ∀ w ∈ Icc 0 W,
      X w = (outgoingChartField χ rd (b,w), Real.log (outgoingChartLapse (Icc 0 W) χ Ωd (b,w)),
        outgoingChartField χ φd (b,w)) := by
    intro w hw
    obtain ⟨hLapse, hRadius, hScalar⟩ := sourceChart_outgoingDatum_through_mixedChart hF hH hData w hw
    exact Prod.ext hRadius.symm (Prod.ext (congrArg Real.log hLapse.symm) hScalar.symm)
  have transport {B : ℝ}
      (d' : BackwardDevelopment 3 Λ (kM a b B) (dataM a b B) centerLine c Ωd rd φd)
      (hmax' : IsMaximalBackwardDevelopment d') (htop : χ W = B)
      (hSeam' : (a,χ 0) ∈ d'.domain)
      (hTrace : ∀ u, d'.lapse (u,χ 0) = d.lapse (u,χ 0) ∧
        d'.radius (u,χ 0) = d.radius (u,χ 0) ∧ d'.scalar (u,χ 0) = d.scalar (u,χ 0)) :
      d'.domain = kM a b B ∧
      outgoingChartDomain (Icc a b) (Icc 0 W) χ d'.domain = kR a b 0 W ∧
      ∀ p ∈ kR a b 0 W,
        e.lapse p = outgoingChartLapse (Icc 0 W) χ d'.lapse p ∧
        e.radius p = outgoingChartField χ d'.radius p ∧
        e.scalar p = outgoingChartField χ d'.scalar p := by
    subst B
    have hχ' : IsIncrDiffeoOn 4 χ (F ∘ Hi) (Icc 0 W) (Icc (χ 0) (χ W)) := by
      rwa [hχ0,hχW]
    exact exteriorMaximalCoverage_through_outgoingChart hab hW hΛ hχ'
      (hχ0.symm ▸ hb) d' hmax' hSeam' hSolution
      (fun p hp => e.positive p (he.symm ▸ hp) (by simp)) (by
        intro p hp
        have hE := And.intro (e.data.1 hp) (And.intro (e.data.2.1 hp) (e.data.2.2 hp))
        by_cases hp₁ : p.1 = b
        · have hp₂ : p.2 ∈ Icc 0 W := hp.elim And.right (fun h => h.2.symm ▸ ⟨le_rfl,hW.le⟩)
          have hv := hχ'.mapsTo hp₂
          have hD : (b,χ p.2) ∈ dataM a b (χ W) := Or.inr ⟨rfl,hb.le.trans (hχ0 ▸ hv.1),hv.2⟩
          have hPos : 0 < Ωd (b,χ p.2)*derivWithin χ (Icc 0 W) p.2 :=
            mul_pos (d'.data.1 hD ▸ d'.solution.2.2.2.2.2.1 _ (d'.contains hD))
              (hχ'.derivWithin_pos (by norm_num) hp₂)
          simpa only [data,rectangleDatum,hp₁,ite_true,hX _ hp₂,Real.exp_log hPos,
            outgoingChartField,outgoingChartLapse,d'.data.1 hD,d'.data.2.1 hD,d'.data.2.2 hD] using hE
        · have hin : p.1 ∈ Icc a b ∧ p.2 = 0 :=
            hp.elim (fun h => False.elim (hp₁ h.1)) id
          have hWidth := hχ'.strictMonoOn ⟨le_rfl,hW.le⟩ ⟨hW.le,le_rfl⟩ hW
          have hD := d'.past.2 (a,χ 0) hSeam' (p.1,χ 0)
            ⟨hin.1.1,hin.1.2,hin.1.2.trans (hχ0.symm ▸ hb.le),hWidth.le⟩ ⟨hin.1.1,le_rfl⟩
          obtain ⟨hΩ, hr, hφ⟩ := hTrace p.1
          have hPos : 0 < d.lapse (p.1,χ 0)*derivWithin χ (Icc 0 W) 0 :=
            mul_pos (hΩ ▸ d'.solution.2.2.2.2.2.1 _ hD)
              (hχ'.derivWithin_pos (by norm_num) ⟨le_rfl,hW.le⟩)
          simpa only [data,rectangleDatum,hp₁,ite_false,inTrace,outgoingChartField,
            outgoingChartLapse,hin.2,Real.exp_log hPos,hΩ,hr,hφ] using hE)
  exact transport d hmax hχW (hχ0.symm ▸ hSeam) (fun _ => ⟨rfl,rfl,rfl⟩)

/-- At zero and throughout the positive cone, the lapse computed
with the full strip chart equals the lapse computed from its positive
restriction. This includes the endpoint derivative used by P66-APP. -/
theorem sourceChart_positiveLapse_eq_of_fullStrip
    {S V₀ W : ℝ} (hS : S ≤ 0) (hV₀ : 0 < V₀)
    {F V G : ℝ → ℝ} (hF : DifferentiableOn ℝ F (Icc S V₀))
    (hV : MapsTo V (Icc 0 W) (Icc 0 V₀)) :
    EqOn (fun w => G (V w) / derivWithin F (Icc 0 V₀) (V w))
      (fun w => G (V w) / derivWithin F (Icc S V₀) (V w)) (Icc 0 W) := by
  intro w hw
  have hv := hV hw
  have hSub : Icc (0 : ℝ) V₀ ⊆ Icc S V₀ := Icc_subset_Icc hS le_rfl
  have hDeriv := (((hF (V w) (hSub hv)).hasDerivWithinAt).mono hSub).derivWithin
    (uniqueDiffOn_Icc hV₀ (V w) hv)
  simp only [hDeriv]

/-- EXT-RECT, EXTE-CLOSE §2. Once the mixed development fills its
polygon, restrict the actual pullback and inverse data to any existing
comparison width. The preimage is unique in the original outgoing
interval, including when the comparison width is the right endpoint. -/
theorem exteriorCommonWidth_of_nativeFullDomain
    {a b V₀ W T : ℝ} (hb : b < 0) (hT : T ≤ V₀) (hTW : T ≤ W)
    {F V H Hi : ℝ → ℝ}
    (hF : IsIncrDiffeoOn 4 F V (Icc 0 V₀) (Icc 0 W))
    (hH : IsIncrDiffeoOn 4 H Hi (Icc 0 V₀) (Icc (H 0) (H V₀)))
    (hbH : b ≤ H 0)
    {Dbg Dε : Set (ℝ × ℝ)}
    (hBg : Ico a 0 ×ˢ Icc 0 V₀ ⊆ Dbg)
    (hDε : Dε = kM a b (H V₀)) :
    kR a b 0 T ⊆ Dbg ∩ outgoingChartDomain (Icc a b) (Icc 0 W) (H ∘ V) Dε ∧
    MapsTo V (Icc 0 T) (Icc 0 V₀) ∧
    ∀ w ∈ Icc 0 T, ∃! v, v ∈ Icc 0 V₀ ∧ F v = w := by
  have hWider : Icc (0 : ℝ) T ⊆ Icc 0 W := Icc_subset_Icc le_rfl hTW
  have hMap : MapsTo V (Icc 0 T) (Icc 0 V₀) := fun _ hw => hF.mapsTo_inv (hWider hw)
  refine ⟨?_,hMap,?_⟩
  · intro p hp
    have hHp := hH.mapsTo (hMap hp.2)
    refine ⟨hBg ⟨⟨hp.1.1,hp.1.2.trans_lt hb⟩,⟨hp.2.1,hp.2.2.trans hT⟩⟩,?_⟩
    refine ⟨⟨hp.1,hWider hp.2⟩,?_⟩
    change (p.1,H (V p.2)) ∈ Dε
    rw [hDε]
    exact ⟨hp.1.1,hp.1.2,hp.1.2.trans (hbH.trans hHp.1),hHp.2⟩
  · intro w hw
    have hV := hMap hw
    have hFV := hF.rightInvOn (hWider hw)
    exact ⟨V w,⟨hV,hFV⟩,fun v hv => hF.strictMonoOn.injOn hv.1 hV (hv.2.trans hFV.symm)⟩

end CriticalCollapse.P66ExtA
