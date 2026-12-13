module

public import CriticalCollapse.Proofs.P66ExtA.Definition62Identification
public import CriticalCollapse.Proofs.Remainder.CentreGaugeExtension
public import CriticalCollapse.Proofs.Remainder.MixedCutoffAgreement
public import CriticalCollapse.Proofs.Remainder.MixedOutgoingChartAgreement
public import CriticalCollapse.Proofs.P66ExtA.NativeExteriorCoverage

@[expose] public section

namespace CriticalCollapse.Cond

open Set BnChainA DoubleNull Geom LocRi191 P66ExtA Remainder

/-- A full prescribed mixed development determines every maximal realization
with the same terminal radius and scalar in any chart agreeing near the vertex. -/
theorem exteriorNative_identifyMixed
    {Λ a t L S V₀ X Y : ℝ} (hΛ : Λ < 0) (ha : a < t)
    (hLS : L < S) (hSV : S ≤ V₀) {K Ki H Hi A : ℝ → ℝ}
    (hK : IsIncrDiffeoOn 4 K Ki (Icc L V₀) (Icc t X))
    (hH : IsIncrDiffeoOn 4 H Hi (Icc L V₀) (Icc t Y))
    (hVertex : K L = t) (hPrefix : EqOn K H (Icc L S))
    {Ωd rd φd Ωe re φe : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine A Ωd rd φd)
    (e : BackwardDevelopment 3 Λ (kM a t Y) (dataM a t Y) centerLine A Ωe re φe)
    (hFull : d.domain = kM a t X) (hMax : IsMaximalBackwardDevelopment e)
    (hData : ∀ v ∈ Icc L V₀,
      d.radius (t,K v) = e.radius (t,H v) ∧ d.scalar (t,K v) = e.scalar (t,H v))
    (hSlope : 0 < partialV d.domain d.radius (t,X)) :
    e.domain = kM a t Y ∧
    ∀ u ∈ Icc a t, ∀ v ∈ Icc L V₀,
      d.lapse (u,K v)*derivWithin K (Icc L V₀) v =
        e.lapse (u,H v)*derivWithin H (Icc L V₀) v ∧
      d.radius (u,K v) = e.radius (u,H v) ∧ d.scalar (u,K v) = e.scalar (u,H v) := by
  let g := K ∘ Hi
  let gi := H ∘ Ki
  let G := fun x => if x ≤ t then x else g x
  let Gi := fun x => if x ≤ t then x else gi x
  have hS : S ∈ Icc L V₀ := ⟨hLS.le,hSV⟩
  have hHVertex : H L = t :=
    (hPrefix (left_mem_Icc.mpr hLS.le)).symm.trans hVertex
  have htS : t < H S := hHVertex ▸ hH.strictMonoOn ⟨le_rfl,hLS.le.trans hSV⟩ hS hLS
  have hSX : H S ≤ X := (hPrefix ⟨hLS.le,le_rfl⟩).symm.trans_le (hK.mapsTo hS).2
  have htY := htS.trans_le (hH.mapsTo hS).2
  have htX := htS.trans_le hSX
  have hg : IsIncrDiffeoOn 4 g gi (Icc t Y) (Icc t X) :=
    bnc01_diffeomorphism_comp hH.symm hK
  have hFix : EqOn g id (Icc t (H S)) := by
    intro x hx
    have hx' : x ∈ Icc t Y := ⟨hx.1,hx.2.trans (hH.mapsTo hS).2⟩
    have hv := hH.mapsTo_inv hx'
    have hvs : Hi x ≤ S := (hH.strictMonoOn.le_iff_le hv hS).mp
      (by rw [hH.rightInvOn hx']; exact hx.2)
    exact (hPrefix ⟨hv.1,hvs⟩).trans (hH.rightInvOn hx')
  obtain ⟨hG,hEq,hCenter⟩ :=
    mixedGauge_extendBelowVertex ha.le htS (hH.mapsTo hS).2 hSX hg hFix
  change IsIncrDiffeoOn 4 G Gi (Icc a Y) (Icc a X) at hG
  let d' := mixedDevelopment_pullbackGauge ha htY hG hCenter d
  have hOn (v : ℝ) (hv : v ∈ Icc L V₀) : G (H v) = K v :=
    (hEq (hH.mapsTo hv)).trans (congrArg K (hH.leftInvOn hv))
  have hd'Full : d'.domain = kM a t Y := by
    apply subset_antisymm d'.sub
    intro p hp
    have hu : p.1 ∈ Icc a t := ⟨hp.1,hp.2.1⟩
    have hw : p.2 ∈ Icc a Y := ⟨hp.1.trans hp.2.2.1,hp.2.2.2⟩
    have hgu : G p.1 = p.1 := hCenter hu
    have hpMap : (p.1,G p.2) ∈ kM a t X :=
      ⟨hp.1,hp.2.1,hgu ▸ hG.strictMonoOn.monotoneOn (Icc_subset_Icc_right htY.le hu)
        hw hp.2.2.1,(hG.mapsTo hw).2⟩
    exact ⟨hFull.symm ▸ hpMap,hp⟩
  have hSlope' : ∀ x ∈ Icc t X, 0 < partialV d.domain d.radius (t,x) := by
    apply RrChainD.strip2G_outgoingSlope_fromTerminal htX d.solution
      (fun x hx => d.contains (Or.inr ⟨rfl,hx⟩)) _ hSlope
    intro x hx
    have hx' : (t,x) ∈ d.domain := d.contains (Or.inr ⟨rfl,hx⟩)
    by_cases hc : (t,x) ∈ centerLine
    · rw [(d.centre _ ⟨hx',hc⟩).1]
    · exact (d.positive _ hx' hc).le
  have hEnd : G Y = X := by
    have hv := hG.mapsTo (right_mem_Icc.mpr (ha.le.trans htY.le))
    have hi := hG.mapsTo_inv (right_mem_Icc.mpr (ha.le.trans htX.le))
    exact le_antisymm hv.2 (by
      rw [← hG.rightInvOn (right_mem_Icc.mpr (ha.le.trans htX.le))]
      exact hG.strictMonoOn.monotoneOn hi (right_mem_Icc.mpr (ha.le.trans htY.le)) hi.2)
  have hSlopePull : 0 < partialV d'.domain d'.radius (t,Y) := by
    have map : MapsTo (fun x => (t,x)) (Icc t Y) d'.domain := fun x hx =>
      d'.contains (Or.inr ⟨rfl,hx⟩)
    have map' : MapsTo (fun x => (t,x)) (Icc t X) d.domain := fun x hx =>
      d.contains (Or.inr ⟨rfl,hx⟩)
    have hY : Y ∈ Icc t Y := right_mem_Icc.mpr htY.le
    have hX : X ∈ Icc t X := right_mem_Icc.mpr htX.le
    have hGmap : MapsTo G (Icc t Y) (Icc t X) := by
      intro x hx
      have heq : G t = t := hCenter ⟨ha.le,le_rfl⟩
      have hx' := Icc_subset_Icc_left ha.le hx
      exact ⟨heq ▸ hG.strictMonoOn.monotoneOn ⟨ha.le,htY.le⟩ hx' hx.1,(hG.mapsTo hx').2⟩
    have hd := GammaCe.trace_hasDerivWithinAt map'
      (d.solution.2.2.2.1.differentiableOn (by decide) _ (map' hX))
    have hp := GammaCe.trace_hasDerivWithinAt map
      (d'.solution.2.2.2.1.differentiableOn (by decide) _ (map hY))
    have hGY : Y ∈ Icc a Y := right_mem_Icc.mpr (ha.le.trans htY.le)
    have hGder := (hG.hasDerivWithinAt (by decide) hGY).mono (Icc_subset_Icc_left ha.le)
    have hd' : HasDerivWithinAt (fun y => d.radius (t,y))
        (partialV d.domain d.radius (t,X)) (Icc t X) (G Y) := by
      simpa only [hEnd] using hd
    have hcomp := hd'.comp Y hGder hGmap
    have heq := (uniqueDiffOn_Icc htY Y hY).eq_deriv _ hp hcomp
    rw [heq]
    exact mul_pos hSlope (hG.derivWithin_pos (by decide) hGY)
  have hTrace (x : ℝ) (hx : x ∈ Icc t Y) :
      d'.radius (t,x) = e.radius (t,x) ∧ d'.scalar (t,x) = e.scalar (t,x) := by
    have hv := hH.mapsTo_inv hx
    have hv' := hH.rightInvOn hx
    have h := hData _ hv
    rw [hv'] at h
    change d.radius (t,G x) = _ ∧ d.scalar (t,G x) = _
    rw [← hv',hOn _ hv,hv']
    exact h
  obtain ⟨heFull,_,_,_⟩ := exteriorDefinition62_identification_from_radius_scalar hΛ htY
    d' e hd'Full hMax hSlopePull (fun x hx => (hTrace x hx).1) (fun x hx => (hTrace x hx).2)
  have heFull' := heFull.trans hd'Full
  have hDataSlope := mixedDevelopment_agreement_on_outgoing_chart_overlap hΛ
    (by rwa [max_self]) hLS hSV le_rfl le_rfl hK hH hVertex hPrefix d e hData hSlope'
  refine ⟨heFull',?_⟩
  intro u hu v hv
  apply hDataSlope u (by rwa [max_self]) v hv
  · rw [hFull]
    exact ⟨hu.1,hu.2,hu.2.trans (hK.mapsTo hv).1,(hK.mapsTo hv).2⟩
  · rw [heFull']
    exact ⟨hu.1,hu.2,hu.2.trans (hH.mapsTo hv).1,(hH.mapsTo hv).2⟩

/-- The agreement in physical labels includes the Jacobian needed to
identify both exterior pullbacks and their within-rectangle derivatives. -/
theorem exteriorNative_pullbackAgreement
    {a t L V₀ W : ℝ} (hL : L ≤ 0)
    {K Ki H Hi F Fi : ℝ → ℝ} {X Y : ℝ}
    (hK : IsIncrDiffeoOn 4 K Ki (Icc L V₀) (Icc t X))
    (hH : IsIncrDiffeoOn 4 H Hi (Icc L V₀) (Icc t Y))
    (hF : IsIncrDiffeoOn 4 F Fi (Icc 0 V₀) (Icc 0 W))
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hAgreement : ∀ u ∈ Icc a t, ∀ v ∈ Icc L V₀,
      Ω (u,K v)*derivWithin K (Icc L V₀) v =
        Ω' (u,H v)*derivWithin H (Icc L V₀) v ∧
      r (u,K v) = r' (u,H v) ∧ φ (u,K v) = φ' (u,H v)) :
    let Q := exteriorRectangle a t W
    EqOn (outgoingChartLapse (Icc 0 W) (K ∘ Fi) Ω)
        (outgoingChartLapse (Icc 0 W) (H ∘ Fi) Ω') Q ∧
    EqOn (outgoingChartField (K ∘ Fi) r) (outgoingChartField (H ∘ Fi) r') Q ∧
    EqOn (outgoingChartField (K ∘ Fi) φ) (outgoingChartField (H ∘ Fi) φ') Q := by
  intro Q
  have hMap : MapsTo Fi (Icc 0 W) (Icc L V₀) :=
    fun _ hw => Icc_subset_Icc_left hL (hF.mapsTo_inv hw)
  have hJac {k ki : ℝ → ℝ} {Z : Set ℝ}
      (hk : IsIncrDiffeoOn 4 k ki (Icc L V₀) Z) {w : ℝ} (hw : w ∈ Icc 0 W) :
      derivWithin (k ∘ Fi) (Icc 0 W) w =
        derivWithin k (Icc L V₀) (Fi w)*derivWithin Fi (Icc 0 W) w :=
    ((hk.hasDerivWithinAt (by decide) (hMap hw)).comp w
      (hF.symm.hasDerivWithinAt (by decide) hw) hMap).derivWithin (hF.uniqueDiffOn' w hw)
  have h (p : ℝ × ℝ) (hp : p ∈ Q) := hAgreement p.1 hp.1 (Fi p.2) (hMap hp.2)
  refine ⟨?_,fun p hp => (h p hp).2.1,fun p hp => (h p hp).2.2⟩
  intro p hp
  change Ω (p.1,K (Fi p.2))*derivWithin (K ∘ Fi) (Icc 0 W) p.2 =
    Ω' (p.1,H (Fi p.2))*derivWithin (H ∘ Fi) (Icc 0 W) p.2
  rw [hJac hK hp.2,hJac hH hp.2,← mul_assoc,← mul_assoc,(h p hp).1]

end CriticalCollapse.Cond
