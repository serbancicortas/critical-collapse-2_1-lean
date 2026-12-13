module

public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
public import CriticalCollapse.Proofs.LocRi191.BackwardUnion
public import CriticalCollapse.Proofs.P66ExtA.PerturbedStripCoordinate
public import CriticalCollapse.Proofs.RrChainD.FirstStripSeamJets

@[expose] public section

namespace CriticalCollapse.P66ExtA

open Set DoubleNull Geom LocRi191

set_option autoImplicit false

/-- Definition 6.1 and TeX L.2686–2692. Undo the normalization of the
outgoing lapse on the closed source interval. The result is the old-chart
cone trace, including the centred outgoing Jacobian. -/
theorem exteriorDefinition62_unnormalizedLapse
    {I J K : Set ℝ} {F V H Hi : ℝ → ℝ}
    (hF : IsIncrDiffeoOn 4 F V I J) (hH : IsIncrDiffeoOn 4 H Hi I K)
    {b s : ℝ} {Ωd : ℝ × ℝ → ℝ} {G Ω : ℝ → ℝ}
    (hG : ∀ v ∈ I, Ωd (b,H v)*derivWithin H I v = G v)
    (hPos : ∀ v ∈ I, 0 < G v ∧ 0 < Ω v)
    (hNorm : ∀ w ∈ J,
      Real.log (Ωd (b,H (V w))*derivWithin (H ∘ V) J w) = s + Real.log (Ω (V w))) :
    ∀ v ∈ I, G v = Real.exp s * Ω v * derivWithin F I v := by
  intro v hv
  have hw := hF.mapsTo hv
  have hTrace := (sourceChart_outgoingDatum_through_mixedChart hF hH
    (Ωd := Ωd) (rd := fun _ => 0) (φd := fun _ => 0) (G := G)
    (R := fun _ => 0) (Φ := fun _ => 0)
    (fun z hz => ⟨hG z hz,rfl,rfl⟩) (F v) hw).1
  have hLog := hNorm (F v) hw
  rw [hTrace, hF.leftInvOn hv] at hLog
  have hFPos := hF.derivWithin_pos (by norm_num) hv
  have hRightPos : 0 < Real.exp s * Ω v := mul_pos (Real.exp_pos _) (hPos v hv).2
  rw [← Real.log_exp s, ← Real.log_mul (Real.exp_ne_zero s) (hPos v hv).2.ne'] at hLog
  exact (div_eq_iff hFPos.ne').1
    (Real.log_injOn_pos (div_pos (hPos v hv).1 hFPos) hRightPos hLog)

/-- Proposition 6.6 and Definition 6.2 (TeX L.2368–2383, L.2787–2789).
In the chosen centre-normalized chart, a development reaching the full
backward domain identifies every maximal development of the prescribed
cone and centre data. The data may have different total extensions. -/
theorem exteriorDefinition62_identification
    {a b X Λ : ℝ} (hΛ : Λ < 0) {c : ℝ → ℝ}
    {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b X) (dataM a b X) centerLine c Ω₁ r₁ φ₁)
    (e : BackwardDevelopment 3 Λ (kM a b X) (dataM a b X) centerLine c Ω₂ r₂ φ₂)
    (hFull : d.domain = kM a b X) (hMax : IsMaximalBackwardDevelopment e)
    (hΩ : EqOn Ω₁ Ω₂ (dataM a b X)) (hr : EqOn r₁ r₂ (dataM a b X))
    (hφ : EqOn φ₁ φ₂ (dataM a b X)) :
    e.domain = d.domain ∧ EqOn e.lapse d.lapse d.domain ∧
      EqOn e.radius d.radius d.domain ∧ EqOn e.scalar d.scalar d.domain := by
  let d' : BackwardDevelopment 3 Λ (kM a b X) (dataM a b X) centerLine c Ω₂ r₂ φ₂ :=
    { domain := d.domain
      lapse := d.lapse
      radius := d.radius
      scalar := d.scalar
      sub := d.sub
      relativeOpen := d.relativeOpen
      past := d.past
      contains := d.contains
      solution := d.solution
      data := ⟨d.data.1.trans hΩ, d.data.2.1.trans hr, d.data.2.2.trans hφ⟩
      positive := d.positive
      centre := d.centre }
  have hSub : e.domain ⊆ d'.domain := hFull.symm ▸ e.sub
  obtain ⟨hLapse,hRadius,hScalar⟩ := gtContU_mixed_overlap hΛ e d'
  have hSubsetInter : e.domain ⊆ e.domain ∩ d'.domain := fun _ hp => ⟨hp,hSub hp⟩
  have hDom : d'.domain = e.domain :=
    hMax d' hSub (hLapse.mono hSubsetInter) (hRadius.mono hSubsetInter)
      (hScalar.mono hSubsetInter)
  have hFullInter : d.domain ⊆ e.domain ∩ d'.domain := fun _ hp => ⟨hDom ▸ hp,hp⟩
  exact ⟨hDom.symm,hLapse.mono hFullInter,hRadius.mono hFullInter,hScalar.mono hFullInter⟩

/-- Definition 6.2 and Proposition 6.6. With the outgoing chart fixed,
the prescribed radius and scalar determine the lapse by Raychaudhuri
and the common centre normalization. A maximal development of those
data therefore agrees with the constructed full backward solution. -/
theorem exteriorDefinition62_identification_from_radius_scalar
    {a b X Λ : ℝ} (hΛ : Λ < 0) (hbX : b < X) {c : ℝ → ℝ}
    {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b X) (dataM a b X) centerLine c Ω₁ r₁ φ₁)
    (e : BackwardDevelopment 3 Λ (kM a b X) (dataM a b X) centerLine c Ω₂ r₂ φ₂)
    (hFull : d.domain = kM a b X) (hMax : IsMaximalBackwardDevelopment e)
    (hSlope : 0 < partialV d.domain d.radius (b,X))
    (hr : ∀ v ∈ Icc b X, d.radius (b,v) = e.radius (b,v))
    (hφ : ∀ v ∈ Icc b X, d.scalar (b,v) = e.scalar (b,v)) :
    e.domain = d.domain ∧ EqOn e.lapse d.lapse d.domain ∧
      EqOn e.radius d.radius d.domain ∧ EqOn e.scalar d.scalar d.domain := by
  have hCone (v : ℝ) (hv : v ∈ Icc b X) : (b,v) ∈ dataM a b X := Or.inr ⟨rfl,hv⟩
  have hd (v : ℝ) (hv : v ∈ Icc b X) := d.contains (hCone v hv)
  have he (v : ℝ) (hv : v ∈ Icc b X) := e.contains (hCone v hv)
  have hNonneg (v : ℝ) (hv : v ∈ Icc b X) : 0 ≤ d.radius (b,v) := by
    by_cases h : (b,v) ∈ centerLine
    · rw [(d.centre (b,v) ⟨hd v hv,h⟩).1]
    · exact (d.positive (b,v) (hd v hv) h).le
  have hSlope' := RrChainD.strip2G_outgoingSlope_fromTerminal hbX d.solution hd hNonneg hSlope
  have hbb : b ∈ Icc b X := left_mem_Icc.mpr hbX.le
  have hCorner := (e.centre (b,b) ⟨he b hbb,rfl⟩).2.2.1.trans
    (d.centre (b,b) ⟨hd b hbb,rfl⟩).2.2.1.symm
  have hΩ := RrChainD.strip2G_outgoingLapse_unique hbX e.solution d.solution he hd
    (fun v hv => (hr v hv).symm) (fun v hv => (hφ v hv).symm) hSlope' hCorner
  have hData (p : ℝ × ℝ) (hp : p ∈ dataM a b X) :
      d.lapse p = e.lapse p ∧ d.radius p = e.radius p ∧ d.scalar p = e.scalar p := by
    rcases hp with hc | ⟨ho,hv⟩
    · have hin : p ∈ dataM a b X := Or.inl hc
      have hdC := d.centre p ⟨d.contains hin,hc.1⟩
      have heC := e.centre p ⟨e.contains hin,hc.1⟩
      exact ⟨hdC.2.2.1.trans heC.2.2.1.symm,hdC.1.trans heC.1.symm,hdC.2.2.2.trans heC.2.2.2.symm⟩
    · exact (Prod.ext ho.symm rfl : (b,p.2) = p) ▸ ⟨(hΩ p.2 hv).symm,hr p.2 hv,hφ p.2 hv⟩
  exact exteriorDefinition62_identification hΛ d e hFull hMax
    (fun p hp => (d.data.1 hp).symm.trans ((hData p hp).1.trans (e.data.1 hp)))
    (fun p hp => (d.data.2.1 hp).symm.trans ((hData p hp).2.1.trans (e.data.2.1 hp)))
    (fun p hp => (d.data.2.2 hp).symm.trans ((hData p hp).2.2.trans (e.data.2.2 hp)))

/-- Proposition 6.6 and Definition 6.2 (TeX L.2303–2328, L.2368–2383).
With the whole-cone chart from the prescribed development, the original
background slope supplies the terminal sign needed for lapse uniqueness.
Every maximal development with the prescribed radius, scaled scalar and
centre data in that chart has the same fields and backward domain. -/
theorem exteriorDefinition62_identification_in_prescribedChart
    {a b L V₀ Λ eps slope : ℝ} (hΛ : Λ < 0) (hL : L < V₀)
    {K Ki J c : ℝ → ℝ} (hbK : b < K V₀)
    (hK : IsIncrDiffeoOn 4 K Ki (Icc L V₀) (Icc b (K V₀)))
    (hJ : HasDerivAt K (J V₀) V₀) (hJpos : 0 < J V₀)
    {R Φ : ℝ → ℝ} (hSlope : HasDerivWithinAt R slope (Icc L V₀) V₀) (hpos : 0 < slope)
    {Ω₁ r₁ φ₁ : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a b (K V₀)) (dataM a b (K V₀)) centerLine c Ω₁ r₁ φ₁)
    (hFull : d.domain = kM a b (K V₀))
    (hTrace : ∀ v ∈ Icc L V₀, d.radius (b,K v) = R v ∧ d.scalar (b,K v) = (1-eps)*Φ v) :
    ∀ (Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ)
      (e : BackwardDevelopment 3 Λ (kM a b (K V₀)) (dataM a b (K V₀)) centerLine c Ω₂ r₂ φ₂),
    IsMaximalBackwardDevelopment e →
    (∀ v ∈ Icc L V₀, e.radius (b,K v) = R v ∧ e.scalar (b,K v) = (1-eps)*Φ v) →
    e.domain = d.domain ∧ EqOn e.lapse d.lapse d.domain ∧
      EqOn e.radius d.radius d.domain ∧ EqOn e.scalar d.scalar d.domain := by
  intro Ω₂ r₂ φ₂ e hMax hData
  have hCone (v : ℝ) (hv : v ∈ Icc b (K V₀)) : (b,v) ∈ d.domain :=
    d.contains (Or.inr ⟨rfl,hv⟩)
  have hTop := hCone (K V₀) ⟨hbK.le,le_rfl⟩
  have hD := GammaCe.trace_hasDerivWithinAt hCone
    (d.solution.2.2.2.1.differentiableOn (by norm_num) (b,K V₀) hTop)
  have hDComp := hD.comp V₀ hJ.hasDerivWithinAt hK.mapsTo
  have hV : V₀ ∈ Icc L V₀ := right_mem_Icc.mpr hL.le
  have hEq := (uniqueDiffOn_Icc hL V₀ hV).eq_deriv _ hDComp
    (hSlope.congr_of_mem (fun v hv => (hTrace v hv).1) hV)
  have hProduct : 0 < partialV d.domain d.radius (b,K V₀)*J V₀ := by
    rw [hEq]
    exact hpos
  have hTerminal : 0 < partialV d.domain d.radius (b,K V₀) :=
    pos_of_mul_pos_left hProduct hJpos.le
  apply exteriorDefinition62_identification_from_radius_scalar hΛ hbK d e hFull hMax hTerminal
  · intro v hv
    have hOld := hK.mapsTo_inv hv
    simpa only [hK.rightInvOn hv] using ((hTrace _ hOld).1.trans (hData _ hOld).1.symm)
  · intro v hv
    have hOld := hK.mapsTo_inv hv
    simpa only [hK.rightInvOn hv] using ((hTrace _ hOld).2.trans (hData _ hOld).2.symm)

end CriticalCollapse.P66ExtA
