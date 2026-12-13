module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FullChart
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.Charts
public import CriticalCollapse.Proofs.RrChainD.MixedConeChart
public import CriticalCollapse.Proofs.RrChainC.StripIncomingBootstrap
public import CriticalCollapse.Proofs.BnChainA.CoordinateInverse

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 DoubleNull GammaCe Geom LocRi191 RrChainC RrChainD Rrx294

set_option autoImplicit false

/-- Positive radius slope on the background ray transfers to the native
terminal data by the strictly positive whole-cone Jacobian. -/
theorem regionIIEpsilonPart2_mixedTerminalSlope {Λ uIn t X L V₀ : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a Ωd rd φd)
    {K Ki J : ℝ → ℝ} (hL : L < V₀)
    (hK : IsIncrDiffeoOn 4 K Ki (Icc L V₀) (Icc t X))
    (hJ : ∀ V, HasDerivAt K (J V) V ∧ 0 < J V)
    {P : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hRay : ∀ V ∈ Icc L V₀, (t,V) ∈ P)
    (hr : DifferentiableOn ℝ r P)
    (hPos : ∀ V ∈ Icc L V₀, 0 < partialV P r (t,V))
    (hTrace : ∀ V ∈ Icc L V₀, d.radius (t,K V) = r (t,V)) :
    ∀ v ∈ Icc t X, 0 < partialV d.domain d.radius (t,v) := by
  intro v hv
  let V := Ki v
  have hV := hK.mapsTo_inv hv
  have hKv : K V = v := hK.rightInvOn hv
  have hCone (z : ℝ) (hz : z ∈ Icc t X) : (t,z) ∈ d.domain :=
    d.contains (Or.inr ⟨rfl,hz⟩)
  have hd := trace_hasDerivWithinAt hCone
    (d.solution.2.2.2.1.differentiableOn (by norm_num) _ (hCone _ (hK.mapsTo hV)))
  have hNative := hd.comp V (hJ V).1.hasDerivWithinAt hK.mapsTo
  have hBg := trace_hasDerivWithinAt hRay (hr _ (hRay V hV))
  have hEq := (uniqueDiffOn_Icc hL V hV).eq_deriv _ hNative
    (hBg.congr_of_mem hTrace hV)
  rw [hKv] at hEq
  exact pos_of_mul_pos_left (by rw [hEq]; exact hPos V hV) (hJ V).2.le

/-- The physical upper strip is the restriction of the prescribed mixed
development to the interval between the perturbed seam and zero. The
renormalized fields have the exact terminal and seam traces of Proposition 6.5. -/
theorem regionIIEpsilonPart2_upperStrip {n : ℕ} {c Λ uIn t ε v V₀ : ℝ}
    (hn : 1 ≤ n) (hΛ : Λ < 0)
    (hu : uIn < t) (htv : t < v) (hv : v < 0) (hV₀ : 0 < V₀)
    (hε : 0 ≤ ε * (2 - ε))
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    {K J : ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM uIn t (K V₀)) (dataM uIn t (K V₀)) centerLine a Ωd rd φd)
    (hK : IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc (b0VGamma n t) V₀))
      (Icc (b0VGamma n t) V₀) (Icc t (K V₀)))
    (hJ : ∀ V, HasDerivAt K (J V) V ∧ 0 < J V)
    (hKv : K (b0Vchart n v) = v)
    (hJv : J (b0Vchart n v) = 2 * (n : ℝ) * |b0Vchart n v| ^ (2 * (n : ℝ) - 1))
    (hCover : strip2 uIn t (b0Vchart n v) ⊆ (fun p : ℝ × ℝ => (p.1,K p.2)) ⁻¹' d.domain)
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hBg : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb)
    (hPos : ∀ p ∈ b0P n uIn V₀, 0 < partialV (b0P n uIn V₀) rb p)
    {D : NonCollapsingInteriorData t ε Λ}
    (E : NonCollapsingExteriorData D v (b0Vchart n v) V₀)
    (hED : E.domain = b0P n uIn V₀) (hEO : E.OmegaSq = Ωb) (hER : E.radius = rb)
    (hTrace : ∀ z ∈ Icc (b0Vchart n v) 0,
      d.radius (t,K z) = rb (t,z) ∧
      d.lapse (t,K z) * J z = E.OmegaEpsSq (t,z) ∧
      d.scalar (t,K z) = (1 - ε) * φb (t,z)) :
    let V := b0Vchart n v
    let χ := tildeVMap (b0P n uIn V₀) c t ε Ωb rb
    let iχ := Function.invFunOn χ (Icc V 0)
    let S := (fun p : ℝ × ℝ => (p.1,χ p.2)) '' strip2 uIn t V
    let Ω := fun p : ℝ × ℝ => d.lapse (p.1,K (iχ p.2)) *
      derivWithin K (Icc V 0) (iχ p.2) * Real.exp (-coneLogJacobian E (c ^ 2) (iχ p.2))
    let r := fun p : ℝ × ℝ => d.radius (p.1,K (iχ p.2))
    let φ := fun p : ℝ × ℝ => d.scalar (p.1,K (iχ p.2))
    χ V < 0 ∧ S = strip2 uIn t (χ V) ∧ IsDoubleNullSolution 3 Λ S Ω r φ ∧
    (∀ p ∈ S, 0 < r p ∧ 0 < partialV S r p) ∧
    (∀ u ∈ Icc uIn t,
      r (u, χ V) = d.radius (u,v) ∧ φ (u, χ V) = d.scalar (u,v) ∧
      Ω (u, χ V) * deriv χ V = 2 * (n : ℝ) * |V| ^ (2 * (n : ℝ) - 1) * d.lapse (u,v)) ∧
    (∀ z ∈ Icc V 0,
      r (t, χ z) = rb (t,z) ∧ φ (t, χ z) = (1 - ε) * φb (t,z) ∧
      Ω (t, χ z) = |t| ^ (-(ε * c ^ 2 * (2 - ε))) * Ωb (t,z)) := by
  intro V χ iχ S Ω r φ
  have ht := htv.trans hv
  have hV : V < 0 := b0Vchart_neg hv
  have hLV : b0VGamma n t < V := (b0Vchart_lt_iff hn ht hv).2 htv
  have hSub : Icc V 0 ⊆ Icc (b0VGamma n t) V₀ := Icc_subset_Icc hLV.le hV₀.le
  have hDer (z : ℝ) (hz : z ∈ Icc V 0) : derivWithin K (Icc V 0) z = J z :=
    (hJ z).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hV _ hz)
  obtain ⟨hK', _, _, _⟩ := BnChainA.bnc01_compact_diffeomorphism hV
    (hK.contDiffOn.mono hSub) (fun z hz => by rw [hDer z hz]; exact (hJ z).2)
  have hRange : Icc (K V) (K 0) ⊆ Icc t (K V₀) :=
    Icc_subset_Icc (hK.mapsTo (hSub ⟨le_rfl,hV.le⟩)).1 (hK.mapsTo (hSub ⟨hV.le,le_rfl⟩)).2
  let B := strip2 uIn t V
  let O := fun p : ℝ × ℝ => d.lapse (p.1,K p.2) * derivWithin K (Icc V 0) p.2
  let R := fun p : ℝ × ℝ => d.radius (p.1,K p.2)
  let F := fun p : ℝ × ℝ => d.scalar (p.1,K p.2)
  have hPhys : IsDoubleNullSolution 3 Λ B O R F := by
    have h := (strip2G_mixedConeChart d hu hK' hRange).1
    exact Model2.isDoubleNullSolution_mono h
      (fun p hp => ⟨⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩,hCover hp⟩) (strip2_uniqueDiffOn hu hV)
  have hOTrace (z : ℝ) (hz : z ∈ Icc V 0) : O (t,z) = E.OmegaEpsSq (t,z) := by
    dsimp only [O]
    rw [hDer z hz]
    exact (hTrace z hz).2.1
  obtain ⟨hW, hχ, hWithin, hNorm⟩ :=
    regionIIEpsilonPart2_renormalizedTerminal (a := c ^ 2) E hV hV₀.le hED hEO hER hOTrace
  change χ V < 0 at hW
  change IsIncrDiffeoOn 4 χ iχ (Icc V 0) (Icc (χ V) 0) at hχ
  have hNorm' (w : ℝ) (hw : w ∈ Icc (χ V) 0) :
      Ω (t,w) = |t| ^ (-ε * c ^ 2 * (2 - ε)) * Ωb (t,iχ w) :=
    hNorm w hw
  have hS : S = strip2 uIn t (χ V) :=
    regionIIEpsilonPart2_chartImage ⟨hχ.mapsTo,hχ.strictMonoOn.injOn,fun _ hw => ⟨iχ _, hχ.mapsTo_inv hw, hχ.rightInvOn hw⟩⟩
  have hSol : IsDoubleNullSolution 3 Λ S Ω r φ := by
    rw [hS]
    simpa only [regionIIEpsilonPart2_fullChart, hED, hEO, hER, Gt36.bondiGamma, χ, iχ, Ω, r, φ, O, R, F] using
      (strip2G_sourceChartSolution (a := c ^ 2) E hu hV hV₀.le hPhys).1
  have hDerχ := regionIIEpsilonPart2_fullChart_hasDerivAt (c := c) hBg ⟨hu.le,ht⟩ hV₀
    ⟨hLV,hV⟩ hε (fun z hz => hPos _ ⟨hu.le,ht,hz.1.le,hz.2.le⟩)
  change HasDerivAt χ _ V at hDerχ
  have hExp (z : ℝ) (hz : z ∈ Icc V 0) :
      0 < (2 * |t| ^ (c ^ 2) / (Ωb (t,z) / partialV (b0P n uIn V₀) rb (t,z))) ^
        (ε * (2 - ε)) := by
    have hp : (t,z) ∈ b0P n uIn V₀ :=
      ⟨hu.le,ht,hLV.le.trans hz.1,hz.2.trans hV₀.le⟩
    exact Real.rpow_pos_of_pos (div_pos (mul_pos two_pos
      (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _))
      (div_pos (hBg.2.2.2.2.2.1 _ hp) (hPos _ hp))) _
  have hPosR (p : ℝ × ℝ) (hp : p ∈ S) : 0 < r p := by
    have hp' : p ∈ strip2 uIn t (χ V) := hS ▸ hp
    have hz := hχ.mapsTo_inv hp'.2.2
    have hq := hCover (show (p.1,iχ p.2) ∈ B from ⟨hp'.1,hp'.2.1,hz⟩)
    refine d.positive _ hq ?_
    change p.1 ≠ K (iχ p.2)
    exact (hp'.2.1.trans_lt (htv.trans_le
      (hKv ▸ hK'.strictMonoOn.monotoneOn ⟨le_rfl,hV.le⟩ hz hz.1))).ne
  have hTerminal (z : ℝ) (hz : z ∈ Icc V 0) :
      r (t,χ z) = rb (t,z) ∧ φ (t,χ z) = (1 - ε) * φb (t,z) ∧
      Ω (t,χ z) = |t| ^ (-(ε * c ^ 2 * (2 - ε))) * Ωb (t,z) := by
    have hInv := hχ.leftInvOn hz
    refine ⟨?_, ?_, ?_⟩
    · simpa only [r, hInv] using (hTrace z hz).1
    · simpa only [φ, hInv] using (hTrace z hz).2.2
    · rw [hNorm' (χ z) (hχ.mapsTo hz), hInv]
      congr 1 <;> ring_nf
  have hTopSlope (w : ℝ) (hw : w ∈ Icc (χ V) 0) : 0 < partialV S r (t,w) := by
    let z := iχ w
    have hz := hχ.mapsTo_inv hw
    have hPhysCone (y : ℝ) (hy : y ∈ Icc V 0) : (t,y) ∈ b0P n uIn V₀ :=
      ⟨hu.le,ht,hLV.le.trans hy.1,hy.2.trans hV₀.le⟩
    have hCone (y : ℝ) (hy : y ∈ Icc (χ V) 0) : (t,y) ∈ S :=
      hS.symm ▸ ⟨hu.le,le_rfl,hy⟩
    have hd := trace_hasDerivWithinAt hCone
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hCone _ (hχ.mapsTo hz)))
    have hComp := hd.comp z (hWithin z hz) hχ.mapsTo
    have hBgDiff := trace_hasDerivWithinAt hPhysCone
      (hBg.2.2.2.1.differentiableOn (by norm_num) _ (hPhysCone z hz))
    have he := (uniqueDiffOn_Icc hV z hz).eq_deriv _ hComp
      (hBgDiff.congr_of_mem (fun y hy => (hTerminal y hy).1) hz)
    change partialV S r (t,χ z) * _ = partialV (b0P n uIn V₀) rb (t,z) at he
    have hRight : χ z = w := hχ.rightInvOn hw
    rw [hRight] at he
    simp only [Gt36.bondiGamma] at he
    have hProd : 0 < partialV S r (t,w) *
        (2 * |t| ^ (c ^ 2) / (Ωb (t,z) / partialV (b0P n uIn V₀) rb (t,z))) ^
          (ε * (2 - ε)) := by
      rw [he]
      exact hPos _ (hPhysCone z hz)
    exact pos_of_mul_pos_left hProd (hExp z hz).le
  have hSlope : ∀ p ∈ S, 0 < partialV S r p := by
    apply strip2B_outgoingSlopePositive hΛ.le hSol hS.le
    · intro p hp q hq
      have hp' : p ∈ strip2 uIn t (χ V) := hS ▸ hp
      exact hS.symm ▸ ⟨hp'.1.trans hq.1.1,hq.1.2,hq.2.1,hq.2.2.trans hp'.2.2.2⟩
    · exact fun p hp => (hPosR p hp).le
    · exact hTopSlope
  refine ⟨hW, hS, hSol, fun p hp => ⟨hPosR p hp,hSlope p hp⟩, ?_, hTerminal⟩
  intro u _
  have hVmem : V ∈ Icc V 0 := ⟨le_rfl,hV.le⟩
  have hInv := hχ.leftInvOn hVmem
  change K V = v at hKv
  change J V = 2 * (n : ℝ) * |V| ^ (2 * (n : ℝ) - 1) at hJv
  refine ⟨?_, ?_, ?_⟩
  · simp only [r, hInv, hKv]
  · simp only [φ, hInv, hKv]
  · simp only [Ω, hInv, hKv, hDer V hVmem, hJv, hDerχ.deriv, coneLogJacobian,
      hED, hEO, hER, Real.exp_neg, Real.exp_log (hExp V hVmem)]
    rw [inv_mul_cancel_right₀ (hExp V hVmem).ne', mul_comm]

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_mixedTerminalSlope
#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_upperStrip
