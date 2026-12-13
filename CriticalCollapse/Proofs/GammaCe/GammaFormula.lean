module

public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.NcAsym.Core
public import CriticalCollapse.Proofs.B0.Regions
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Source-linked lapse scaling on the non-collapsing cone

Source: `source/amendments/main-2026-12-04.tex` L.788-L.795 defines
`gamma = OmegaSq / dRadius` and its Raychaudhuri equation. L.2303-L.2328
prescribes the unchanged radius, scaled scalar, and normalized lapse data.
The centre-normalized background gauge is L.808-L.817.
L.2342-L.2345 derives the logarithmic scaling identity from these data.

The earlier NcFix proof is copied here with its carrier repaired. No lapse
is a free field or is defined by the scaling identity being proved.
-/

namespace CriticalCollapse.GammaCe

open Set

/-- Source L.788-L.795, L.2311-L.2317 and L.2342-L.2345: traces of the
squared metric lapses, radius, and tangential derivatives on a compact cone
segment. The two renormalized lapses are quotients, defined below. The
Raychaudhuri derivatives are taken within the segment, including its vertex. -/
structure NonCollapsingConeTrace (a b eps : ℝ) where
  OmegaSq : ℝ → ℝ
  OmegaEpsSq : ℝ → ℝ
  radius : ℝ → ℝ
  radiusEps : ℝ → ℝ
  dRadius : ℝ → ℝ
  dRadiusEps : ℝ → ℝ
  dPhi : ℝ → ℝ
  dPhiEps : ℝ → ℝ
  hle : a ≤ b
  hOmegaPos : ∀ x ∈ Icc a b, 0 < OmegaSq x
  hOmegaEpsPos : ∀ x ∈ Icc a b, 0 < OmegaEpsSq x
  hdRadiusPos : ∀ x ∈ Icc a b, 0 < dRadius x
  hdRadiusEpsPos : ∀ x ∈ Icc a b, 0 < dRadiusEps x
  hradius : ∀ x ∈ Icc a b, radiusEps x = radius x
  hdRadius : ∀ x ∈ Icc a b, dRadiusEps x = dRadius x
  hscale : ∀ x ∈ Icc a b, dPhiEps x = (1 - eps) * dPhi x
  hbase : ∀ x ∈ Icc a b,
    HasDerivWithinAt (fun y => Real.log (OmegaSq y / dRadius y))
      (radius x * (dPhi x)^2 / dRadius x) (Icc a b) x
  hperturbed : ∀ x ∈ Icc a b,
    HasDerivWithinAt (fun y => Real.log (OmegaEpsSq y / dRadiusEps y))
      (radiusEps x * (dPhiEps x)^2 / dRadiusEps x) (Icc a b) x
  hOmegaVertex : OmegaSq a = 1
  hOmegaEpsVertex : OmegaEpsSq a = 1
  hdRadiusVertex : dRadius a = 1 / 2

/-- Source L.788-L.790: the background renormalized lapse is the actual
squared metric lapse divided by the outgoing radius derivative. -/
noncomputable def NonCollapsingConeTrace.gamma (D : NonCollapsingConeTrace a b eps)
    (x : ℝ) : ℝ := D.OmegaSq x / D.dRadius x

/-- Source L.788-L.790, applied to the perturbed data of L.2311-L.2317. -/
noncomputable def NonCollapsingConeTrace.gammaEps (D : NonCollapsingConeTrace a b eps)
    (x : ℝ) : ℝ := D.OmegaEpsSq x / D.dRadiusEps x

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2342): both quotient lapses are positive on the source cone. -/
theorem NonCollapsingConeTrace.gamma_pos (D : NonCollapsingConeTrace a b eps)
    {x : ℝ} (hx : x ∈ Icc a b) : 0 < D.gamma x ∧ 0 < D.gammaEps x :=
  ⟨div_pos (D.hOmegaPos x hx) (D.hdRadiusPos x hx),
    div_pos (D.hOmegaEpsPos x hx) (D.hdRadiusEpsPos x hx)⟩

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2342): vertex normalization of the metric lapse and radius derivative
gives the value two for the actual quotient lapses. -/
theorem NonCollapsingConeTrace.gamma_vertex (D : NonCollapsingConeTrace a b eps) :
    D.gamma a = 2 ∧ D.gammaEps a = 2 := by
  have ha : a ∈ Icc a b := ⟨le_rfl, D.hle⟩
  simp [NonCollapsingConeTrace.gamma, NonCollapsingConeTrace.gammaEps,
    D.hOmegaVertex, D.hOmegaEpsVertex, D.hdRadius a ha, D.hdRadiusVertex]

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2342-L.2345): comparison of the source Raychaudhuri equations,
unchanged radius data, scalar derivative scaling, and vertex normalization
proves the logarithmic identity for the actual quotient lapses. -/
theorem gammaFormulaOnCEps_actual (D : NonCollapsingConeTrace a b eps) :
    ∀ x ∈ Icc a b,
      Real.log (D.gammaEps x) =
        (1 - eps)^2 * Real.log (D.gamma x) + eps * (2 - eps) * Real.log 2 := by
  let f : ℝ → ℝ := fun y => Real.log (D.gammaEps y)
  let g : ℝ → ℝ := fun y =>
    (1 - eps)^2 * Real.log (D.gamma y) + eps * (2 - eps) * Real.log 2
  have hderiv : ∀ y ∈ Ico a b,
      HasDerivWithinAt f
        ((1 - eps)^2 * (D.radius y * (D.dPhi y)^2 / D.dRadius y)) (Ici y) y := by
    intro y hy
    have hy' : y ∈ Icc a b := Ico_subset_Icc_self hy
    have h := (D.hperturbed y hy').mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hy)
    have heq : D.radiusEps y * (D.dPhiEps y)^2 / D.dRadiusEps y =
        (1 - eps)^2 * (D.radius y * (D.dPhi y)^2 / D.dRadius y) := by
      rw [D.hradius y hy', D.hdRadius y hy', D.hscale y hy']
      ring
    simpa [f, NonCollapsingConeTrace.gammaEps, heq] using h
  have hderivg : ∀ y ∈ Ico a b,
      HasDerivWithinAt g
        ((1 - eps)^2 * (D.radius y * (D.dPhi y)^2 / D.dRadius y)) (Ici y) y := by
    intro y hy
    have h := (D.hbase y (Ico_subset_Icc_self hy)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hy)
    simpa [g, NonCollapsingConeTrace.gamma] using
      (h.const_mul ((1 - eps)^2)).const_add (eps * (2 - eps) * Real.log 2)
  have hleft : f a = g a := by
    dsimp [f, g]
    rw [D.gamma_vertex.1, D.gamma_vertex.2]
    ring
  have hcontf : ContinuousOn f (Icc a b) :=
    fun y hy => (D.hperturbed y hy).continuousWithinAt
  have hcontg : ContinuousOn g (Icc a b) := by
    have hc : ContinuousOn (fun y => Real.log (D.gamma y)) (Icc a b) :=
      fun y hy => (D.hbase y hy).continuousWithinAt
    exact (hc.const_mul _).add continuousOn_const
  exact eq_of_has_deriv_right_eq hderiv hderivg hcontf hcontg hleft

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2311-L.2317): restriction to an outgoing cone computes its derivative
using the frozen within-domain `partialV`, on an arbitrary source domain. -/
theorem trace_hasDerivWithinAt {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {u a b x : ℝ} (hcone : ∀ y ∈ Icc a b, (u, y) ∈ D)
    (hf : DifferentiableWithinAt ℝ f D (u, x)) :
    HasDerivWithinAt (fun y => f (u, y)) (partialV D f (u, x)) (Icc a b) x := by
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt x
    ((hasDerivWithinAt_const x (Icc a b) u).prodMk (hasDerivWithinAt_id x (Icc a b)))
    hcone

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.791-L.795): the frozen solution's outgoing Raychaudhuri equation
gives the logarithmic derivative of the actual quotient lapse on the cone.
All differentiability is within the original domain or the closed segment. -/
theorem solution_logGamma_derivative {D : Set (ℝ × ℝ)}
    {OmegaSq radius phi : ℝ × ℝ → ℝ} {Lambda u a b : ℝ}
    (hsol : IsDoubleNullSolution 3 Lambda D OmegaSq radius phi)
    (hcone : ∀ y ∈ Icc a b, (u, y) ∈ D)
    (hdRadius : ∀ y ∈ Icc a b, 0 < partialV D radius (u, y))
    {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt
      (fun y => Real.log (OmegaSq (u, y) / partialV D radius (u, y)))
      (radius (u, x) * (partialV D phi (u, x))^2 / partialV D radius (u, x))
      (Icc a b) x := by
  rcases hsol with ⟨_, huniq, hOmega, hradius, _, hpos, heq⟩
  have hOmega1 : ContDiffOn ℝ 1 OmegaSq D := hOmega.of_le (by norm_num)
  have hradius2 : ContDiffOn ℝ 2 radius D := hradius.of_le (by norm_num)
  have hdRadius1 : ContDiffOn ℝ 1 (partialV D radius) D :=
    DoubleNull.contDiffOn_partialV (n := 1) hradius2 huniq
  let flux : ℝ × ℝ → ℝ := fun p => (OmegaSq p)⁻¹ * partialV D radius p
  have hflux : ContDiffOn ℝ 1 flux D :=
    (hOmega1.inv (fun p hp => (hpos p hp).ne')).mul hdRadius1
  have hp := hcone x hx
  have htrace := trace_hasDerivWithinAt hcone
    (hflux.differentiableOn (by norm_num) (u, x) hp)
  have hRay := (heq (u, x) hp).2.2.2.2
  change partialV D flux (u, x) =
    -((OmegaSq (u, x))⁻¹ * radius (u, x) * partialV D phi (u, x)^2) at hRay
  rw [hRay] at htrace
  have hO : OmegaSq (u, x) ≠ 0 := (hpos (u, x) hp).ne'
  have hR : partialV D radius (u, x) ≠ 0 := (hdRadius x hx).ne'
  have hF : flux (u, x) ≠ 0 := mul_ne_zero (inv_ne_zero hO) hR
  have hlog := (htrace.inv hF).log (inv_ne_zero hF)
  convert hlog using 1
  · funext y
    simp [flux, div_eq_mul_inv, mul_comm]
  · dsimp [flux]
    field_simp

/-- Source L.2303-L.2328 and L.2342-L.2345: minimal unfrozen interface for
an actual background and perturbed solution on a compact part of C_eps^+.
There is no landed non-collapsing solution carrier in NcAsym or NCData.
The radius and scalar equations are prescribed data, rather than assumptions
about their derivatives; those derivative identities are proved below.
The normalization is the centre-normalized original `(u,v)` chart
of L.808-L.817, used for this background at L.913. -/
structure NonCollapsingSolutionData (a b eps Lambda : ℝ) where
  domain : Set (ℝ × ℝ)
  domainEps : Set (ℝ × ℝ)
  OmegaSq : ℝ × ℝ → ℝ
  OmegaEpsSq : ℝ × ℝ → ℝ
  radius : ℝ × ℝ → ℝ
  radiusEps : ℝ × ℝ → ℝ
  phi : ℝ × ℝ → ℝ
  phiEps : ℝ × ℝ → ℝ
  hab : a < b
  solution : IsDoubleNullSolution 3 Lambda domain OmegaSq radius phi
  solutionEps : IsDoubleNullSolution 3 Lambda domainEps OmegaEpsSq radiusEps phiEps
  cone : ∀ x ∈ Icc a b, (a, x) ∈ domain
  coneEps : ∀ x ∈ Icc a b, (a, x) ∈ domainEps
  radius_data : ∀ x ∈ Icc a b, radiusEps (a, x) = radius (a, x)
  scalar_data : ∀ x ∈ Icc a b, phiEps (a, x) = (1 - eps) * phi (a, x)
  dRadius_pos : ∀ x ∈ Icc a b, 0 < partialV domain radius (a, x)
  Omega_vertex : OmegaSq (a, a) = 1
  OmegaEps_vertex : OmegaEpsSq (a, a) = 1
  dRadius_vertex : partialV domain radius (a, a) = 1 / 2

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2311): differentiating the unchanged radius data on the cone proves
equality of the actual within-domain outgoing radius derivatives. -/
theorem NonCollapsingSolutionData.dRadius_eq (D : NonCollapsingSolutionData a b eps Lambda)
    {x : ℝ} (hx : x ∈ Icc a b) :
    partialV D.domainEps D.radiusEps (a, x) = partialV D.domain D.radius (a, x) := by
  have hr : DifferentiableOn ℝ D.radius D.domain :=
    D.solution.2.2.2.1.differentiableOn (by norm_num)
  have hrEps : DifferentiableOn ℝ D.radiusEps D.domainEps :=
    D.solutionEps.2.2.2.1.differentiableOn (by norm_num)
  have h := trace_hasDerivWithinAt D.cone (hr (a, x) (D.cone x hx))
  have hEps := trace_hasDerivWithinAt D.coneEps (hrEps (a, x) (D.coneEps x hx))
  exact (uniqueDiffOn_Icc D.hab x hx).eq_deriv _ hEps
    (h.congr_of_mem D.radius_data hx)

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2311): differentiation of the prescribed scalar data gives the
required scaling of the actual within-domain outgoing scalar derivatives. -/
theorem NonCollapsingSolutionData.dPhi_eq (D : NonCollapsingSolutionData a b eps Lambda)
    {x : ℝ} (hx : x ∈ Icc a b) :
    partialV D.domainEps D.phiEps (a, x) = (1 - eps) * partialV D.domain D.phi (a, x) := by
  have hphi : DifferentiableOn ℝ D.phi D.domain :=
    D.solution.2.2.2.2.1.differentiableOn (by norm_num)
  have hphiEps : DifferentiableOn ℝ D.phiEps D.domainEps :=
    D.solutionEps.2.2.2.2.1.differentiableOn (by norm_num)
  have h := (trace_hasDerivWithinAt D.cone (hphi (a, x) (D.cone x hx))).const_mul (1 - eps)
  have hEps := trace_hasDerivWithinAt D.coneEps (hphiEps (a, x) (D.coneEps x hx))
  exact (uniqueDiffOn_Icc D.hab x hx).eq_deriv _ hEps
    (h.congr_of_mem D.scalar_data hx)

/-- Source L.2311-L.2317, L.2342-L.2345: construct the repaired trace from
actual frozen solution/data fields. Positivity of the perturbed radius
 derivative, both Raychaudhuri equations, and scalar derivative scaling are
proved from those fields. No logarithmic scaling premise is used. -/
noncomputable def NonCollapsingSolutionData.toTrace
    (D : NonCollapsingSolutionData a b eps Lambda) : NonCollapsingConeTrace a b eps where
  OmegaSq := fun x => D.OmegaSq (a, x)
  OmegaEpsSq := fun x => D.OmegaEpsSq (a, x)
  radius := fun x => D.radius (a, x)
  radiusEps := fun x => D.radiusEps (a, x)
  dRadius := fun x => partialV D.domain D.radius (a, x)
  dRadiusEps := fun x => partialV D.domainEps D.radiusEps (a, x)
  dPhi := fun x => partialV D.domain D.phi (a, x)
  dPhiEps := fun x => partialV D.domainEps D.phiEps (a, x)
  hle := D.hab.le
  hOmegaPos := fun x hx => D.solution.2.2.2.2.2.1 (a, x) (D.cone x hx)
  hOmegaEpsPos := fun x hx => D.solutionEps.2.2.2.2.2.1 (a, x) (D.coneEps x hx)
  hdRadiusPos := D.dRadius_pos
  hdRadiusEpsPos := fun x hx => by rw [D.dRadius_eq hx]; exact D.dRadius_pos x hx
  hradius := D.radius_data
  hdRadius := fun _ hx => D.dRadius_eq hx
  hscale := fun _ hx => D.dPhi_eq hx
  hbase := fun _ hx => solution_logGamma_derivative D.solution D.cone D.dRadius_pos hx
  hperturbed := fun _ hx => solution_logGamma_derivative D.solutionEps D.coneEps
    (fun x hx => by rw [D.dRadius_eq hx]; exact D.dRadius_pos x hx) hx
  hOmegaVertex := D.Omega_vertex
  hOmegaEpsVertex := D.OmegaEps_vertex
  hdRadiusVertex := D.dRadius_vertex

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2342-L.2345; consumers L.2351-L.2357, L.2380, L.2509-L.2511):
the formula applies directly to the actual solution fields and their frozen
within-domain outgoing radius derivatives. -/
theorem gammaFormulaOnCEps_of_solutionData (D : NonCollapsingSolutionData a b eps Lambda)
    {x : ℝ} (hx : x ∈ Icc a b) :
    Real.log (D.OmegaEpsSq (a, x) / partialV D.domainEps D.radiusEps (a, x)) =
      (1 - eps)^2 * Real.log (D.OmegaSq (a, x) / partialV D.domain D.radius (a, x)) +
        eps * (2 - eps) * Real.log 2 :=
  gammaFormulaOnCEps_actual D.toTrace x hx

/-- Source L.2303-L.2317: actual solution/data fields on the entire original
cone `u=a`, `a ≤ v < 0`. This minimal unfrozen carrier uses C^3 regularity
within the solution domains; no extension outside a source domain is required.
Vertex gauge values are from L.808-L.817 and L.2317. -/
structure NonCollapsingInteriorData (a eps Lambda : ℝ) where
  domain : Set (ℝ × ℝ)
  domainEps : Set (ℝ × ℝ)
  OmegaSq : ℝ × ℝ → ℝ
  OmegaEpsSq : ℝ × ℝ → ℝ
  radius : ℝ × ℝ → ℝ
  radiusEps : ℝ × ℝ → ℝ
  phi : ℝ × ℝ → ℝ
  phiEps : ℝ × ℝ → ℝ
  ha : a < 0
  solution : IsDoubleNullSolution 3 Lambda domain OmegaSq radius phi
  solutionEps : IsDoubleNullSolution 3 Lambda domainEps OmegaEpsSq radiusEps phiEps
  cone : ∀ x ∈ Ico a 0, (a, x) ∈ domain
  coneEps : ∀ x ∈ Ico a 0, (a, x) ∈ domainEps
  radius_data : ∀ x ∈ Ico a 0, radiusEps (a, x) = radius (a, x)
  scalar_data : ∀ x ∈ Ico a 0, phiEps (a, x) = (1 - eps) * phi (a, x)
  dRadius_pos : ∀ x ∈ Ico a 0, 0 < partialV domain radius (a, x)
  Omega_vertex : OmegaSq (a, a) = 1
  OmegaEps_vertex : OmegaEpsSq (a, a) = 1
  dRadius_vertex : partialV domain radius (a, a) = 1 / 2

/-- Source L.2303-L.2317: restriction of the actual original-cone data to a
compact subsegment, keeping the original frozen domains and derivatives. -/
noncomputable def NonCollapsingInteriorData.onSegment
    (D : NonCollapsingInteriorData a eps Lambda) (b : ℝ) (hb : b ∈ Ioo a 0) :
    NonCollapsingSolutionData a b eps Lambda where
  domain := D.domain
  domainEps := D.domainEps
  OmegaSq := D.OmegaSq
  OmegaEpsSq := D.OmegaEpsSq
  radius := D.radius
  radiusEps := D.radiusEps
  phi := D.phi
  phiEps := D.phiEps
  hab := hb.1
  solution := D.solution
  solutionEps := D.solutionEps
  cone := fun x hx => D.cone x ⟨hx.1, hx.2.trans_lt hb.2⟩
  coneEps := fun x hx => D.coneEps x ⟨hx.1, hx.2.trans_lt hb.2⟩
  radius_data := fun x hx => D.radius_data x ⟨hx.1, hx.2.trans_lt hb.2⟩
  scalar_data := fun x hx => D.scalar_data x ⟨hx.1, hx.2.trans_lt hb.2⟩
  dRadius_pos := fun x hx => D.dRadius_pos x ⟨hx.1, hx.2.trans_lt hb.2⟩
  Omega_vertex := D.Omega_vertex
  OmegaEps_vertex := D.OmegaEps_vertex
  dRadius_vertex := D.dRadius_vertex

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2342-L.2345): the actual quotient-lapse identity at every point of
the full half-open original cone, with no compact endpoint restriction. -/
theorem gammaFormulaOnCEps_interior (D : NonCollapsingInteriorData a eps Lambda)
    {v : ℝ} (hv : v ∈ Ico a 0) :
    Real.log (D.OmegaEpsSq (a, v) / partialV D.domainEps D.radiusEps (a, v)) =
      (1 - eps)^2 * Real.log (D.OmegaSq (a, v) / partialV D.domain D.radius (a, v)) +
        eps * (2 - eps) * Real.log 2 := by
  have hb : v / 2 ∈ Ioo a 0 := ⟨by linarith [hv.1, hv.2], by linarith [hv.2]⟩
  exact gammaFormulaOnCEps_of_solutionData (D.onSegment (v / 2) hb)
    ⟨hv.1, by linarith [hv.2]⟩

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2311, L.2322): equality up to a constant factor of actual field
traces implies the same equality of their frozen tangential derivatives.
The domains of the two solutions may differ. -/
theorem partialV_eq_of_scaled_cone_data {D DEps : Set (ℝ × ℝ)}
    {f fEps : ℝ × ℝ → ℝ} {u a b c : ℝ} (hab : a < b)
    (hcone : ∀ y ∈ Icc a b, (u, y) ∈ D)
    (hconeEps : ∀ y ∈ Icc a b, (u, y) ∈ DEps)
    (hf : DifferentiableOn ℝ f D) (hfEps : DifferentiableOn ℝ fEps DEps)
    (hdata : ∀ y ∈ Icc a b, fEps (u, y) = c * f (u, y))
    {x : ℝ} (hx : x ∈ Icc a b) :
    partialV DEps fEps (u, x) = c * partialV D f (u, x) := by
  have h := (trace_hasDerivWithinAt hcone (hf (u, x) (hcone x hx))).const_mul c
  have hEps := trace_hasDerivWithinAt hconeEps (hfEps (u, x) (hconeEps x hx))
  exact (uniqueDiffOn_Icc hab x hx).eq_deriv _ hEps (h.congr_of_mem hdata hx)

/-- Source L.2322-L.2328: minimal unfrozen actual solution/data fields on
the exterior cone. All regularity and all partial derivatives use the source
solution domains. Overlap matching is added separately below. -/
structure ExteriorSolutionFields (a eps Lambda VC V0 : ℝ) where
  domain : Set (ℝ × ℝ)
  domainEps : Set (ℝ × ℝ)
  OmegaSq : ℝ × ℝ → ℝ
  OmegaEpsSq : ℝ × ℝ → ℝ
  radius : ℝ × ℝ → ℝ
  radiusEps : ℝ × ℝ → ℝ
  phi : ℝ × ℝ → ℝ
  phiEps : ℝ × ℝ → ℝ
  hVCV0 : VC < V0
  solution : IsDoubleNullSolution 3 Lambda domain OmegaSq radius phi
  solutionEps : IsDoubleNullSolution 3 Lambda domainEps OmegaEpsSq radiusEps phiEps
  cone : ∀ x ∈ Icc VC V0, (a, x) ∈ domain
  coneEps : ∀ x ∈ Icc VC V0, (a, x) ∈ domainEps
  radius_data : ∀ x ∈ Icc VC V0, radiusEps (a, x) = radius (a, x)
  scalar_data : ∀ x ∈ Icc VC V0, phiEps (a, x) = (1 - eps) * phi (a, x)
  dRadius_pos : ∀ x ∈ Icc VC V0, 0 < partialV domain radius (a, x)

/-- Source L.2303, L.2322-L.2328: actual exterior fields with their overlap
matching to the original chart. The constructor `of_overlap` below derives
the radius-derivative matches by differentiating the source coordinate identity. -/
structure NonCollapsingExteriorData (D : NonCollapsingInteriorData a eps Lambda)
    (vC VC V0 : ℝ) extends ExteriorSolutionFields a eps Lambda VC V0 where
  hvC : vC ∈ Ico a 0
  jacobian : ℝ
  jacobian_pos : 0 < jacobian
  matchOmega : OmegaSq (a, VC) = jacobian * D.OmegaSq (a, vC)
  matchOmegaEps : OmegaEpsSq (a, VC) = jacobian * D.OmegaEpsSq (a, vC)
  matchRadius : partialV domain radius (a, VC) = jacobian * partialV D.domain D.radius (a, vC)
  matchRadiusEps : partialV domainEps radiusEps (a, VC) =
    jacobian * partialV D.domainEps D.radiusEps (a, vC)

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2322): unchanged exterior radius data imply equality of its actual
outgoing derivatives, including at `V=0` and the overlap endpoint. -/
theorem NonCollapsingExteriorData.dRadius_eq
    {D : NonCollapsingInteriorData a eps Lambda} (E : NonCollapsingExteriorData D vC VC V0)
    {x : ℝ} (hx : x ∈ Icc VC V0) :
    partialV E.domainEps E.radiusEps (a, x) = partialV E.domain E.radius (a, x) := by
  have hdata : ∀ y ∈ Icc VC V0, E.radiusEps (a, y) = 1 * E.radius (a, y) := by
    simpa using E.radius_data
  simpa using partialV_eq_of_scaled_cone_data E.hVCV0 E.cone E.coneEps
    (E.solution.2.2.2.1.differentiableOn (by norm_num))
    (E.solutionEps.2.2.2.1.differentiableOn (by norm_num)) hdata hx

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2322): the exterior scalar data imply the required scaling of its
actual within-domain outgoing derivative. -/
theorem NonCollapsingExteriorData.dPhi_eq
    {D : NonCollapsingInteriorData a eps Lambda} (E : NonCollapsingExteriorData D vC VC V0)
    {x : ℝ} (hx : x ∈ Icc VC V0) :
    partialV E.domainEps E.phiEps (a, x) = (1 - eps) * partialV E.domain E.phi (a, x) := by
  exact partialV_eq_of_scaled_cone_data E.hVCV0 E.cone E.coneEps
    (E.solution.2.2.2.2.1.differentiableOn (by norm_num))
    (E.solutionEps.2.2.2.2.1.differentiableOn (by norm_num)) E.scalar_data hx

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2303, L.2326): the actual quotient lapses agree across the overlap,
since the same positive coordinate multiplier occurs in numerator and denominator. -/
theorem NonCollapsingExteriorData.gamma_overlap
    {D : NonCollapsingInteriorData a eps Lambda} (E : NonCollapsingExteriorData D vC VC V0) :
    E.OmegaSq (a, VC) / partialV E.domain E.radius (a, VC) =
      D.OmegaSq (a, vC) / partialV D.domain D.radius (a, vC) ∧
    E.OmegaEpsSq (a, VC) / partialV E.domainEps E.radiusEps (a, VC) =
      D.OmegaEpsSq (a, vC) / partialV D.domainEps D.radiusEps (a, vC) := by
  rw [E.matchOmega, E.matchRadius, E.matchOmegaEps, E.matchRadiusEps]
  constructor <;> exact mul_div_mul_left _ _ E.jacobian_pos.ne'

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2342-L.2345; consumers L.2353-L.2357, L.2663-L.2664 and L.2681):
the actual quotient-lapse identity holds on the entire exterior cone segment,
including through `V=0`, by overlap matching and the exterior Raychaudhuri equation. -/
theorem gammaFormulaOnCEps_exterior
    {D : NonCollapsingInteriorData a eps Lambda} (E : NonCollapsingExteriorData D vC VC V0) :
    ∀ V ∈ Icc VC V0,
    Real.log (E.OmegaEpsSq (a, V) / partialV E.domainEps E.radiusEps (a, V)) =
      (1 - eps)^2 * Real.log (E.OmegaSq (a, V) / partialV E.domain E.radius (a, V)) +
        eps * (2 - eps) * Real.log 2 := by
  let f : ℝ → ℝ := fun y =>
    Real.log (E.OmegaEpsSq (a, y) / partialV E.domainEps E.radiusEps (a, y))
  let g : ℝ → ℝ := fun y =>
    (1 - eps)^2 * Real.log (E.OmegaSq (a, y) / partialV E.domain E.radius (a, y)) +
      eps * (2 - eps) * Real.log 2
  have hbase := fun y hy => solution_logGamma_derivative E.solution E.cone E.dRadius_pos
    (x := y) hy
  have hpert := fun y hy => solution_logGamma_derivative E.solutionEps E.coneEps
    (fun z hz => by rw [E.dRadius_eq hz]; exact E.dRadius_pos z hz) (x := y) hy
  have hf : ∀ y ∈ Icc VC V0, HasDerivWithinAt f
      ((1 - eps)^2 * (E.radius (a, y) * (partialV E.domain E.phi (a, y))^2 /
        partialV E.domain E.radius (a, y))) (Icc VC V0) y := by
    intro y hy
    have h := hpert y hy
    rw [E.radius_data y hy, E.dRadius_eq hy, E.dPhi_eq hy] at h
    convert h using 1
    ring
  have hg : ∀ y ∈ Icc VC V0, HasDerivWithinAt g
      ((1 - eps)^2 * (E.radius (a, y) * (partialV E.domain E.phi (a, y))^2 /
        partialV E.domain E.radius (a, y))) (Icc VC V0) y := by
    intro y hy
    simpa [g, add_comm] using
      ((hbase y hy).const_mul ((1 - eps)^2)).const_add (eps * (2 - eps) * Real.log 2)
  have hinit : f VC = g VC := by
    dsimp [f, g]
    rw [E.gamma_overlap.1, E.gamma_overlap.2]
    exact gammaFormulaOnCEps_interior D E.hvC
  exact eq_of_has_deriv_right_eq
    (fun y hy => (hf y (Ico_subset_Icc_self hy)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hy))
    (fun y hy => (hg y (Ico_subset_Icc_self hy)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hy))
    (fun y hy => (hf y hy).continuousWithinAt)
    (fun y hy => (hg y hy).continuousWithinAt) hinit

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2342-L.2345): the identity on both source portions of C_eps^+,
expressed entirely using actual metric fields and frozen radius derivatives.
There are no constants to choose and no restriction on eps beyond existence
of the source data. -/
theorem gammaFormulaOnCEps (D : NonCollapsingInteriorData a eps Lambda)
    (E : NonCollapsingExteriorData D vC VC V0) :
    (∀ v ∈ Ico a 0,
      Real.log (D.OmegaEpsSq (a, v) / partialV D.domainEps D.radiusEps (a, v)) =
        (1 - eps)^2 * Real.log (D.OmegaSq (a, v) / partialV D.domain D.radius (a, v)) +
          eps * (2 - eps) * Real.log 2) ∧
    (∀ V ∈ Icc VC V0,
      Real.log (E.OmegaEpsSq (a, V) / partialV E.domainEps E.radiusEps (a, V)) =
        (1 - eps)^2 * Real.log (E.OmegaSq (a, V) / partialV E.domain E.radius (a, V)) +
          eps * (2 - eps) * Real.log 2) :=
  ⟨fun _ hv => gammaFormulaOnCEps_interior D hv, gammaFormulaOnCEps_exterior E⟩

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2342-L.2345): a consumer using the landed NcAsym algebraic expression
can replace it by an actual positive lapse after the differential identity
has been proved. The expression is not used to define the actual lapse. -/
theorem actual_eq_NCAsym_gammaEpsilon {gamma gammaEps eps : ℝ}
    (hgamma : 0 < gamma) (hgammaEps : 0 < gammaEps)
    (hlog : Real.log gammaEps =
      (1 - eps)^2 * Real.log gamma + eps * (2 - eps) * Real.log 2) :
    gammaEps = NCAsym.gammaEpsilon gamma eps := by
  have hpos : 0 < NCAsym.gammaEpsilon gamma eps := by
    unfold NCAsym.gammaEpsilon
    positivity
  exact Real.log_injOn_pos hgammaEps hpos
    (hlog.trans (NCAsym.gammaFormulaOnCEps gamma eps hgamma).symm)

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2342-L.2345; NcAsym/Core consumer adapter): the landed closed
expression equals the actual quotient lapse on the original half-open cone. -/
theorem gammaFormulaOnCEps_interior_NCAsym (D : NonCollapsingInteriorData a eps Lambda)
    {v : ℝ} (hv : v ∈ Ico a 0) :
    D.OmegaEpsSq (a, v) / partialV D.domainEps D.radiusEps (a, v) =
      NCAsym.gammaEpsilon (D.OmegaSq (a, v) / partialV D.domain D.radius (a, v)) eps := by
  have hb : v / 2 ∈ Ioo a 0 := ⟨by linarith [hv.1, hv.2], by linarith [hv.2]⟩
  have hp := (D.onSegment (v / 2) hb).toTrace.gamma_pos
    (show v ∈ Icc a (v / 2) from ⟨hv.1, by linarith [hv.2]⟩)
  exact actual_eq_NCAsym_gammaEpsilon hp.1 hp.2 (gammaFormulaOnCEps_interior D hv)

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2342-L.2345; NcAsym/Core consumer adapter): the landed closed
expression equals the actual quotient lapse on the exterior cone. -/
theorem gammaFormulaOnCEps_exterior_NCAsym
    {D : NonCollapsingInteriorData a eps Lambda} (E : NonCollapsingExteriorData D vC VC V0)
    {V : ℝ} (hV : V ∈ Icc VC V0) :
    E.OmegaEpsSq (a, V) / partialV E.domainEps E.radiusEps (a, V) =
      NCAsym.gammaEpsilon (E.OmegaSq (a, V) / partialV E.domain E.radius (a, V)) eps := by
  have hp : 0 < E.OmegaSq (a, V) / partialV E.domain E.radius (a, V) :=
    div_pos (E.solution.2.2.2.2.2.1 (a, V) (E.cone V hV)) (E.dRadius_pos V hV)
  have hpEps : 0 < E.OmegaEpsSq (a, V) / partialV E.domainEps E.radiusEps (a, V) := by
    rw [E.dRadius_eq hV]
    exact div_pos (E.solutionEps.2.2.2.2.2.1 (a, V) (E.coneEps V hV)) (E.dRadius_pos V hV)
  exact actual_eq_NCAsym_gammaEpsilon hp hpEps (gammaFormulaOnCEps_exterior E V hV)

/-- Source L.2303: the inverse outgoing chart on V<0 is
`v=-|V|^(2n)=-(-V)^(2n)`. The polynomial representative suffices on the overlap. -/
noncomputable def inverseOutgoingChart (n : ℕ) (V : ℝ) : ℝ := -(-V)^(2*n)

/-- Source L.2326: the positive chart multiplier `dv/dV=2n |V|^(2n-1)`
on the negative overlap. -/
noncomputable def outgoingJacobian (n : ℕ) (V : ℝ) : ℝ :=
  (2*n : ℕ) * (-V)^(2*n-1)

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2303, L.2326): differentiate the source inverse outgoing chart. -/
theorem inverseOutgoingChart_hasDerivAt (n : ℕ) (V : ℝ) :
    HasDerivAt (inverseOutgoingChart n) (outgoingJacobian n V) V := by
  convert (((hasDerivAt_id V).neg).pow (2*n)).neg using 1
  · ext W
    simp [inverseOutgoingChart]
  · simp [outgoingJacobian]

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2303, L.2326): the source chart multiplier is positive for V<0. -/
theorem outgoingJacobian_pos {n : ℕ} (hn : 1 ≤ n) {V : ℝ} (hV : V < 0) :
    0 < outgoingJacobian n V := by
  have hn' : 0 < (2*n : ℕ) := by omega
  exact mul_pos (by exact_mod_cast hn') (pow_pos (neg_pos.mpr hV) _)

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2303, L.2326): differentiating the actual radius coordinate identity
on a compact overlap gives the transformation of the frozen outgoing partial.
This proves the matching derivative, rather than assuming it. -/
theorem partialV_chart_change {D DV : Set (ℝ × ℝ)} {r rV : ℝ × ℝ → ℝ}
    {u VC W jacobian : ℝ} {chart : ℝ → ℝ} (hVW : VC < W)
    (hcone : ∀ y ∈ Icc VC W, (u, chart y) ∈ D)
    (hconeV : ∀ y ∈ Icc VC W, (u, y) ∈ DV)
    (hr : DifferentiableWithinAt ℝ r D (u, chart VC))
    (hrV : DifferentiableWithinAt ℝ rV DV (u, VC))
    (hchart : HasDerivAt chart jacobian VC)
    (hdata : ∀ y ∈ Icc VC W, rV (u, y) = r (u, chart y)) :
    partialV DV rV (u, VC) = jacobian * partialV D r (u, chart VC) := by
  have hpath : HasDerivWithinAt (fun y => ((u, chart y) : ℝ × ℝ)) (0, jacobian)
      (Icc VC W) VC :=
    (hasDerivWithinAt_const VC (Icc VC W) u).prodMk hchart.hasDerivWithinAt
  have hc := hr.hasFDerivWithinAt.comp_hasDerivWithinAt VC hpath hcone
  have heq : fderivWithin ℝ r D (u, chart VC) (0, jacobian) =
      jacobian * partialV D r (u, chart VC) := by
    simpa [partialV] using
      (fderivWithin ℝ r D (u, chart VC)).map_smul jacobian ((0, 1) : ℝ × ℝ)
  rw [heq] at hc
  have hV := trace_hasDerivWithinAt hconeV hrV
  have hx : VC ∈ Icc VC W := ⟨le_rfl, hVW.le⟩
  exact (uniqueDiffOn_Icc hVW VC hx).eq_deriv _ hV (hc.congr_of_mem hdata hx)

/-- Source L.2303, L.2322-L.2328: construct actual exterior matching data from
the raw exterior fields, the source lapse matching values, and the radius
coordinate identity on an overlap segment. The two radius derivative matching
conditions are consequences; the perturbed radius match also uses unchanged
data. No renormalized-lapse or gamma-scaling equality is an input. -/
noncomputable def NonCollapsingExteriorData.of_overlap
    (D : NonCollapsingInteriorData a eps Lambda)
    (F : ExteriorSolutionFields a eps Lambda VC V0)
    (n : ℕ) (hn : 1 ≤ n) (hVC : VC < 0)
    (W : ℝ) (hVW : VC < W) (hWV0 : W ≤ V0)
    (hmap : ∀ V ∈ Icc VC W, inverseOutgoingChart n V ∈ Ico a 0)
    (hradius : ∀ V ∈ Icc VC W,
      F.radius (a, V) = D.radius (a, inverseOutgoingChart n V))
    (hOmega : F.OmegaSq (a, VC) =
      outgoingJacobian n VC * D.OmegaSq (a, inverseOutgoingChart n VC))
    (hOmegaEps : F.OmegaEpsSq (a, VC) =
      outgoingJacobian n VC * D.OmegaEpsSq (a, inverseOutgoingChart n VC)) :
    NonCollapsingExteriorData D (inverseOutgoingChart n VC) VC V0 where
  toExteriorSolutionFields := F
  hvC := hmap VC ⟨le_rfl, hVW.le⟩
  jacobian := outgoingJacobian n VC
  jacobian_pos := outgoingJacobian_pos hn hVC
  matchOmega := hOmega
  matchOmegaEps := hOmegaEps
  matchRadius := by
    have hx : VC ∈ Icc VC W := ⟨le_rfl, hVW.le⟩
    exact partialV_chart_change hVW
      (fun y hy => D.cone _ (hmap y hy))
      (fun y hy => F.cone y ⟨hy.1, hy.2.trans hWV0⟩)
      (D.solution.2.2.2.1.differentiableOn (by norm_num) _ (D.cone _ (hmap VC hx)))
      (F.solution.2.2.2.1.differentiableOn (by norm_num) _
        (F.cone VC ⟨le_rfl, F.hVCV0.le⟩))
      (inverseOutgoingChart_hasDerivAt n VC) hradius
  matchRadiusEps := by
    have hx : VC ∈ Icc VC W := ⟨le_rfl, hVW.le⟩
    have hrad : ∀ V ∈ Icc VC W,
        F.radiusEps (a, V) = D.radiusEps (a, inverseOutgoingChart n V) := by
      intro V hV
      rw [F.radius_data V ⟨hV.1, hV.2.trans hWV0⟩, hradius V hV,
        D.radius_data _ (hmap V hV)]
    exact partialV_chart_change hVW
      (fun y hy => D.coneEps _ (hmap y hy))
      (fun y hy => F.coneEps y ⟨hy.1, hy.2.trans hWV0⟩)
      (D.solutionEps.2.2.2.1.differentiableOn (by norm_num) _ (D.coneEps _ (hmap VC hx)))
      (F.solutionEps.2.2.2.1.differentiableOn (by norm_num) _
        (F.coneEps VC ⟨le_rfl, F.hVCV0.le⟩))
      (inverseOutgoingChart_hasDerivAt n VC) hrad

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2303): the polynomial overlap representative agrees with the landed
`B0.b0vOfV` source chart, so consumers can use their existing chart carrier. -/
theorem inverseOutgoingChart_eq_b0vOfV (n : ℕ) (V : ℝ) :
    inverseOutgoingChart n V = B0.b0vOfV n V := by
  have heven : Even (2*n) := ⟨n, by omega⟩
  unfold inverseOutgoingChart B0.b0vOfV
  rw [show (2 : ℝ) * (n : ℝ) = ((2*n : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, heven.pow_abs, heven.neg_pow]

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2326): the multiplier used in the constructor is exactly the source
`2n |V|^(2n-1)` on the overlap. -/
theorem outgoingJacobian_sourceFormula (n : ℕ) {V : ℝ} (hV : V < 0) :
    outgoingJacobian n V = 2 * (n : ℝ) * |V|^((2*n-1 : ℕ) : ℝ) := by
  rw [Real.rpow_natCast, abs_of_neg hV]
  simp [outgoingJacobian]

/-- Source L.2303, L.2322-L.2328: construct the actual exterior data using
the source chart and the undifferentiated radius identity alone. An overlap
segment and its domain mapping are produced in the proof, and its derivative
matching is supplied by `of_overlap`. The lapse matching values are exactly
the two source coordinate transformations at VC (the perturbed one is L.2326). -/
noncomputable def NonCollapsingExteriorData.of_sourceCharts
    (D : NonCollapsingInteriorData a eps Lambda)
    (F : ExteriorSolutionFields a eps Lambda VC V0)
    (n : ℕ) (hn : 1 ≤ n) (hVC : VC < 0)
    (hvC : inverseOutgoingChart n VC ∈ Ico a 0)
    (hradius : ∀ V ∈ Icc VC V0, V < 0 →
      F.radius (a, V) = D.radius (a, inverseOutgoingChart n V))
    (hOmega : F.OmegaSq (a, VC) =
      outgoingJacobian n VC * D.OmegaSq (a, inverseOutgoingChart n VC))
    (hOmegaEps : F.OmegaEpsSq (a, VC) =
      outgoingJacobian n VC * D.OmegaEpsSq (a, inverseOutgoingChart n VC)) :
    NonCollapsingExteriorData D (inverseOutgoingChart n VC) VC V0 := by
  let W := min (VC / 2) ((VC + V0) / 2)
  have hVW : VC < W := lt_min (by linarith) (by linarith [F.hVCV0])
  have hW0 : W < 0 := (min_le_left _ _).trans_lt (by linarith)
  have hWV0 : W ≤ V0 := (min_le_right _ _).trans (by linarith [F.hVCV0])
  have hmap : ∀ V ∈ Icc VC W, inverseOutgoingChart n V ∈ Ico a 0 := by
    intro V hV
    have hV0 : V < 0 := hV.2.trans_lt hW0
    have hp : (-V)^(2*n) ≤ (-VC)^(2*n) :=
      pow_le_pow_left₀ (by linarith) (by linarith [hV.1]) _
    refine ⟨hvC.1.trans ?_, ?_⟩
    · dsimp [inverseOutgoingChart]
      linarith
    · exact neg_neg_of_pos (pow_pos (neg_pos.mpr hV0) _)
  exact NonCollapsingExteriorData.of_overlap D F n hn hVC W hVW hWV0 hmap
    (fun V hV => hradius V ⟨hV.1, hV.2.trans hWV0⟩ (hV.2.trans_lt hW0)) hOmega hOmegaEps

/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(source L.2303-L.2328 and L.2342-L.2345): the full source conclusion from
actual solution/data fields, the landed source chart, and the raw metric
lapse overlap normalization. Radius and scalar derivative matching, the
log-gamma equations, and their integrated identity are all proved, not inputs.
Consumers BN-02, the radius/Hawking-mass computations, Garfinkle differences,
RR-65-1 and the renormalized outgoing coordinate can apply the corresponding
component directly to their actual squared metric lapses. -/
theorem gammaFormulaOnCEps_sourceCharts
    (D : NonCollapsingInteriorData a eps Lambda)
    (F : ExteriorSolutionFields a eps Lambda VC V0)
    (n : ℕ) (hn : 1 ≤ n) (hVC : VC < 0)
    (hvC : B0.b0vOfV n VC ∈ Ico a 0)
    (hradius : ∀ V ∈ Icc VC V0, V < 0 →
      F.radius (a, V) = D.radius (a, B0.b0vOfV n V))
    (hOmega : F.OmegaSq (a, VC) =
      (2 * (n : ℝ) * |VC|^((2*n-1 : ℕ) : ℝ)) * D.OmegaSq (a, B0.b0vOfV n VC))
    (hOmegaEps : F.OmegaEpsSq (a, VC) =
      (2 * (n : ℝ) * |VC|^((2*n-1 : ℕ) : ℝ)) * D.OmegaEpsSq (a, B0.b0vOfV n VC)) :
    (∀ v ∈ Ico a 0,
      Real.log (D.OmegaEpsSq (a, v) / partialV D.domainEps D.radiusEps (a, v)) =
        (1 - eps)^2 * Real.log (D.OmegaSq (a, v) / partialV D.domain D.radius (a, v)) +
          eps * (2 - eps) * Real.log 2) ∧
    (∀ V ∈ Icc VC V0,
      Real.log (F.OmegaEpsSq (a, V) / partialV F.domainEps F.radiusEps (a, V)) =
        (1 - eps)^2 * Real.log (F.OmegaSq (a, V) / partialV F.domain F.radius (a, V)) +
          eps * (2 - eps) * Real.log 2) := by
  have hvC' : inverseOutgoingChart n VC ∈ Ico a 0 := by
    simpa only [inverseOutgoingChart_eq_b0vOfV] using hvC
  have hradius' : ∀ V ∈ Icc VC V0, V < 0 →
      F.radius (a, V) = D.radius (a, inverseOutgoingChart n V) := by
    simpa only [inverseOutgoingChart_eq_b0vOfV] using hradius
  have hOmega' : F.OmegaSq (a, VC) =
      outgoingJacobian n VC * D.OmegaSq (a, inverseOutgoingChart n VC) := by
    simpa only [outgoingJacobian_sourceFormula n hVC, inverseOutgoingChart_eq_b0vOfV] using hOmega
  have hOmegaEps' : F.OmegaEpsSq (a, VC) =
      outgoingJacobian n VC * D.OmegaEpsSq (a, inverseOutgoingChart n VC) := by
    simpa only [outgoingJacobian_sourceFormula n hVC, inverseOutgoingChart_eq_b0vOfV] using hOmegaEps
  exact gammaFormulaOnCEps D
    (NonCollapsingExteriorData.of_sourceCharts D F n hn hVC hvC' hradius' hOmega' hOmegaEps')

end CriticalCollapse.GammaCe
