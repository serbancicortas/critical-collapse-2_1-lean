module

public import CriticalCollapse.Proofs.BnChainC.GaugeDevelopment
public import CriticalCollapse.Proofs.BnChainC.CanonicalConeDevelopment
public import CriticalCollapse.Proofs.Cxt273.ThirdRestart
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Function B0 B0x287 BnChainB CextO DoubleNull Elem Geom LocRi191

/-- Graph node BN-12 (BRANCH-NEGATIVE L.344–365). Glue the actual
full-triangle forward solution to the compact retained portion of the
prescribed mixed development. The datum of the glued solution is the
literal area-radius parametrization of that development on the initial
cone. -/
theorem bn12_glueOnRetainedIntegralCone
    {n : ℕ} {Λ a V₀ ε X b rIn : ℝ} {rbg φbg Ωd rd φd ΩF rF φF : ℝ × ℝ → ℝ}
    {K centreDatum : ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a (uEps ε) X) (dataM a (uEps ε) X)
      centerLine centreDatum Ωd rd φd)
    (ha : a < uEps ε) (hb : uEps ε < b) (hbX : b ≤ X)
    (hDom : d.domain = kM a (uEps ε) X) (hrIn : 0 < rIn)
    (hMargin : rIn < d.radius (a,b))
    (hSlope : ∀ p ∈ d.domain, 0 < partialV d.domain d.radius p)
    (hK : IsIncrDiffeoOn 4 K (invFunOn K (forwardConeInterval n V₀ ε))
      (forwardConeInterval n V₀ ε) (Icc (uEps ε) X))
    (hTrace : ∀ V ∈ forwardConeInterval n V₀ ε,
      d.radius (uEps ε,K V) = rbg (uEps ε,V) ∧
      d.scalar (uEps ε,K V) = (1-ε)*φbg (uEps ε,V))
    (hMono : StrictMonoOn (fun V => rbg (uEps ε,V)) (forwardConeInterval n V₀ ε))
    (hForward : IsDevelopment 3 Λ (forwardRadius rbg V₀ ε) (forwardDatum n rbg φbg V₀ ε)
      (domainOfDependence (forwardRadius rbg V₀ ε)) ΩF rF φF) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDevelopment 3 Λ rIn (coneDatum a a b d.radius d.scalar) (domainOfDependence rIn) Ω r φ := by
  let t := uEps ε
  let D := kM a t b
  let I := forwardConeInterval n V₀ ε
  let χ := invFunOn K I
  have hSub : D ⊆ d.domain := by
    rw [hDom]
    exact fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hbX⟩
  have hUnique := gtContU_uniqueDiff_kM ha hb
  have hSolution := Model2.isDoubleNullSolution_mono d.solution hSub hUnique
  have hDeriv {p : ℝ × ℝ} (hp : p ∈ D) :
      partialV D d.radius p = partialV d.domain d.radius p :=
    Model2.partialV_subset hSub hUnique hp
      (d.solution.2.2.2.1.differentiableOn (by norm_num) _ (hSub hp))
  have hCentre (s : ℝ) (hs : (s,s) ∈ D) :=
    d.centre (s,s) ⟨hSub hs,rfl⟩
  have hRegCentre : Gt36Q.Gluing.GluingRegularCentre Λ D d.lapse d.radius := by
    refine ⟨fun s hs => (hCentre s hs).1,fun p hp hlt => d.positive p (hSub hp) hlt.ne,?_⟩
    intro s hs
    have hMap (x : ℝ) (hx : x ∈ Icc a t) : (x,x) ∈ D :=
      ⟨hx.1,hx.2,le_rfl,hx.2.trans hb.le⟩
    have hDiag := J0c.hasDerivWithinAt_diagonal
      (hSolution.2.2.2.1.differentiableOn (by norm_num) _ hs) hMap
    have hZero : HasDerivWithinAt (fun x => d.radius (x,x)) 0 (Icc a t) s :=
      (hasDerivWithinAt_const s (Icc a t) (0 : ℝ)).congr
        (fun x hx => (hCentre x (hMap x hx)).1) (hCentre s hs).1
    have hSum : partialU D d.radius (s,s) + partialV D d.radius (s,s) = 0 :=
      (uniqueDiffOn_Icc ha s ⟨hs.1,hs.2.1⟩).eq_deriv _ hDiag hZero
    have hv : partialV D d.radius (s,s) = 1/2 := (hDeriv hs).trans (hCentre s hs).2.1
    have hu : partialU D d.radius (s,s) = -1/2 := by linarith
    norm_num [hawkingMass,(hCentre s hs).1,(hCentre s hs).2.2.1,hu,hv]
  have hVertex : (a,a) ∈ D := ⟨le_rfl,ha.le,le_rfl,(ha.trans hb).le⟩
  have hχ : MapsTo χ (Icc t b) I :=
    hK.mapsTo_inv.comp (Icc_subset_Icc le_rfl hbX)
  have hTrace' (v : ℝ) (hv : v ∈ Icc t b) :
      d.radius (t,v) = rbg (t,χ v) ∧ d.scalar (t,v) = (1-ε)*φbg (t,χ v) := by
    have h := hTrace (χ v) (hχ hv)
    rwa [hK.rightInvOn (Icc_subset_Icc le_rfl hbX hv)] at h
  have hF := hForward.2.2.2.2.2.1
  exact BnChainC.bn12_development_of_source_cone hrIn ha hb hMargin hSolution hRegCentre
    (fun p hp => hDeriv hp ▸ hSlope p (hSub hp)) (hCentre a hVertex).2.2.1
    ((hDeriv hVertex).trans (hCentre a hVertex).2.1)
    (Cxt273.development_three_to_two hForward) ⟨hF.2.2.1,hF.2.2.2.1,hF.2.2.2.2.1⟩
    hχ hMono hTrace'

end CriticalCollapse.NonColl
