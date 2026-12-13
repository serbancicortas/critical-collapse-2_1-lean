module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.MixedPullback
public import CriticalCollapse.Proofs.BnChainA.NativeRegionalRestriction
public import CriticalCollapse.Proofs.BnChainA.JacobianChart

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 BnChainA DoubleNull Elem Geom LocRi191 P66ExtA

/-- Pull the native mixed development back along its nonnegative terminal
chart. The domain and the normalized terminal lapse use the same inverse. -/
theorem exteriorNative_pullback
    {n : ℕ} {Λ a t V₀ ε : ℝ} (hΛ : Λ < 0) (hat : a < t)
    (ht : t = uEps ε) (ht0 : t < 0) (hV₀ : 0 < V₀)
    {K Kinv J A : ℝ → ℝ} {Ωb rb φb : ℝ × ℝ → ℝ}
    (hK : IsIncrDiffeoOn 4 K Kinv (Icc (b0VGamma n t) V₀) (Icc t (K V₀)))
    (hK0 : t < K 0)
    (hJ : ∀ v ∈ Icc 0 V₀, HasDerivAt K (J v) v)
    (hBg : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb)
    (hSlope : ∀ v ∈ Icc 0 V₀, 0 < partialV (b0P n a V₀) rb (t,v))
    {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a t (K V₀)) (dataM a t (K V₀))
      centerLine A Ωd rd φd)
    (hDomain : d.domain = kM a t (K V₀))
    (hData : ∀ v ∈ Icc 0 V₀,
      let s := partialV (b0P n a V₀) rb (t,v)
      let γ := Gt36.bondiGamma (b0P n a V₀) Ωb rb (t,v)
      d.radius (t,K v) = rb (t,v) ∧ d.scalar (t,K v) = (1-ε)*φb (t,v) ∧
      d.lapse (t,K v) * J v = (2:ℝ)^(ε*(2-ε))*γ^((1-ε)^2)*s) :
    let T := bnTildeV n a V₀ Ωb rb ε
    let W := T V₀
    let H := K ∘ Function.invFunOn T (Icc 0 V₀)
    let Q := exteriorRectangle a t W
    let Ω := outgoingChartLapse (Icc 0 W) H d.lapse
    let r := outgoingChartField H d.radius
    let φ := outgoingChartField H d.scalar
    IsIncrDiffeoOn 4 T (Function.invFunOn T (Icc 0 V₀)) (Icc 0 V₀) (Icc 0 W) →
    outgoingChartDomain (Icc a t) (Icc 0 W) H d.domain = Q ∧
    IsDoubleNullSolution 3 Λ Q Ω r φ ∧
    (∀ p ∈ Q, 0 < r p ∧ 0 < partialV Q r p) ∧
    ∀ v ∈ Icc 0 V₀, r (t,T v) = rb (t,v) ∧ φ (t,T v) = (1-ε)*φb (t,v) ∧
      Ω (t,T v) = |t|^(-ε*(b0c n)^2*(2-ε))*Ωb (t,v) := by
  intro T W H Q Ω r φ hT
  have hOld : UniqueDiffOn ℝ (Icc (0:ℝ) V₀) := uniqueDiffOn_Icc hV₀
  have hVmem : V₀ ∈ Icc (b0VGamma n t) V₀ :=
    right_mem_Icc.mpr ((b0Vchart_neg ht0).le.trans hV₀.le)
  have h0mem : 0 ∈ Icc (b0VGamma n t) V₀ := ⟨(b0Vchart_neg ht0).le,hV₀.le⟩
  obtain ⟨hK',_⟩ := bnasm_native_chart_restrict hK h0mem hVmem hV₀
  have hT0 : T 0 = 0 := intervalIntegral.integral_same
  have hChart : IsIncrDiffeoOn 4 T (Function.invFunOn T (Icc 0 V₀))
      (Icc 0 V₀) (Icc (T 0) (T V₀)) := by simpa only [hT0] using hT
  let s := fun v => partialV (b0P n a V₀) rb (t,v)
  let γ := fun v => Gt36.bondiGamma (b0P n a V₀) Ωb rb (t,v)
  have hMap : MapsTo (fun v => (t,v)) (Icc 0 V₀) (b0P n a V₀) :=
    fun _ hv => ⟨hat.le,ht0,(b0Vchart_neg ht0).le.trans hv.1,hv.2⟩
  have hTrace (v : ℝ) (hv : v ∈ Icc 0 V₀) :=
    GammaCe.trace_hasDerivWithinAt hMap
      (hBg.2.2.2.1.differentiableOn (by decide) _ (hMap hv))
  obtain ⟨hRect,hPos,_,hTerm⟩ :=
    exteriorFullRectangle_of_mixed hΛ hat hV₀ hChart hK' hK0 d hDomain
      (fun v hv => by
        have h := hData v hv
        exact ⟨((hJ v hv).hasDerivWithinAt.derivWithin (hOld v hv)).symm ▸ h.2.2,h.1,h.2.1⟩)
      (fun v hv => (hTrace v hv).differentiableWithinAt)
      (fun v hv => (hTrace v hv).derivWithin (hOld v hv) ▸ hSlope v hv)
  simp only [hT0] at hRect hPos hTerm
  refine ⟨?_,hRect,hPos,?_⟩
  · rw [hDomain]
    ext p
    constructor
    · exact fun hp => hp.1
    · intro hp
      have hRange := hK'.mapsTo (hT.mapsTo_inv hp.2)
      exact ⟨hp,⟨hp.1.1,hp.1.2,hp.1.2.trans (hK0.le.trans hRange.1),hRange.2⟩⟩
  have hSub : regionExt a V₀ ⊆ b0P n a V₀ := fun _ hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hDv (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      partialV (regionExt a V₀) rb (t,v) = s v :=
    Model2.partialV_subset hSub (CovRootA.uniqueDiffOn_regionExt hV₀)
      (show (t,v) ∈ regionExt a V₀ from ⟨hat.le,ht0,hv⟩)
      (hBg.2.2.2.1.differentiableOn (by decide) _ (hMap hv))
  have hLapse (v : ℝ) (hv : v ∈ Icc 0 V₀) : 0 < Ωb (t,v) := hBg.2.2.2.2.2.1 _ (hMap hv)
  intro v hv
  obtain ⟨hr,hφ,hΩ⟩ := hTerm v hv
  refine ⟨hr,hφ,?_⟩
  have hBgExt := Model2.isDoubleNullSolution_mono hBg hSub (CovRootA.uniqueDiffOn_regionExt hV₀)
  have hDer := (bn10i_coordinate_derivative (n := n) hV₀ (ht ▸ ⟨hat.le,ht0⟩)
    hBgExt.2.2.1 hBgExt.2.2.2.1
    (fun z hz => ht ▸ hLapse z hz) (fun z hz => ht ▸ ((hDv z hz).symm ▸ hSlope z hz)) v hv).2
  change Ω (t,T v) = (2:ℝ)^(ε*(2-ε))*γ v^((1-ε)^2)*s v /
    derivWithin T (Icc 0 V₀) v at hΩ
  rw [hΩ,hDer]
  unfold bnTildeJacobian
  rw [← ht,hDv v hv]
  let x := |t|
  let q := b0c n ^ (2:ℕ)
  let p := ε*(2-ε)
  have hx : 0 < x := abs_pos.mpr ht0.ne
  have hγ : 0 < γ v := div_pos (hLapse v hv) (hSlope v hv)
  have hxp : 0 < x^q := Real.rpow_pos_of_pos hx _
  have hBoth : (1-ε)^2+p = 1 := by dsimp [p]; ring
  change (2:ℝ)^p*γ v^((1-ε)^2)*s v / ((2*x^q/γ v)^p) =
    x^(-ε*q*(2-ε))*Ωb (t,v)
  rw [Real.div_rpow (by positivity : 0 ≤ 2*x^q) hγ.le,
    Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hxp.le, div_div_eq_mul_div]
  rw [show ((2:ℝ)^p*γ v^((1-ε)^2)*s v)*γ v^p =
    (2:ℝ)^p*(γ v^((1-ε)^2)*γ v^p)*s v by ring,
    ← Real.rpow_add hγ,hBoth,Real.rpow_one]
  have hGS : γ v*s v = Ωb (t,v) := div_mul_cancel₀ _ (hSlope v hv).ne'
  rw [mul_assoc, hGS, mul_div_mul_left _ _ (Real.rpow_pos_of_pos two_pos p).ne',
    div_eq_mul_inv, ← Real.rpow_neg hxp.le, ← Real.rpow_mul hx.le]
  rw [show q * -p = -ε*q*(2-ε) by dsimp [p]; ring, mul_comm]

end CriticalCollapse.Cond
