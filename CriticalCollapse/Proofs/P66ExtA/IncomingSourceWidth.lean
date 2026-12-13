module

public import CriticalCollapse.Proofs.RrChainA.Parameters
public import CriticalCollapse.Proofs.RrChainC.ComparabilityClosed
public import CriticalCollapse.Proofs.Gt36.BondiFields
public import CriticalCollapse.Proofs.P66ExtA.PerturbedSeamGeometry

@[expose] public section

namespace CriticalCollapse.P66ExtA

open Set Elem GammaCe Rrx294 NCData
set_option autoImplicit false

/-- P66-B, P66-CLOSE §5.2 and STRIP2-CLOSE §3.2. The negative part
of the prescribed outgoing integral chart has the background width
power. Its coefficient and the smallness thresholds are chosen before
the initial cone and before the perturbed data. -/
theorem incomingRadius_sourceWidth (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ ε₀ > 0, ε₀ ≤ 1/16 ∧ ∃ K ≥ (1 : ℝ),
    ∀ c ε a V₀ : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ε ∈ Ioc (0 : ℝ) ε₀ → a ∈ Ico (-U) 0 → a ≤ uEps ε → 0 ≤ V₀ →
      ∀ (D : NonCollapsingInteriorData (uEps ε) ε Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ ε)
          (epsilonVSeam n c Λ ε) V₀),
      let S := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      let vE := epsilonVSeam n c Λ ε
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ v ∈ Icc vE 0, v < 0 →
        E.radius (uEps ε,v) = D.radius (Eiib299.chartW n (uEps ε,v))) →
      (∀ v ∈ Icc vE 0, v < 0 →
        E.OmegaSq (uEps ε,v) = (2*(n : ℝ)*|v|^(2*(n : ℝ)-1))*
          D.OmegaSq (Eiib299.chartW n (uEps ε,v))) →
      let F := tildeV ε (c^2) |uEps ε|
        (fun v => E.OmegaSq (uEps ε,v)/partialV E.domain E.radius (uEps ε,v))
      ∀ v ∈ Icc vE 0,
        |F v| ≤ 1 ∧ |F v| ≤ K*|uEps ε|^((c^2+2)/(2*(n : ℝ))) := by
  obtain ⟨U₀,hU₀,A,hA,hChart⟩ := RrChainC.tildeVComparability n hn Λ hΛ
  obtain ⟨B,hB,ε₀,hε₀,hε₀₁,hParameter⟩ :=
    RrChainA.regionIIEpsilonPart2_parameterComparabilities hn hΛ
  let q := (2*(n : ℝ)-1)/(2*(n : ℝ))
  let p := (q+2)/(2*(n : ℝ))
  let K := max 1 (4*A*B*4)
  let U := min U₀ (K^(-p⁻¹))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : 0 < 2*(n : ℝ) := by positivity
  have hq : q ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hn2.le,(div_le_one hn2).mpr (by linarith)⟩
  have hp : 0 < p := div_pos (by linarith [hq.1]) hn2
  have hK : 0 < K := one_pos.trans_le (le_max_left _ _)
  refine ⟨U,lt_min hU₀ (Real.rpow_pos_of_pos hK _),ε₀,hε₀,hε₀₁,K,le_max_left _ _,?_⟩
  intro c ε a V₀ hc hε ha hab hV₀ D E S vE hSol hCenter hRadius hLapse F v hv
  have hε₁ : ε < 1 := hε.2.trans_lt (hε₀₁.trans_lt (by norm_num))
  have hb := uEps_neg hε.1
  have hT := abs_pos.mpr hb.ne
  have ha₀ : a ∈ Ico (-U₀) 0 := ⟨by linarith [ha.1,min_le_left U₀ (K^(-p⁻¹))],ha.2⟩
  have hCmp := (hChart c ε a V₀ hc hε.1 hε₁ ha₀ hab hV₀ D E hSol hCenter hRadius hLapse v hv).2.2.2
  have hSeam := (hParameter c ε hc hε.1 hε.2).1.2
  let d := c^2*(2-ε)/(2*(n : ℝ))
  have hd : d ≤ 2 := by
    have hq₁ : c^2 ≤ 1 := hc.symm ▸ hq.2
    apply (div_le_iff₀ hn2).mpr
    have h := mul_le_mul_of_nonneg_right hq₁ (by linarith : 0 ≤ 2-ε)
    linarith [h,hε.1]
  have hShift : |uEps ε| ^ (-ε*d) = (2 : ℝ)^d := by
    rw [bn01_abs_rpow, show -(-ε*d/ε) = d by field_simp [hε.1.ne']]
  have hFour : |uEps ε|^(-ε*d) ≤ 4 := by
    rw [hShift]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hd).trans_eq (by norm_num)
  have hExp : ((cEps c ε)^2+2)/(2*(n : ℝ)) = p+(-ε*d) := by
    dsimp [p,d,q,cEps]
    rw [← hc]
    ring
  rw [hExp,Real.rpow_add hT] at hSeam
  have hBound : |F v| ≤ K*|uEps ε|^p := calc
    _ ≤ 4*A*|v| := hCmp
    _ ≤ 4*A*|vE| := mul_le_mul_of_nonneg_left (abs_le_abs_of_nonpos hv.2 hv.1) (by positivity)
    _ ≤ 4*A*(B*(|uEps ε|^p*|uEps ε|^(-ε*d))) :=
      mul_le_mul_of_nonneg_left hSeam (by positivity)
    _ ≤ 4*A*(B*(|uEps ε|^p*4)) := by gcongr
    _ = (4*A*B*4)*|uEps ε|^p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hTsmall : |uEps ε| ≤ K^(-p⁻¹) := by
    rw [abs_of_neg hb]
    linarith [ha.1,min_le_right U₀ (K^(-p⁻¹))]
  have hUnit : K*|uEps ε|^p ≤ 1 := calc
    _ ≤ K*(K^(-p⁻¹))^p := by gcongr
    _ = 1 := by
      rw [← Real.rpow_mul hK.le,show -p⁻¹*p = -1 by field_simp [hp.ne'],
        Real.rpow_neg_one,mul_inv_cancel₀ hK.ne']
  exact ⟨hBound.trans hUnit,by simpa only [p,q,← hc] using hBound⟩

/-- Proposition 6.5 (TeX L.2686) and Proposition 6.6 (L.2779).
When two descriptions agree on the old outgoing cone, their source
integrals agree on the complete interval from the matching label to
zero. Radius derivatives are compared by differentiating the common
closed trace. -/
theorem incomingRadius_sourceChart_eqOn
    {b lo ε q : ℝ} (hlo : lo < 0) {D₁ D₂ : Set (ℝ × ℝ)}
    {Ω₁ r₁ Ω₂ r₂ : ℝ × ℝ → ℝ}
    (hCone₁ : ∀ v ∈ Icc lo 0, (b,v) ∈ D₁)
    (hCone₂ : ∀ v ∈ Icc lo 0, (b,v) ∈ D₂)
    (hr₁ : DifferentiableOn ℝ r₁ D₁) (hr₂ : DifferentiableOn ℝ r₂ D₂)
    (hRadius : EqOn (fun v => r₁ (b,v)) (fun v => r₂ (b,v)) (Icc lo 0))
    (hLapse : EqOn (fun v => Ω₁ (b,v)) (fun v => Ω₂ (b,v)) (Icc lo 0)) :
    EqOn
      (tildeV ε q |b| (fun v => Ω₁ (b,v)/partialV D₁ r₁ (b,v)))
      (fun v => ∫ t in (0 : ℝ)..v,
        (2*|b|^q/Gt36.bondiGamma D₂ Ω₂ r₂ (b,t))^(ε*(2-ε)))
      (Icc lo 0) := by
  intro v hv
  unfold tildeV
  apply intervalIntegral.integral_congr
  rw [uIcc_of_ge hv.2]
  intro t ht
  have ht' : t ∈ Icc lo 0 := ⟨hv.1.trans ht.1,ht.2⟩
  have hD₁ := trace_hasDerivWithinAt hCone₁ (hr₁ (b,t) (hCone₁ t ht'))
  have hD₂ := trace_hasDerivWithinAt hCone₂ (hr₂ (b,t) (hCone₂ t ht'))
  have hUnique := uniqueDiffOn_Icc hlo t ht'
  have hSlope : partialV D₁ r₁ (b,t) = partialV D₂ r₂ (b,t) :=
    ((hD₁.congr hRadius.symm (hRadius ht').symm).derivWithin hUnique).symm.trans
      (hD₂.derivWithin hUnique)
  simp only [Gt36.bondiGamma, hSlope, hLapse ht']

/-- Proposition 6.6, TeX L.2779 and L.2789–2793. For the prescribed
background cone, the negative width computed from its global quotient
lapse satisfies the uniform strip bounds. The actual matching label
and the chart integral are the ones used by the exterior bootstrap. -/
theorem incomingRadius_sourceWidth_on_background
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ ε₀ > 0, ε₀ ≤ 1/16 ∧ ∃ K ≥ (1 : ℝ),
    ∀ ε a V₀ : ℝ, ε ∈ Ioo (0 : ℝ) ε₀ → a ∈ Ico (-U) 0 →
      a ≤ uEps ε → 0 ≤ V₀ →
    let c := b0c n
    let b := uEps ε
    let vE := B0.b0Vchart n (vCurveEps c Λ ε b)
    let Dbg := B0.b0P n a V₀
    ∀ (D : NonCollapsingInteriorData b ε Λ)
      (E : NonCollapsingExteriorData D (epsilonSeam c Λ ε) vE V₀)
      (Ω r : ℝ × ℝ → ℝ),
    let S := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
    IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
    HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
    (∀ v ∈ Icc vE 0, v < 0 →
      E.radius (b,v) = D.radius (Eiib299.chartW n (b,v))) →
    (∀ v ∈ Icc vE 0, v < 0 →
      E.OmegaSq (b,v) = (2*(n : ℝ)*|v|^(2*(n : ℝ)-1))*
        D.OmegaSq (Eiib299.chartW n (b,v))) →
    DifferentiableOn ℝ r Dbg →
    (∀ v ∈ Icc vE 0, E.radius (b,v) = r (b,v) ∧ E.OmegaSq (b,v) = Ω (b,v)) →
    let lo := ∫ t in (0 : ℝ)..vE,
      (2*|b|^(c^2)/Gt36.bondiGamma Dbg Ω r (b,t))^(ε*(2-ε))
    |lo| ≤ 1 ∧ |lo| ≤ K*|b|^((c^2+2)/(2*(n : ℝ))) := by
  obtain ⟨U,hU,δ,hδ,hδ₁,K,hK,hWidth⟩ := incomingRadius_sourceWidth n hn Λ hΛ
  obtain ⟨δS,hδS,hSeam⟩ := sourceChart_perturbedSeamGeometry n hn Λ hΛ
  refine ⟨U,hU,min δ δS,lt_min hδ hδS,(min_le_left _ _).trans hδ₁,K,hK,?_⟩
  intro ε a V₀ he ha hab hV₀ c b vE Dbg D E Ω r S hSol hCenter hRad hLapse hr hData lo
  have heS : ε ∈ Ioo 0 δS := ⟨he.1,he.2.trans_le (min_le_right _ _)⟩
  have heW : ε ∈ Ioc 0 δ := ⟨he.1,he.2.le.trans (min_le_left _ _)⟩
  obtain ⟨_,_,_,hNeg,hCone⟩ := hSeam ε heS
  have hNeg' : vE < 0 := hNeg
  have hv : vE ∈ Icc vE 0 := ⟨le_rfl,hNeg'.le⟩
  have hE : ∀ v ∈ Icc vE 0, (b,v) ∈ E.domain :=
    fun v hv => E.cone v (Icc_subset_Icc_right hV₀ hv)
  have hBg : ∀ v ∈ Icc vE 0, (b,v) ∈ Dbg :=
    fun v hv => hCone a V₀ hab hV₀ (Icc_subset_Icc_right hV₀ hv)
  have hEq := incomingRadius_sourceChart_eqOn (ε := ε) (q := c^2) hNeg' hE hBg
    (E.solution.2.2.2.1.differentiableOn (by norm_num)) hr
    (fun v hv => (hData v hv).1) (fun v hv => (hData v hv).2) hv
  have hW := hWidth c ε a V₀ (b0c_sq_eq n hn) heW ha hab hV₀
    D E hSol hCenter hRad hLapse vE hv
  rw [hEq] at hW
  exact hW

end CriticalCollapse.P66ExtA
