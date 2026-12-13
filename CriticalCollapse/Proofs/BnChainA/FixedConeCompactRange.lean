module

public import CriticalCollapse.Proofs.BnChainA.FixedConeRegionI
public import CriticalCollapse.Proofs.RrChainA.RegionGeometry
public import CriticalCollapse.Proofs.B0.Regions

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set NCData Rrx294 RrChainA B0 Elem

/-- Graph node BNASM-C0, RR-P fixed-cone containment
: the actual
Region-I separating curve stays uniformly below a fixed negative native
endpoint at u_in. The compact coefficient is constructed from the source
parameter box, before the cone, epsilon and fields. -/
theorem bnasmC0_regionI_native_margin {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ Klo > 0, ∀ uIn : ℝ, -1 ≤ uIn → uIn < 0 →
      ∀ c ε : ℝ, c^2=(2*(n:ℝ)-1)/(2*(n:ℝ)) →
      0 ≤ ε → ε ≤ 1/16 →
      vCurveEps c Λ ε uIn ≤ -(Klo*|uIn|^(3:ℝ)) ∧
        -(Klo*|uIn|^(3:ℝ)) < 0 := by
  obtain ⟨Klo,hKlo,Khi,hKhi,coeff⟩ := rrP_uniformCurveCoefficient hn hΛ
  refine ⟨Klo,hKlo,?_⟩
  intro uIn hu1 hu0 c ε hc hε0 hε1
  have hparam := Ria279.r63b3srcClipped_epsParameters8 hn hΛ hc hε0 hε1
  have hpar := (Riabc272.riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam
  have hce : cEps c ε ≠ 0 := by
    intro hz
    have hh := hpar.1
    simp only [hz] at hh
    norm_num at hh
  have hU : 0 < |uIn| := abs_pos.mpr hu0.ne
  have hU1 : |uIn| ≤ 1 := by rw [abs_of_neg hu0]; linarith
  have hp : |uIn|^(3:ℝ) ≤ |uIn|^((cEps c ε)^2+2) :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith [hpar.2.1])
  have hK := (coeff c ε hc hε0 hε1).1
  have hprod : Klo*|uIn|^(3:ℝ) ≤ curveCoeffEps c Λ ε*|uIn|^((cEps c ε)^2+2) :=
    mul_le_mul hK hp (by positivity) (hKlo.le.trans hK)
  rw [rrP_curveFormula hce]
  exact ⟨neg_le_neg hprod,neg_neg_of_pos (mul_pos hKlo (Real.rpow_pos_of_pos hU _))⟩

/-- Graph node BNASM-C0, RR-P common compact range
: all actual
Region-I points of the fixed initial cone lie in one closed old-V interval
strictly to the left of zero, simultaneously for every admissible epsilon.
No compact-containment or endpoint-margin estimate is supplied as a premise. -/
theorem bnasmC0_regionI_source_range {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∀ uIn : ℝ, -1 ≤ uIn → uIn < 0 →
    ∃ A B : ℝ, A < B ∧ B < 0 ∧
      ∀ c ε v : ℝ, c^2=(2*(n:ℝ)-1)/(2*(n:ℝ)) →
        0 ≤ ε → ε ≤ 1/16 →
        (uIn,v) ∈ regionIEps uIn (uEps ε) c Λ ε →
        b0Vchart n v ∈ Icc A B := by
  obtain ⟨Klo,hKlo,margin⟩ := bnasmC0_regionI_native_margin hn hΛ
  intro uIn hu1 hu0
  let b := -(Klo*|uIn|^(3:ℝ))
  have hb : b < 0 := neg_neg_of_pos
    (mul_pos hKlo (Real.rpow_pos_of_pos (abs_pos.mpr hu0.ne) _))
  let B := b0Vchart n b
  let A := min (b0Vchart n uIn) B-1
  have hAB : A < B := by dsimp only [A]; linarith [min_le_right (b0Vchart n uIn) B]
  refine ⟨A,B,hAB,b0Vchart_neg hb,?_⟩
  intro c ε v hc hε0 hε1 hp
  have hvb : v ≤ b := hp.2.2.2.trans (margin uIn hu1 hu0 c ε hc hε0 hε1).1
  have hv : v < 0 := hvb.trans_lt hb
  have hn1 : 1 ≤ n := by omega
  refine ⟨?_,(b0Vchart_le_iff hn1 hv hb).2 hvb⟩
  have hlo := (b0Vchart_le_iff hn1 hu0 hv).2 hp.2.2.1
  exact (show A ≤ b0Vchart n uIn by
    dsimp only [A]; linarith [min_le_left (b0Vchart n uIn) B]).trans hlo

/-- Graph node BNASM-C0, actual Region-I fixed-cone coefficient
: the polynomial
native-to-old-V Jacobian has an explicit positive uniform lower bound on
the actual Region-I initial-cone range. Both the common range and the
coefficient are constructed before epsilon and before any solution fields. -/
theorem bnasmC0_regionI_source_coefficient {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∀ uIn : ℝ, -1 ≤ uIn → uIn < 0 →
    ∃ cI > 0, ∀ c ε v : ℝ,
      c^2=(2*(n:ℝ)-1)/(2*(n:ℝ)) → 0 ≤ ε → ε ≤ 1/16 →
      (uIn,v) ∈ regionIEps uIn (uEps ε) c Λ ε →
      cI ≤ GammaCe.outgoingJacobian n (b0Vchart n v)/4 := by
  intro uIn hu1 hu0
  obtain ⟨A,B,hAB,hB,range⟩ := bnasmC0_regionI_source_range hn hΛ uIn hu1 hu0
  obtain ⟨hpos,hmono⟩ := bnasmC0_regionI_chart_minimum (by omega : 1 ≤ n) hB
  refine ⟨GammaCe.outgoingJacobian n B/4,hpos,?_⟩
  intro c ε v hc hε0 hε1 hp
  exact div_le_div_of_nonneg_right
    (hmono _ (range c ε v hc hε0 hε1 hp).2) (by norm_num)

/-- Graph node BNASM-C0, actual Region-I radial row on the fixed cone
: native and
old-V representations of the regional solution give the outgoing lower
bound on their actual source domains. The covariance identity and common
compact margin are proved internally, including the cone endpoints.
The source native lower row is an analytic input, not a named graph export. -/
theorem bnasmC0_regionI_from_source_solutions {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∀ uIn : ℝ, -1 ≤ uIn → uIn < 0 →
    ∃ cI > 0, ∀ c ε : ℝ,
      c^2=(2*(n:ℝ)-1)/(2*(n:ℝ)) → 0 ≤ ε → ε ≤ 1/16 →
      uIn ≤ uEps ε → uIn < vCurveEps c Λ ε uIn →
      ∀ (Ω r φ ΩV rV φV : ℝ × ℝ → ℝ),
      let D := regionIEps uIn (uEps ε) c Λ ε
      let DV := toUV n '' D
      IsDoubleNullSolution 3 Λ D Ω r φ →
      IsDoubleNullSolution 3 Λ DV ΩV rV φV →
      (∀ p ∈ D, rV (toUV n p)=r p) →
      (∀ v : ℝ, (uIn,v) ∈ D → (1/4:ℝ) ≤ partialV D r (uIn,v)) →
      ∀ v : ℝ, (uIn,v) ∈ D → cI ≤ partialV DV rV (uIn,b0Vchart n v) := by
  intro uIn hu1 hu0
  obtain ⟨cI,hcI,coefficient⟩ := bnasmC0_regionI_source_coefficient hn hΛ uIn hu1 hu0
  refine ⟨cI,hcI,?_⟩
  intro c ε hc hε0 hε1 htime horder Ω r φ ΩV rV φV D DV hs hsV hdata hlower v hv
  have hn1 : 1 ≤ n := by omega
  have hce : cEps c ε ≠ 0 := by
    have hparam := Ria279.r63b3srcClipped_epsParameters8 hn hΛ hc hε0 hε1
    have hpar := (Riabc272.riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam
    intro hz
    have hh := hpar.1
    simp only [hz] at hh
    norm_num at hh
  have hcurve : vCurveEps c Λ ε uIn < 0 := vCurveEps_neg c Λ ε uIn hΛ hce hu0
  let lo := b0Vchart n uIn
  let hi := b0Vchart n (vCurveEps c Λ ε uIn)
  have hwidth : lo < hi := (b0Vchart_lt_iff hn1 hu0 hcurve).2 horder
  have hhi : hi < 0 := b0Vchart_neg hcurve
  have hW (W : ℝ) (hmem : W ∈ Icc lo hi) :
      (uIn,GammaCe.inverseOutgoingChart n W) ∈ D := by
    have hW0 : W < 0 := hmem.2.trans_lt hhi
    have hiW : GammaCe.inverseOutgoingChart n W=b0vOfV n W :=
      GammaCe.inverseOutgoingChart_eq_b0vOfV n W
    rw [hiW]
    refine ⟨le_rfl,htime,?_,?_⟩
    · apply (b0Vchart_le_iff hn1 hu0 (b0vOfV_neg hW0)).mp
      rw [b0Vchart_b0vOfV hn1 hW0]
      exact hmem.1
    · apply (b0Vchart_le_iff hn1 (b0vOfV_neg hW0) hcurve).mp
      rw [b0Vchart_b0vOfV hn1 hW0]
      exact hmem.2
  have heW (W : ℝ) (hmem : W ∈ Icc lo hi) :
      toUV n (uIn,GammaCe.inverseOutgoingChart n W)=(uIn,W) := by
    simp only [toUV,GammaCe.inverseOutgoingChart_eq_b0vOfV,
      b0Vchart_b0vOfV hn1 (hmem.2.trans_lt hhi)]
  have hWV (W : ℝ) (hmem : W ∈ Icc lo hi) : (uIn,W) ∈ DV := by
    exact ⟨(uIn,GammaCe.inverseOutgoingChart n W),hW W hmem,heW W hmem⟩
  have hcov := bnasmC0_closed_cone_covariance hwidth hW hWV
    (fun W hW' => hs.2.2.2.1.differentiableOn (by norm_num) _ (hW W hW'))
    (fun W hW' => hsV.2.2.2.1.differentiableOn (by norm_num) _ (hWV W hW'))
    (fun W _ => GammaCe.inverseOutgoingChart_hasDerivAt n W)
    (fun W hW' => by
      have he := hdata _ (hW W hW')
      rw [heW W hW'] at he
      exact he)
  have hv0 : v < 0 := hv.2.2.2.trans_lt hcurve
  have hvRange : b0Vchart n v ∈ Icc lo hi :=
    ⟨(b0Vchart_le_iff hn1 hu0 hv0).2 hv.2.2.1,
      (b0Vchart_le_iff hn1 hv0 hcurve).2 hv.2.2.2⟩
  have hback : GammaCe.inverseOutgoingChart n (b0Vchart n v)=v := by
    rw [GammaCe.inverseOutgoingChart_eq_b0vOfV]
    have hbneg := b0vOfV_neg (n := n) (b0Vchart_neg (n := n) hv0)
    apply le_antisymm
    · apply (b0Vchart_le_iff hn1 hbneg hv0).mp
      rw [b0Vchart_b0vOfV hn1 (b0Vchart_neg hv0)]
    · apply (b0Vchart_le_iff hn1 hv0 hbneg).mp
      rw [b0Vchart_b0vOfV hn1 (b0Vchart_neg hv0)]
  rw [hcov _ hvRange,hback]
  exact (coefficient c ε v hc hε0 hε1 hv).trans (by
    calc
      GammaCe.outgoingJacobian n (b0Vchart n v)/4 =
          GammaCe.outgoingJacobian n (b0Vchart n v)*(1/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlower v hv)
        (GammaCe.outgoingJacobian_pos hn1 (b0Vchart_neg hv0)).le)

end CriticalCollapse.BnChainA
