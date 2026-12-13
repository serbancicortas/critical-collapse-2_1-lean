module

public import CriticalCollapse.Proofs.BnChainA.FixedConeCompactRange
public import CriticalCollapse.Proofs.Ri211.BndPos

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology NCData Rrx294 RrChainA B0 Elem

/-- Graph node BNASM-C0, direct native Region-I row on the fixed cone
. The actual compact
curve margin puts every Region-I cone point in the past of a centre point
for all sufficiently small epsilon. The radius wave equation then proves
the native lower bound 1/2 directly from the full source centre datum.
No regional quantitative estimate or literal radius quotient is assumed. -/
theorem bnasmC0_regionI_native_from_centre {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∀ uIn : ℝ, -1 ≤ uIn → uIn < 0 →
    ∃ εStar > 0, εStar ≤ 1/16 ∧
    ∀ ε ∈ Ioo 0 εStar, ∀ c : ℝ,
    c^2=(2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ (a : ℝ → ℝ) (Ω r φ : ℝ × ℝ → ℝ),
    let D := regionIEps uIn (uEps ε) c Λ ε
    IsDoubleNullSolution 3 Λ D Ω r φ → HasCenterData D a Ω r φ →
    ∀ v : ℝ, (uIn,v) ∈ D → (1/2:ℝ) ≤ partialV D r (uIn,v) := by
  obtain ⟨Klo,hKlo,margin⟩ := bnasmC0_regionI_native_margin hn hΛ
  intro uIn hu1 hu0
  let b := -(Klo*|uIn|^(3:ℝ))
  have hb : b < 0 := neg_neg_of_pos
    (mul_pos hKlo (Real.rpow_pos_of_pos (abs_pos.mpr hu0.ne) _))
  have ht : ∀ᶠ ε : ℝ in 𝓝[>] 0, b < uEps ε :=
    (bn01_tendsto_zero.mono_right nhdsWithin_le_nhds).eventually
      (eventually_gt_nhds hb)
  obtain ⟨cap,hcap,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  refine ⟨min cap (1/16),lt_min hcap (by norm_num),min_le_right _ _,?_⟩
  intro ε hε c hc a Ω r φ D sol center v hv
  have hε16 : ε ≤ 1/16 := hε.2.le.trans (min_le_right _ _)
  have hparam := Ria279.r63b3srcClipped_epsParameters8 hn hΛ hc hε.1.le hε16
  have hpar := (Riabc272.riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam
  have hce : cEps c ε ≠ 0 := by
    intro hz
    have hh := hpar.1
    simp only [hz] at hh
    norm_num at hh
  have hvb : v ≤ b := hv.2.2.2.trans (margin uIn hu1 hu0 c ε hc hε.1.le hε16).1
  have hv0 : v < 0 := hvb.trans_lt hb
  have htime : v ≤ uEps ε := hvb.trans
    (hsmall ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩).le
  have coeff : 0 ≤ curveCoeffEps c Λ ε := by
    unfold curveCoeffEps
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hseg (t : ℝ) (ht : t ∈ Icc uIn v) : (t,v) ∈ D := by
    have ht0 : t < 0 := ht.2.trans_lt hv0
    have habs : |t| ≤ |uIn| := by
      rw [abs_of_neg ht0,abs_of_neg hu0]
      linarith [ht.1]
    have hcurve : vCurveEps c Λ ε uIn ≤ vCurveEps c Λ ε t := by
      rw [rrP_curveFormula hce,rrP_curveFormula hce]
      exact neg_le_neg (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) habs (by positivity)) coeff)
    exact ⟨ht.1,ht.2.trans htime,ht.2,hv.2.2.2.trans hcurve⟩
  have hc := (center.2 (v,v) (hseg v ⟨hv.2.2.1,le_rfl⟩) rfl).1
  have hmono := Ri211.bndPos_segment sol hΛ.le hv.2.2.1 hseg
    (fun t ht => (center.1 _ (hseg t ht)).1)
  rwa [hc] at hmono

/-- Graph node BNASM-C0, actual Region-I fixed-cone application
. Both the native radial lower row and the
positive compact chart coefficient are now proved internally from the
source solution/centre data and its old-V representation. This route
does not use the false literal centre-ratio clause of R63B-5. The other
three regional applications remain separate obligations. -/
theorem bnasmC0_regionI_direct_source_solutions {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∀ uIn : ℝ, -1 ≤ uIn → uIn < 0 →
    ∃ εStar > 0, ∃ cI > 0,
    ∀ ε ∈ Ioo 0 εStar, ∀ c : ℝ,
    c^2=(2*(n:ℝ)-1)/(2*(n:ℝ)) →
    uIn ≤ uEps ε → uIn < vCurveEps c Λ ε uIn →
    ∀ (a : ℝ → ℝ) (Ω r φ ΩV rV φV : ℝ × ℝ → ℝ),
    let D := regionIEps uIn (uEps ε) c Λ ε
    let DV := toUV n '' D
    IsDoubleNullSolution 3 Λ D Ω r φ → HasCenterData D a Ω r φ →
    IsDoubleNullSolution 3 Λ DV ΩV rV φV →
    (∀ p ∈ D, rV (toUV n p)=r p) →
    ∀ v : ℝ, (uIn,v) ∈ D → cI ≤ partialV DV rV (uIn,b0Vchart n v) := by
  intro uIn hu1 hu0
  obtain ⟨cap,hcap,hcap16,native⟩ := bnasmC0_regionI_native_from_centre hn hΛ uIn hu1 hu0
  obtain ⟨cI,hcI,transfer⟩ := bnasmC0_regionI_from_source_solutions hn hΛ uIn hu1 hu0
  refine ⟨cap,hcap,cI,hcI,?_⟩
  intro ε hε c hc htime horder a Ω r φ ΩV rV φV D DV sol center solV same
  exact transfer c ε hc hε.1.le (hε.2.le.trans hcap16) htime horder
    Ω r φ ΩV rV φV sol solV same
    (fun v hv => (by norm_num : (1/4:ℝ) ≤ 1/2).trans
      (native ε hε c hc a Ω r φ sol center v hv))

end CriticalCollapse.BnChainA
