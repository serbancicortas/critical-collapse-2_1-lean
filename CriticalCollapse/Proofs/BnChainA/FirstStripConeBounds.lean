module

public import CriticalCollapse.Proofs.BnChainA.NativeConeBounds
public import CriticalCollapse.Proofs.RiiEps.FirstPhysicalChart
public import CriticalCollapse.Proofs.RrChainA.RegionGeometry

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Elem NCData Rrx294 RrChainA RiiEps

/-- Graph node BNASM-C0, first-strip chart factor: RR-P's logarithmic width at the
actual seam bounds the first-strip Jacobian away from zero, uniformly
in epsilon. The derivative is taken on the closed first-strip interval. -/
theorem bnasmC0_firstStrip_chart (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ ε₀ > 0, ε₀ ≤ 1/16 ∧
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ ε ∈ Ioc 0 ε₀, ∀ a : ℝ, -1 ≤ a → a < epsilonVSeam n c Λ ε →
    uEps ε ≤ epsilonSeam c Λ ε →
    let I := Icc a (epsilonVSeam n c Λ ε)
    ∀ V ∈ I,
      HasDerivWithinAt (firstChartCoordinate n ε) (firstChartFactor n ε V) I V ∧
      Real.exp (-8*Real.log 2) ≤ firstChartFactor n ε V ∧
      firstChartFactor n ε V ≤ 4*(n:ℝ)+1 := by
  obtain ⟨ε₀,hε₀,hcap,width⟩ := rrP_regionWidths hn hΛ
  refine ⟨ε₀,hε₀,hcap,?_⟩
  intro c hc ε hε a ha _ hab I V hV
  have hneg := uEps_neg hε.1
  have hu : -1 ≤ uEps ε := by
    have hb : |uEps ε| ≤ 1 := by
      rw [abs_uEps]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (one_div_pos.mpr hε.1).le)
    rw [abs_of_neg hneg] at hb
    linarith
  have hm : (uEps ε,epsilonSeam c Λ ε) ∈ regionIEps (uEps ε) (uEps ε) c Λ ε :=
    ⟨le_rfl,le_rfl,hab,le_rfl⟩
  obtain ⟨_,hseam,_,_,_,_,hlog,_⟩ := width c ε (uEps ε) hc hε.1 hε.2 hu _ hm
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (2*(n : ℝ)) := by positivity
  have hs : 0 < |epsilonSeam c Λ ε| := abs_pos.mpr hseam.ne
  have hVS : epsilonVSeam n c Λ ε < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos hs _)
  have hVneg := hV.2.trans_lt hVS
  have hε1 : ε ≤ 1 := hε.2.trans (hcap.trans (by norm_num))
  have hlogS : Real.log (-epsilonVSeam n c Λ ε) =
      Real.log |epsilonSeam c Λ ε| / (2*(n:ℝ)) := by
    rw [epsilonVSeam, neg_neg, Real.log_rpow hs]
    ring
  have hlogV := Real.log_le_log (neg_pos.mpr hVS) (by linarith [hV.2] : -epsilonVSeam n c Λ ε ≤ -V)
  rw [hlogS] at hlogV
  have hweighted : -4*Real.log 2 ≤ (2*(n:ℝ))*(ε*Real.log (-V)) := by
    have h₁ : -4*Real.log 2 ≤ ε*Real.log |epsilonSeam c Λ ε| := by
      nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le
        (Real.log |epsilonSeam c Λ ε|)) hε.1.le]
    have h₂ := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hnpos).mp hlogV) hε.1.le
    nlinarith only [h₁,h₂]
  have hln : Real.log (-V) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [ha.trans hV.1])
  let m := (2*(n:ℝ)-1)*(2-ε)
  have hm₀ : 0 ≤ m := mul_nonneg (by linarith) (by linarith)
  have hm₁ : m ≤ 4*(n:ℝ) := by
    dsimp [m]
    nlinarith [mul_nonneg (show 0 ≤ 2*(n:ℝ)-1 by linarith) hε.1.le]
  have he : -8*Real.log 2 ≤ Real.log (-V)*((2*(n:ℝ)-1)*ε*(2-ε)) := by
    have hprod := mul_le_mul_of_nonpos_right hm₁ (mul_nonpos_of_nonneg_of_nonpos hε.1.le hln)
    dsimp only [m] at hprod
    nlinarith only [hprod,hweighted]
  have hpow := Real.exp_le_exp.mpr he
  rw [← Real.rpow_def_of_pos (neg_pos.mpr hVneg)] at hpow
  have hp : (1:ℝ) ≤ 1+(2*(n:ℝ)-1)*ε*(2-ε) := by
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by linarith) hε.1.le) (by linarith))
  have hbound := first_chart_factor_bounds hn4 hε.1.le hε1 (ha.trans hV.1) hVneg
  refine ⟨(first_chart_coordinate_hasDerivAt hVneg).hasDerivWithinAt,?_,
    (le_abs_self _).trans hbound.2.1⟩
  unfold firstChartFactor
  exact hpow.trans (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hp)

/-- Graph node BNASM-C0, first-strip contribution on the fixed cone
. The native radius row transfers to the original
V derivative through the actual first-strip power chart. The constant is
chosen before epsilon and the solution fields. This is the application of
the native lower row once supplied on the same radius. -/
theorem bnasmC0_firstStrip_transfer (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ ε₀ > 0, ε₀ ≤ 1/16 ∧
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ uIn cS : ℝ, 0 < cS →
    ∃ cV > 0,
    ∀ ε ∈ Ioc 0 ε₀, ∀ a : ℝ, -1 ≤ a → a < epsilonVSeam n c Λ ε →
    uEps ε ≤ epsilonSeam c Λ ε →
    let I := Icc a (epsilonVSeam n c Λ ε)
    let W := firstChartCoordinate n ε
    ∀ (D DN : Set (ℝ × ℝ)) (r rN : ℝ × ℝ → ℝ),
    (∀ V ∈ I, (uIn,V) ∈ D) →
    (∀ V ∈ I, (uIn,W V) ∈ DN) →
    (∀ V ∈ I, DifferentiableWithinAt ℝ r D (uIn,V)) →
    (∀ V ∈ I, DifferentiableWithinAt ℝ rN DN (uIn,W V)) →
    (∀ V ∈ I, r (uIn,V) = rN (uIn,W V)) →
    (∀ V ∈ I, cS ≤ partialV DN rN (uIn,W V)) →
    ∀ V ∈ I, cV ≤ partialV D r (uIn,V) := by
  obtain ⟨ε₀,hε₀,hcap,chart⟩ := bnasmC0_firstStrip_chart n hn Λ hΛ
  refine ⟨ε₀,hε₀,hcap,?_⟩
  intro c hc uIn cS hcS
  let j := Real.exp (-8*Real.log 2)
  have hj : 0 < j := Real.exp_pos _
  refine ⟨j*cS,mul_pos hj hcS,?_⟩
  intro ε hε a ha hab hseam I W D DN r rN hD hDN hr hrN heq hNative V hV
  have hChart := chart c hc ε hε a ha hab hseam
  have hCov := bnasmC0_closed_cone_covariance_within hab hD hDN hr hrN
    (fun V hV => (hChart V hV).1) heq
  rw [hCov V hV]
  exact mul_le_mul (hChart V hV).2.1 (hNative V hV) hcS.le
    (hj.le.trans (hChart V hV).2.1)

end CriticalCollapse.BnChainA
