module

public import CriticalCollapse.Proofs.CondO2_M2.SeedMatching
public import CriticalCollapse.Proofs.MiscBGB.FirstStripEpsilonChart
import CriticalCollapse.Proofs.MiscBGB.FirstStripBootstrapMatching
import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData O2Chain MiscBGB

/-- The change of power chart in the logarithmic slope on the matching
curve (Proposition 6.4, lines 2580–2604). -/
private theorem matching_chart_slope {n : ℕ} (hn : 4 ≤ n)
    {ε v rv rve : ℝ} (hv : v < 0) (hr : 0 < rv) (hre : 0 < rve)
    (hmu : 0 < vEpsFactor n ε (b0Vchart n v)) :
    let c := b0c n
    let d := cEps c ε
    let m := RrChainC.firstStripIndex c ε
    Real.log (2*m*|v|^(d^2)*rve) - Real.log (2*(n:ℝ)*|v|^(c^2)*rv) =
      Real.log (vEpsFactor n ε (b0Vchart n v)) + (Real.log rve - Real.log rv) := by
  intro c d m
  have hm : m = nEps n ε := by
    simp only [m,c,RrChainC.firstStripIndex,nEps,cEps,mul_pow,b0Par_c_sq n hn]
  have hj := firstStrip_own_chart_jacobian (eps := ε) hn hv
  rw [background_chart_power_weight hn] at hj
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hJ : 0 < 2*(n:ℝ)*|v|^(c^2) := mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) _)
  rw [hm,← hj,Real.log_mul (mul_pos hmu hJ).ne' hre.ne',
    Real.log_mul hmu.ne' hJ.ne',Real.log_mul hJ.ne' hr.ne']
  ring

/-- Proposition 6.4, L.2574–2582 and L.2602. The prescribed data supply
both logarithmic bootstrap bounds in their own outgoing charts along the
entire matching curve, with a single constant fixed before the cone. -/
theorem firstStrip_prescribedBootstrapBoundary {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ C > 0, ∃ U > 0, ∃ E > 0,
      ∀ a ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb →
        HasCenterData (b0D a) (phiCenterLog c) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      ∀ ε ∈ Ioo (0:ℝ) (min E (eps1 a)),
        let d := cEps c ε
        let t := uEps ε
        let I := regionIEps a t c Λ ε
        let Db := b0D a
        let Ω := paperLapse n Ωb
        let r := rb ∘ toUV n
        ∀ (De : Set (ℝ × ℝ)) (Ωe re φe : ℝ × ℝ → ℝ),
          I ⊆ De → IsDoubleNullSolution 3 Λ De Ωe re φe →
          HasCenterData I (phiCenterLog d) Ωe re φe →
          (∀ v ∈ Icc t (vCurveEps c Λ ε t),
            re (t,v) = r (t,v) ∧ φe (t,v) = (1-ε)*φb (toUV n (t,v))) →
          ∀ u ∈ Icc a t,
            let p := (u,vCurve d Λ u)
            let ell := 1 + Real.log (1 / |u|)
            |Real.log (Model2.renormLapse De Ωe re p / Model2.renormLapse Db Ω r p)| ≤ C*ε*ell ∧
            |Real.log (chartVPartial (RrChainC.firstStripIndex c ε) (d^2) De re p) -
              Real.log (chartVPartial n (c^2) Db r p)| ≤ C*ε*ell := by
  intro c
  obtain ⟨UM,hUM,EM,hEM,B,hB,HM⟩ := O2M2.prescribed_matching_logSlope hn hΛ
  obtain ⟨EG,hEG,h16,H,hH,HG⟩ := firstStrip_boundary_log hn (b0Par_c_sq n hn) hΛ
  obtain ⟨UW,hUW,hUW1,HW⟩ := epsilon_curve_sixth hn (b0Par_c_sq n hn) hΛ
  let C := B + 4*(n:ℝ)*H
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hBC : B ≤ C := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
  refine ⟨C,hB.trans_le hBC,min UM UW,lt_min hUM hUW,min EM EG,lt_min hEM hEG,?_⟩
  intro a ha V₀ hV Ωb rb φb hs hc ε he d t I Db Ω r De Ωe re φe hID hse hce htr u hu p ell
  have haM : a ∈ Ico (-UM) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩
  have heM : ε ∈ Ioo 0 (min EM (eps1 a)) := ⟨he.1,he.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  have heG : ε ≤ EG := (he.2.trans_le (min_le_left _ _)).le.trans (min_le_right _ _)
  have he16 := heG.trans h16
  have hu0 := hu.2.trans_lt (uEps_neg he.1)
  have huW : |u| ≤ UW := by rw [abs_of_neg hu0]; linarith only [ha.1,hu.1,min_le_right UM UW]
  have hu1 := huW.trans hUW1
  have hell : 1 ≤ ell := by
    dsimp [ell]
    exact le_add_of_nonneg_right (Real.log_nonneg ((one_le_div (abs_pos.mpr hu0.ne)).mpr hu1))
  let v := vCurveEps c Λ ε u
  have heq : v = p.2 := congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) u
  have hd : d ≠ 0 := mul_ne_zero (by linarith only [he16] : 1-ε ≠ 0) (b0Par_c_pos n hn).ne'
  have hv : v < 0 := vCurveEps_neg c Λ ε u hΛ hd hu0
  have hv1 : |b0Vchart n v| ≤ 1 := by
    have hw := HW ε u u he.1 he16 huW ⟨le_rfl,hu.2⟩
    change |- |v| ^ (1/(2*(n:ℝ)))| ≤ 1
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_one (abs_nonneg _) (by linarith only [hw,hu1]) (by positivity)
  obtain ⟨hmu,hml⟩ := iifR_vEpsFactor_log (by omega : 1 ≤ n) he.1.le (he16.trans (by norm_num))
    (b0Vchart_neg (n := n) hv) hv1
  have hm := HM a haM V₀ hV Ωb rb φb hs hc ε heM De Ωe re φe hID hse hce htr u hu
  obtain ⟨_,hr,_,_,hre,hγ,hraw⟩ := hm
  change |Real.log (Model2.renormLapse De Ωe re (u,v) / Model2.renormLapse Db Ω r (u,v))| ≤ B*ε*ell at hγ
  have hp : p = (u,v) := Prod.ext rfl heq.symm
  rw [hp]
  refine ⟨hγ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC he.1.le)
    (zero_le_one.trans hell)),?_⟩
  unfold chartVPartial
  rw [matching_chart_slope hn hv (lt_of_lt_of_le (by norm_num) hr.1) hre hmu]
  have hlog := (HG ε u he.1.le heG hu0 hu1).2
  calc
    _ ≤ |Real.log (vEpsFactor n ε (b0Vchart n v))| +
        |Real.log (partialV De re (u,v)) - Real.log (partialV Db r (u,v))| := abs_add_le _ _
    _ ≤ (4*(n:ℝ))*ε*(H*ell) + B*ε :=
      add_le_add (hml.trans (mul_le_mul_of_nonneg_left hlog (mul_nonneg (by positivity) he.1.le))) hraw
    _ ≤ C*ε*ell := by
      have h := mul_le_mul_of_nonneg_left hell (mul_nonneg hB.le he.1.le)
      dsimp only [C]
      linarith only [h]

end CriticalCollapse.Cond
