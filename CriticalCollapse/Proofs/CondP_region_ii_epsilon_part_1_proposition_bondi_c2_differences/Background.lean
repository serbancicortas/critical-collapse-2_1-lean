module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.RadialChart
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.Gcc258.Agreement
public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem CentreExt MiscBGB NCData O2Chain

set_option autoImplicit false

private theorem background_eq_on_paper_domain {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn : ℝ} (hΛ : Λ < 0) (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (b0D uIn) Ω r φ)
    (hd : HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ω r φ) :
    ∀ p ∈ b0D uIn, bgSourceLapse hn hΛ uIn p = Ω p ∧
      bgSourceRadius hn hΛ uIn p = r p ∧ bgSourceScalar hn hΛ uIn p = φ p := by
  obtain ⟨hsB, hdB, _, _, _⟩ := bgSource_solution hn hΛ uIn hu
  have radiusPos {O R F : ℝ × ℝ → ℝ}
      (h : HasCenterData (b0D uIn) (phiCenterLog (b0c n)) O R F) :
      ∀ p ∈ b0D uIn, p.1 < p.2 → 0 < R p := by
    intro p hp hlt
    exact lt_of_le_of_ne (h.1 p hp).1 (fun hz => hlt.ne ((h.1 p hp).2.mp hz.symm))
  have centre {O R F : ℝ × ℝ → ℝ}
      (h : HasCenterData (b0D uIn) (phiCenterLog (b0c n)) O R F)
      {p : ℝ × ℝ} (hp : p ∈ b0D uIn) :
      ∀ t ∈ Icc p.1 p.2, R (t,t) = 0 ∧ partialV (b0D uIn) R (t,t) = 1/2 ∧
        O (t,t) = 1 ∧ F (t,t) = phiCenterLog (b0c n) t := by
    intro t ht
    have htD : (t,t) ∈ b0D uIn := ⟨hp.1.trans ht.1,le_rfl,ht.2.trans_lt hp.2.2⟩
    have H := h.2 (t,t) htD rfl
    exact ⟨(h.1 (t,t) htD).2.mpr rfl,H.1,H.2.2.2.2.1,H.2.1⟩
  intro p hp
  have hTri : centreTriangle p.1 p.2 ⊆ b0D uIn :=
    fun q hq => ⟨hp.1.trans hq.1, hq.2.1, hq.2.2.trans_lt hp.2.2⟩
  exact Gcc258.gtContC_compareAt hΛ (hsB 2 le_rfl) hs hp.2.1 hTri hTri
    (radiusPos hdB) (radiusPos hd) (centre hdB hp) (centre hd hp)

/-- The two-scale outgoing radius upper bound and retained lapse bound
hold for any target background with the prescribed centre data. -/
theorem firstStrip_bondi_background_retained {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ E > 0, E ≤ 1/16 ∧ ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε : ℝ, 0 < ε → ε ≤ E →
      let c := b0c n
      let S := RrChainC.firstStrip c Λ uIn ε
      let D := b0D uIn
      let r := rb ∘ toUV n
      let γ := Gt36.bondiGamma D (paperLapse n Ωb) r
      S ⊆ D ∧ ∀ p ∈ S,
        let x := |p.1|
        let y := |b0Vchart n p.2|
        let A := x^(c^2+2) + y^(2*(n:ℝ)-1)
        chartVPartial n (c^2) D r p ≤ C*A ∧ γ p ≤ C*x^(c^2)/A := by
  obtain ⟨UB,hUB,hUB1,hUBS,EB,hEB,hEB16,C,hC,HB⟩ := iifBg hn hΛ
  obtain ⟨UG,hUG,_,EG,hEG,hEG16,HG⟩ :=
    bgStrip_curve_inclusion hn (b0Par_c_sq n hn) hΛ
  let U := min UB UG
  let E := min EB EG
  refine ⟨U,lt_min hUB hUG,(min_le_left _ _).trans hUB1,
    E,lt_min hEB hEG,(min_le_left _ _).trans hEB16,C,hC,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hsol hcenter ε hε he c S D r γ
  have huB : uIn ∈ Ico (-UB) 0 :=
    ⟨(neg_le_neg (min_le_left UB UG)).trans hu.1,hu.2⟩
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨(neg_le_neg hUBS).trans huB.1,huB.2⟩
  have hcut : |uIn| ≤ UG := by rw [abs_of_neg hu.2]; linarith [hu.1,min_le_right UB UG]
  have heB := he.trans (min_le_left EB EG)
  have heG := he.trans (min_le_right EB EG)
  have hε1 : ε < 1 := (heG.trans hEG16).trans_lt (by norm_num)
  have hcε : cEps c ε ≠ 0 := (mul_pos (sub_pos.mpr hε1) (b0Par_c_pos n hn)).ne'
  have hsub : S ⊆ D := by
    intro p hp
    have hcurve := HG ε uIn p.1 hε heG hcut ⟨hp.1.1,hp.1.2.1⟩
    exact ⟨hp.1.1,hcurve.2.2.1.trans hp.1.2.2.1,
      hp.2.trans_lt (vCurveEps_neg _ _ _ _ hΛ hcε (uEps_neg hε))⟩
  have hs := (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV₀ hsol).1
  have hagree := background_eq_on_paper_domain hn hΛ huS (GtMisc.gt19_solution_two hs) hcenter
  let Dv := toUV n '' D
  let rs := bgSourceRadius hn hΛ uIn
  let rv := bgCommonRadius hn hΛ uIn
  have eqr : EqOn rs r D := fun p hp => (hagree p hp).2.1
  refine ⟨hsub,?_⟩
  intro p hp x y A
  have hpD := hsub hp
  have hy : 0 < y := abs_pos.mpr (b0Vchart_neg hpD.2.2).ne
  have hJ : 0 < 2*(n:ℝ)*y^(2*(n:ℝ)-1) := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hV := (bgCommon_pullback_partials hn hΛ uIn huS
    (((bgSource_solution hn hΛ uIn huS).1 2 le_rfl).2.2.2.1.of_le (by norm_num)) p hpD).2
  change partialV Dv rv (toUV n p) =
    (2*(n:ℝ)*y^(2*(n:ℝ)-1))*partialV D rs p at hV
  rw [Calc.partialV_congr eqr hpD] at hV
  have hchart : partialV Dv rv (toUV n p) = chartVPartial n (c^2) D r p := by
    rw [hV, chartVPartial]
    change _ * |b0Vchart n p.2|^(2*(n:ℝ)-1) * _ = _
    rw [background_chart_power_weight hn]
  have hL : bgCommonLapse hn hΛ uIn (toUV n p) =
      (2*(n:ℝ)*y^(2*(n:ℝ)-1)) * paperLapse n Ωb p := by
    rw [bgCommon_lapse_eq hn hΛ uIn _ (b0Vchart_neg hpD.2.2)]
    change _ * bgSourceLapse hn hΛ uIn (p.1,b0vOfV n (b0Vchart n p.2)) = _
    rw [(background_power_chart 3 hn).leftInvOn hpD.2.2, Prod.mk.eta, (hagree p hpD).1]
    rfl
  have hγ : Gt36.bondiGamma Dv (bgCommonLapse hn hΛ uIn) rv (toUV n p) = γ p := by
    rw [Gt36.bondiGamma,hL,hV]
    exact mul_div_mul_left _ _ hJ.ne'
  have hrow := (HB ε uIn hε heB huB).1 p.1 p.2 ⟨hp.1.1,hp.1.2.1⟩ hp.1.2.2.1 hp.2
  refine ⟨?_, ?_⟩
  · rw [← hchart]
    exact hrow.2.2.2.2.2.1
  · rw [← hγ]
    exact hrow.2.2.2.2.2.2.1

/-- Centre-data uniqueness and radial chart invariance identify the
target's second radial background scalar jet with the selected
background's common-chart jet at the same point. -/
theorem firstStrip_bondi_background_second_eq {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V₀ : ℝ} (hΛ : Λ < 0)
    (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0) (hV₀ : 0 < V₀)
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb)
    (hcenter : HasCenterData (b0D uIn) (phiCenterLog (b0c n))
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n))
    {p : ℝ × ℝ} (hp : p ∈ b0D uIn)
    (hV : partialV (b0D uIn) (rb ∘ toUV n) p ≠ 0) :
    let D := b0D uIn
    let T := toUV n '' D
    let r := rb ∘ toUV n
    let f := φb ∘ toUV n
    let R := bgCommonRadius hn hΛ uIn
    let F := bgCommonScalar hn hΛ uIn
    BdBondi.radial D r (BdBondi.radial D r f) p =
      BdBondi.radial T R (BdBondi.radial T R F) (toUV n p) := by
  intro D T r f R F
  let rs := bgSourceRadius hn hΛ uIn
  let fs := bgSourceScalar hn hΛ uIn
  have hs := (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV₀ hsol).1
  have hagree := background_eq_on_paper_domain hn hΛ hu (GtMisc.gt19_solution_two hs) hcenter
  have hr : EqOn rs r D := fun q hq => (hagree q hq).2.1
  have hf : EqOn fs f D := fun q hq => (hagree q hq).2.2
  have h₁ : EqOn (BdBondi.radial D rs fs) (BdBondi.radial D r f) D := by
    intro q hq
    simp only [BdBondi.radial, Calc.partialV_congr hr hq, Calc.partialV_congr hf hq]
  have h₂ : BdBondi.radial D rs (BdBondi.radial D rs fs) p =
      BdBondi.radial D r (BdBondi.radial D r f) p := by
    simp only [BdBondi.radial, Calc.partialV_congr h₁ hp, Calc.partialV_congr hr hp]
  have hchart : Eiib299.chartW n = (fun q : ℝ × ℝ => (q.1,b0vOfV n q.2)) := by
    funext q
    unfold Eiib299.chartW b0vOfV
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  have hinv (q : ℝ × ℝ) (hq : q ∈ D) : Eiib299.chartW n (toUV n q) = q := by
    rw [hchart]
    exact Prod.ext rfl ((background_power_chart 3 hn).leftInvOn hq.2.2)
  have hmap : MapsTo (Eiib299.chartW n) T D := by
    rintro _ ⟨q,hq,rfl⟩
    rwa [hinv q hq]
  have hneg (q : ℝ × ℝ) (hq : q ∈ T) : q.2 < 0 := by
    obtain ⟨q,hq,rfl⟩ := hq
    exact b0Vchart_neg hq.2.2
  have hc := (bgSource_solution hn hΛ uIn hu).1 3 (by norm_num)
  have hcc := bgSource_common_chart_solution hn hΛ uIn hu 3 (by norm_num)
  have hR : EqOn R (rs ∘ Eiib299.chartW n) T := by
    rw [hchart]
    exact fun _ _ => rfl
  have hF : EqOn F (fs ∘ Eiib299.chartW n) T := by
    rw [hchart]
    exact fun _ _ => rfl
  have hv : partialV D rs (Eiib299.chartW n (toUV n p)) ≠ 0 := by
    rw [hinv p hp, Calc.partialV_congr hr hp]
    exact hV
  have h :=
    (firstStrip_bondi_radial_power_chart (show 1 ≤ n by omega) hc.2.1 hcc.2.1 hneg hmap
      (hc.2.2.2.1.of_le (by norm_num)) (hc.2.2.2.2.1.of_le (by norm_num)) hR hF
      (mem_image_of_mem (toUV n) hp) hv).2
  rw [hinv p hp, h₂] at h
  exact h.symm

end CriticalCollapse.Cond
