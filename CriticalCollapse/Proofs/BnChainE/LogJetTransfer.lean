module

public import CriticalCollapse.Proofs.BnChainE.NearCentreErrors
public import CriticalCollapse.Proofs.BnChainD.JetCongruence
public import CriticalCollapse.Proofs.GtCt14d.ScalarSource

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology BnChainD Loc4b GtCt14

/-- Graph node BND-NC, logarithmic corner jets
. The complete ordered C2 jet
of the logarithm is a continuous algebraic function of the positive
lapse jet. Both mixed orders and every closed-domain edge are retained. -/
theorem bndNc_log_jet {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hpos : ∀ p ∈ D, 0 < f p) {p : ℝ × ℝ} (hp : p ∈ D) :
    let z := bnc05Jet D f p
    bnc05Jet D (fun q => Real.log (f q)) p =
      ![Real.log (z 0),(z 0)⁻¹*z 1,(z 0)⁻¹*z 2,
        (z 0)⁻¹*z 3-(z 0)⁻¹*(z 0)⁻¹*z 1*z 1,
        (z 0)⁻¹*z 4-(z 0)⁻¹*(z 0)⁻¹*z 2*z 1,
        (z 0)⁻¹*z 5-(z 0)⁻¹*(z 0)⁻¹*z 1*z 2,
        (z 0)⁻¹*z 6-(z 0)⁻¹*(z 0)⁻¹*z 2*z 2] := by
  have hd := hf.differentiableOn two_ne_zero
  have hfirst (b : Bool) : EqOn (pd D b (fun q => Real.log (f q)))
      (fun q => (f q)⁻¹*pd D b f q) D := by
    intro q hq
    have he := fderivWithin.log (hd q hq) (hpos q hq).ne' (hD q hq)
    cases b <;> simp [pd,partialU,partialV,he]
  have hsecond (b a : Bool) :
      pd D b (pd D a (fun q => Real.log (f q))) p =
        (f p)⁻¹*pd D b (pd D a f) p-(f p)⁻¹*(f p)⁻¹*pd D b f p*pd D a f p := by
    rw [pd_congr b (hfirst a) hp,
      pd_mul (f := fun q => (f q)⁻¹) (g := pd D a f) hD (hd.inv (fun q hq => (hpos q hq).ne'))
        ((pd_contDiffOn hD hf a).differentiableOn one_ne_zero) b hp,
      pd_inv hD hd b hp (hpos p hp).ne']
    ring
  dsimp only
  funext j
  fin_cases j
  · rfl
  · simpa [bnc05Jet,pd] using hfirst true hp
  · simpa [bnc05Jet,pd] using hfirst false hp
  · simpa [bnc05Jet,pd] using hsecond true true
  · simpa [bnc05Jet,pd] using hsecond false true
  · simpa [bnc05Jet,pd] using hsecond true false
  · simpa [bnc05Jet,pd] using hsecond false false

/-- Graph node BND-NC, logarithm transfer on a compact corner
. Uniform convergence of the actual
lapse C2 jets, evaluated on possibly different domains and at moving
points, gives convergence of the log-lapse C2 jets. The limiting
positive lower bound and the late sequence bound are derived from
compactness and convergence; neither is an additional hypothesis. -/
theorem bndNc_log_jet_limit
    {S D : Set (ℝ × ℝ)} {Dn : ℕ → Set (ℝ × ℝ)}
    {qn : ℕ → ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ → ℝ × ℝ}
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hS : IsCompact S) (hD : UniqueDiffOn ℝ D)
    (hDn : ∀ n, UniqueDiffOn ℝ (Dn n))
    (hf : ContDiffOn ℝ 2 f D) (hfn : ∀ n, ContDiffOn ℝ 2 (fn n) (Dn n))
    (hq : ContinuousOn q S) (hm : MapsTo q S D)
    (hmn : ∀ n, MapsTo (qn n) S (Dn n))
    (hpos : ∀ p ∈ D, 0 < f p) (hposn : ∀ n, ∀ p ∈ Dn n, 0 < fn n p)
    (hl : TendstoUniformlyOn (fun n p => bnc05Jet (Dn n) (fn n) (qn n p))
      (fun p => bnc05Jet D f (q p)) atTop S) :
    TendstoUniformlyOn
      (fun n p => bnc05Jet (Dn n) (fun t => Real.log (fn n t)) (qn n p))
      (fun p => bnc05Jet D (fun t => Real.log (f t)) (q p)) atTop S := by
  by_cases hne : S.Nonempty
  · let Z := fun p => bnc05Jet D f (q p)
    let Zn := fun n p => bnc05Jet (Dn n) (fn n) (qn n p)
    have hZ : ContinuousOn Z S := (bnc05_jet_continuous hD hf).comp hq hm
    have hval : ContinuousOn (fun p => f (q p)) S := hf.continuousOn.comp hq hm
    obtain ⟨p₀,hp₀,hmin⟩ := hS.exists_isMinOn hne hval
    let m := f (q p₀)
    have hmpos : 0 < m := hpos _ (hm hp₀)
    obtain ⟨B₀,hB₀⟩ := hS.exists_bound_of_continuousOn hZ
    let B := max B₀ 0
    have hB : 0 ≤ B := le_max_right _ _
    have hbound (p : ℝ × ℝ) (hp : p ∈ S) : ‖Z p‖ ≤ B :=
      (hB₀ p hp).trans (le_max_left _ _)
    let K := Metric.closedBall (0 : Fin 7 → ℝ) (B+1) ∩ {z | m/2 ≤ z 0}
    have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (continuous_apply 0))
    let L : (Fin 7 → ℝ) → Fin 7 → ℝ := fun z =>
      ![Real.log (z 0),(z 0)⁻¹*z 1,(z 0)⁻¹*z 2,
        (z 0)⁻¹*z 3-(z 0)⁻¹*(z 0)⁻¹*z 1*z 1,
        (z 0)⁻¹*z 4-(z 0)⁻¹*(z 0)⁻¹*z 2*z 1,
        (z 0)⁻¹*z 5-(z 0)⁻¹*(z 0)⁻¹*z 1*z 2,
        (z 0)⁻¹*z 6-(z 0)⁻¹*(z 0)⁻¹*z 2*z 2]
    have hzero (z : Fin 7 → ℝ) (hz : z ∈ K) : z 0 ≠ 0 := by
      have h := hz.2
      change m/2 ≤ z 0 at h
      linarith
    have hi : ContinuousOn (fun z : Fin 7 → ℝ => (z 0)⁻¹) K :=
      (continuous_apply 0).continuousOn.inv₀ hzero
    have hc : ContinuousOn L K := by
      apply continuousOn_pi.mpr
      intro j
      fin_cases j <;> dsimp [L]
      · exact (continuous_apply 0).continuousOn.log hzero
      all_goals fun_prop
    have hlimK : ∀ p ∈ S, Z p ∈ K := by
      intro p hp
      refine ⟨?_,?_⟩
      · simpa only [Metric.mem_closedBall,dist_zero_right] using
          (hbound p hp).trans (by linarith : B ≤ B+1)
      · change m/2 ≤ f (q p)
        have h := hmin hp
        change m ≤ f (q p) at h
        linarith
    have hnK : ∀ᶠ n in atTop, ∀ p ∈ S, Zn n p ∈ K := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl (min 1 (m/2))
        (lt_min zero_lt_one (by positivity))] with n hn p hp
      have he : ‖Zn n p-Z p‖ < min 1 (m/2) := by
        simpa only [dist_eq_norm,norm_sub_rev] using hn p hp
      refine ⟨?_,?_⟩
      · have ht : ‖Zn n p‖ ≤ ‖Zn n p-Z p‖+‖Z p‖ := by
          simpa only [sub_add_cancel] using norm_add_le (Zn n p-Z p) (Z p)
        have h1 := he.trans_le (min_le_left _ _)
        change dist (Zn n p) 0 ≤ B+1
        rw [dist_zero_right]
        linarith [hbound p hp]
      · have hv := norm_le_pi_norm (Zn n p-Z p) 0
        have hm := hmin hp
        change m ≤ Z p 0 at hm
        change m/2 ≤ Zn n p 0
        have hv' : |Zn n p 0-Z p 0| < m/2 :=
          hv.trans_lt (he.trans_le (min_le_right _ _))
        linarith [(abs_lt.mp hv').1]
    have hout := UniformContinuousOn.comp_tendstoUniformlyOn_eventually hnK hlimK
      (hK.uniformContinuousOn_of_continuous hc) hl
    apply (hout.congr ?_).congr_right ?_
    · exact Eventually.of_forall (fun n p hp =>
        (bndNc_log_jet (hDn n) (hfn n) (hposn n) (hmn n hp)).symm)
    · intro p hp
      exact (bndNc_log_jet hD hf hpos (hm hp)).symm
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [Metric.tendstoUniformlyOn_iff]
    simp [hne]

end CriticalCollapse.BnChainE
