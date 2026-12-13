module

public import CriticalCollapse.Proofs.Eps290.InteriorLapse

@[expose] public section
namespace CriticalCollapse.Eps290
open Set MeasureTheory

/-- Source main-2026-12-04.tex L2322–2328: exterior Raychaudhuri coefficient,
with derivatives within the closed V interval, across V=0. -/
noncomputable def exteriorLapseCoefficient (VC V0 eps : ℝ) (r phi : ℝ → ℝ) (V : ℝ) : ℝ :=
  (derivWithin (derivWithin r (Icc VC V0)) (Icc VC V0) V +
    r V * ((1 - eps) * derivWithin phi (Icc VC V0) V)^2) /
      derivWithin r (Icc VC V0) V

/-- Source L2322–2328: the normalized exterior logarithmic lapse primitive. -/
noncomputable def exteriorLogLapse (VC : ℝ) (q : ℝ → ℝ) (V : ℝ) : ℝ :=
  ∫ t in VC..V, q t

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#lapse-ode-exterior
(L2322–2328): a C2 coefficient gives a C3 within-interval primitive. -/
theorem exteriorLogLapse_regular {a b : ℝ} (hab : a < b) {q : ℝ → ℝ}
    (hq : ContDiffOn ℝ 2 q (Icc a b)) :
    ContDiffOn ℝ 3 (exteriorLogLapse a q) (Icc a b) ∧
    exteriorLogLapse a q a = 0 ∧
    (∀ V ∈ Icc a b, HasDerivWithinAt (exteriorLogLapse a q) (q V) (Icc a b) V) := by
  have hI : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hd : ∀ V ∈ Icc a b, HasDerivWithinAt (exteriorLogLapse a q) (q V) (Icc a b) V := by
    intro V hV
    let : Fact (V ∈ Icc a b) := ⟨hV⟩
    have hi : IntervalIntegrable q volume a V :=
      (hq.continuousOn.mono (by
        intro t ht
        rw [uIcc_of_le hV.1] at ht
        exact ⟨ht.1, ht.2.trans hV.2⟩)).intervalIntegrable
    have hm := hq.continuousOn.stronglyMeasurableAtFilter_nhdsWithin
      (μ := volume) measurableSet_Icc V
    exact intervalIntegral.integral_hasDerivWithinAt_right hi
      (s := Icc a b) (t := Icc a b) hm (hq.continuousOn V hV)
  refine ⟨?_, by simp [exteriorLogLapse], hd⟩
  apply (contDiffOn_succ_iff_derivWithin (n := 2) hI).2
  refine ⟨fun V hV => (hd V hV).differentiableWithinAt, ?_, ?_⟩
  · intro h
    cases h
  · exact hq.congr (fun V hV => (hd V hV).derivWithin (hI V hV))

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#lapse-ode-exterior
(L2322–2328): precisely the source tangential C4 radius and C3 scalar
regularity suffice; no regularity outside the closed interval is required. -/
theorem exteriorLapseCoefficient_regular {a b : ℝ} (hab : a < b) (eps : ℝ)
    {r phi : ℝ → ℝ} (hr : ContDiffOn ℝ 4 r (Icc a b))
    (hphi : ContDiffOn ℝ 3 phi (Icc a b))
    (hrv : ∀ V ∈ Icc a b, 0 < derivWithin r (Icc a b) V) :
    ContDiffOn ℝ 2 (exteriorLapseCoefficient a b eps r phi) (Icc a b) := by
  have hI := uniqueDiffOn_Icc hab
  have hd : ContDiffOn ℝ 3 (derivWithin r (Icc a b)) (Icc a b) :=
    hr.derivWithin hI (by norm_num)
  have hdd : ContDiffOn ℝ 2 (derivWithin (derivWithin r (Icc a b)) (Icc a b)) (Icc a b) :=
    hd.derivWithin hI (by norm_num)
  have hp : ContDiffOn ℝ 2 (derivWithin phi (Icc a b)) (Icc a b) :=
    hphi.derivWithin hI (by norm_num)
  exact (hdd.add ((hr.of_le (by norm_num)).mul ((contDiffOn_const.mul hp).pow 2))).div
    (hd.of_le (by norm_num)) (fun V hV => (hrv V hV).ne')

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#lapse-ode-exterior
(L2322–2328): a positive matching squared lapse has a unique positive C3
solution of the exterior logarithmic ODE, with within-interval derivatives. -/
theorem lapseOdeExterior_coefficient {a b M : ℝ} (hab : a < b) (hM : 0 < M)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ 2 q (Icc a b)) :
    ∃ OmegaSq : ℝ → ℝ, ContDiffOn ℝ 3 OmegaSq (Icc a b) ∧
      (∀ V ∈ Icc a b, 0 < OmegaSq V) ∧ OmegaSq a = M ∧
      (∀ V ∈ Icc a b, HasDerivWithinAt (fun t => Real.log (OmegaSq t)) (q V) (Icc a b) V) ∧
      (∀ other : ℝ → ℝ, (∀ V ∈ Icc a b, 0 < other V) → other a = M →
        (∀ V ∈ Icc a b, HasDerivWithinAt (fun t => Real.log (other t)) (q V) (Icc a b) V) →
          EqOn other OmegaSq (Icc a b)) := by
  obtain ⟨hL, hLa, hLd⟩ := exteriorLogLapse_regular hab hq
  let F := fun V => Real.exp (exteriorLogLapse a q V + Real.log M)
  have hlog : ∀ V, Real.log (F V) = exteriorLogLapse a q V + Real.log M :=
    fun V => Real.log_exp _
  have hFd : ∀ V ∈ Icc a b, HasDerivWithinAt (fun t => Real.log (F t)) (q V) (Icc a b) V := by
    intro V hV
    simpa only [hlog] using (hLd V hV).add_const (Real.log M)
  refine ⟨F, (hL.add contDiffOn_const).exp, fun V _ => Real.exp_pos _, ?_, hFd, ?_⟩
  · simp [F, hLa, Real.exp_log hM]
  · intro other hpos hbase hder
    have heq : ∀ V ∈ Icc a b, Real.log (other V) = Real.log (F V) := by
      apply eq_of_has_deriv_right_eq (f' := q)
      · intro V hV
        exact (hder V (Ico_subset_Icc_self hV)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hV)
      · intro V hV
        exact (hFd V (Ico_subset_Icc_self hV)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hV)
      · exact fun V hV => (hder V hV).continuousWithinAt
      · exact fun V hV => (hFd V hV).continuousWithinAt
      · simp [hbase, F, hLa, Real.exp_log hM]
    intro V hV
    exact Real.log_injOn_pos (hpos V hV) (Real.exp_pos _) (heq V hV)

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#lapse-ode-exterior
(L2322–2328): the V Raychaudhuri prescription with the source matching value.
The positive number M is 2n|V_C|^(2n-1) Omega_eps²(u_eps,v_C). -/
theorem nonCollapsingDataOnUEpsilonDefinition_lapseOdeExterior
    {VC V0 M : ℝ} (hinterval : VC < V0) (hM : 0 < M) (eps : ℝ)
    {r phi : ℝ → ℝ} (hr : ContDiffOn ℝ 4 r (Icc VC V0))
    (hphi : ContDiffOn ℝ 3 phi (Icc VC V0))
    (hrv : ∀ V ∈ Icc VC V0, 0 < derivWithin r (Icc VC V0) V) :
    ∃ OmegaSq : ℝ → ℝ, ContDiffOn ℝ 3 OmegaSq (Icc VC V0) ∧
      (∀ V ∈ Icc VC V0, 0 < OmegaSq V) ∧ OmegaSq VC = M ∧
      (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (OmegaSq t))
        ((derivWithin (derivWithin r (Icc VC V0)) (Icc VC V0) V +
          r V * ((1 - eps) * derivWithin phi (Icc VC V0) V)^2) / derivWithin r (Icc VC V0) V)
            (Icc VC V0) V) ∧
      (∀ other : ℝ → ℝ, (∀ V ∈ Icc VC V0, 0 < other V) → other VC = M →
        (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (other t))
          ((derivWithin (derivWithin r (Icc VC V0)) (Icc VC V0) V +
            r V * ((1 - eps) * derivWithin phi (Icc VC V0) V)^2) / derivWithin r (Icc VC V0) V)
              (Icc VC V0) V) → EqOn other OmegaSq (Icc VC V0)) :=
  lapseOdeExterior_coefficient hinterval hM
    (exteriorLapseCoefficient_regular hinterval eps hr hphi hrv)

/-- Graph node P:non-collapsing-data-on-uepsilon-definition#lapse-ode-exterior
(source L2322–2328): the positive unsquared exterior metric lapse is C3,
with the exact squared matching value, and is unique among positive lapses. -/
theorem lapseOdeExterior_positiveLapse {a b M : ℝ} (hab : a < b) (hM : 0 < M)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ 2 q (Icc a b)) :
    ∃ Omega : ℝ → ℝ, ContDiffOn ℝ 3 Omega (Icc a b) ∧
      (∀ V ∈ Icc a b, 0 < Omega V) ∧ (Omega a)^2 = M ∧
      (∀ V ∈ Icc a b, HasDerivWithinAt (fun t => Real.log ((Omega t)^2)) (q V) (Icc a b) V) ∧
      (∀ other : ℝ → ℝ, (∀ V ∈ Icc a b, 0 < other V) → (other a)^2 = M →
        (∀ V ∈ Icc a b, HasDerivWithinAt (fun t => Real.log ((other t)^2)) (q V) (Icc a b) V) →
          EqOn other Omega (Icc a b)) := by
  obtain ⟨O, hreg, hpos, hbase, hode, huniq⟩ := lapseOdeExterior_coefficient hab hM hq
  have heq : ∀ V ∈ Icc a b, (Real.sqrt (O V))^2 = O V :=
    fun V hV => Real.sq_sqrt (hpos V hV).le
  refine ⟨fun V => Real.sqrt (O V), hreg.sqrt (fun V hV => (hpos V hV).ne'),
    fun V hV => Real.sqrt_pos.2 (hpos V hV), ?_, ?_, ?_⟩
  · rw [heq a ⟨le_rfl, hab.le⟩, hbase]
  · intro V hV
    exact (hode V hV).congr (fun t ht => congrArg Real.log (heq t ht))
      (congrArg Real.log (heq V hV))
  · intro other hp hb hd V hV
    have hs := huniq (fun t => (other t)^2) (fun t ht => sq_pos_of_pos (hp t ht)) hb hd hV
    have hsq := heq V hV
    have ho := hp V hV
    have hO := Real.sqrt_nonneg (O V)
    nlinarith

end CriticalCollapse.Eps290
