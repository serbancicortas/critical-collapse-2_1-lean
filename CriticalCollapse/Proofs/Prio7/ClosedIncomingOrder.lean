module

public import CriticalCollapse.Proofs.Prio7.ClippedThirdScalarTransport
public import CriticalCollapse.Proofs.Ria279.C3LapseSourceIdentityFive
public import CriticalCollapse.Proofs.Ria279.LapseRectangleTransport
public import CriticalCollapse.Proofs.RrChainA.RegionGeometry
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
namespace CriticalCollapse.Prio7
open Set Filter Topology MeasureTheory DoubleNull GarfExact Ria279 Rij276 NCData Rrx294 RrChainA

/-- For K6a and K6c, a continuous interior horizontal derivative identifies the
horizontal component of any within-domain differential on the closed convex region. -/
private theorem incomingOrderOnConvex {G : Set (ℝ × ℝ)} {g b : ℝ × ℝ → ℝ}
    (hG : Convex ℝ G) (hne : (interior G).Nonempty) (hg : ContinuousOn g G)
    (hb : ContinuousOn b G)
    (hline : ∀ q ∈ interior G, HasDerivAt (fun x => g (x,q.2)) (b q) q.1)
    {p : ℝ × ℝ} (hp : p ∈ G) (hd : DifferentiableWithinAt ℝ g G p) :
    partialU G g p = b p := by
  obtain ⟨q,hq⟩ := hne
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  let e : ℝ × ℝ := (δ/2,0)
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : q+s • e ∈ interior G := by
    apply hball
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    have hnorm : ‖e‖ = δ/2 := by simp [e, Prod.norm_def, abs_of_pos hδ, (half_pos hδ).le]
    rw [hnorm]
    nlinarith only [hδ,mul_nonneg (sub_nonneg.mpr hs.2) (half_pos hδ).le]
  let x (t s : ℝ) := p+t • (q+s • e-p)
  have hx {t s : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
      x t s ∈ interior G := hG.add_smul_sub_mem_interior hp (he s hs) ⟨ht.1,ht.2.le⟩
  have hex (t : ℝ) : ∃ s ∈ Icc (0:ℝ) 1, t ∈ Ioo (0:ℝ) 1 →
      (g (x t 1)-g (x t 0)) / t = (δ/2)*b (x t s) := by
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · have hcont : ContinuousOn (fun s => g (x t s)) (Icc (0:ℝ) 1) :=
        hg.comp (by dsimp [x]; fun_prop) (fun s hs => interior_subset (hx ht hs))
      have hDer (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
          HasDerivAt (fun s => g (x t s)) (b (x t s)*(t*(δ/2))) s := by
        have hxd : HasDerivAt (fun z => (x t z).1) (t*(δ/2)) s := by
          change HasDerivAt (fun z => p.1+t*(q.1+z*(δ/2)-p.1)) (t*(δ/2)) s
          simpa using ((((hasDerivAt_id s).mul_const (δ/2)).const_add q.1).sub_const p.1 |>.const_mul t |>.const_add p.1)
        have hh := (hline _ (hx ht (Ioo_subset_Icc_self hs))).comp s hxd
        convert hh using 1
        ext z
        dsimp [Function.comp,x,e]
        simp [Prod.add_def,Prod.sub_def]
      obtain ⟨s,hs,hslope⟩ := exists_hasDerivAt_eq_slope _ _ (by norm_num : (0:ℝ) < 1) hcont hDer
      refine ⟨s,Ioo_subset_Icc_self hs,fun _ => ?_⟩
      simp only [sub_zero,div_one] at hslope
      rw [← hslope]
      field_simp [ht.1.ne']
    · exact ⟨0,by simp,fun h => (ht h).elim⟩
  choose s hs hslope using hex
  have hxt : Tendsto (fun t => x t (s t)) (𝓝[>] (0:ℝ)) (𝓝[G] p) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · rw [Metric.tendsto_nhds]
      intro ε hε
      have htend : Tendsto (fun t : ℝ => |t| *(‖q-p‖+‖e‖)) (𝓝[>] 0) (𝓝 0) := by
        have h : ContinuousWithinAt (fun t : ℝ => |t| * (‖q-p‖+‖e‖)) (Ioi 0) 0 :=
          continuous_abs.continuousAt.continuousWithinAt.mul_const _
        simpa using h.tendsto
      filter_upwards [Metric.tendsto_nhds.mp htend ε hε] with t ht
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at ht
      apply lt_of_le_of_lt _ ht
      change dist (p+t • (q+s t • e-p)) p ≤ |t| * (‖q-p‖+‖e‖)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [add_sub_right_comm]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs t).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hs t).2
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
      exact interior_subset (hx ht (hs t))
  have hright := (hb p hp).tendsto.comp hxt
  let A := fderivWithin ℝ g G p
  have hray (i : ℝ) (hi : i ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun t => g (x t i)) (A (q+i • e-p)) (Icc (0:ℝ) 1) 0 := by
    have hPath : HasDerivWithinAt (fun t => x t i) (q+i • e-p) (Icc (0:ℝ) 1) 0 := by
      simpa [x] using ((hasDerivAt_id (0:ℝ)).smul_const (q+i • e-p)).const_add p |>.hasDerivWithinAt
    have hmap : MapsTo (fun t => x t i) (Icc (0:ℝ) 1) G := by
      intro t ht
      change x t i ∈ G
      rw [show x t i = (1-t) • p+t • (q+i • e) by
        simp only [x,smul_sub,sub_smul,one_smul]; abel]
      exact hG hp (interior_subset (he i hi)) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    have hD : HasFDerivWithinAt g A G (x 0 i) := by simpa [x,A] using hd.hasFDerivWithinAt
    exact hD.comp_hasDerivWithinAt 0 hPath hmap
  have hDiff := (hray 1 (by simp)).sub (hray 0 (by simp))
  have hT := hasDerivWithinAt_iff_tendsto_slope.mp hDiff
  have hle : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc (0:ℝ) 1 \ {0}] 0 := by
    apply nhdsWithin_le_iff.mpr
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
    exact ⟨⟨ht.1.le,ht.2.le⟩,by simpa using ht.1.ne'⟩
  have hl : Tendsto (fun t => (g (x t 1)-g (x t 0))/t) (𝓝[>] 0) (𝓝 (A e)) := by
    have hA : A (q+(1:ℝ) • e-p)-A (q+(0:ℝ) • e-p) = A e := by
      rw [← map_sub]
      congr 1
      simp only [one_smul,zero_smul,add_zero]
      abel
    change Tendsto _ _ (𝓝 (A (q+(1:ℝ) • e-p)-A (q+(0:ℝ) • e-p))) at hT
    rw [hA] at hT
    have hf : slope ((fun t => g (x t 1)) - (fun t => g (x t 0))) 0 =
        (fun t => (g (x t 1)-g (x t 0))/t) := by
      funext t
      rw [slope_def_field]
      simp only [Pi.sub_apply,sub_zero,x,zero_smul,add_zero,sub_self]
    rw [← hf]
    exact hT.mono_left hle
  have hr : Tendsto (fun t => (g (x t 1)-g (x t 0))/t) (𝓝[>] 0) (𝓝 ((δ/2)*b p)) := by
    apply (hright.const_mul (δ/2)).congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with t ht
    exact (hslope t ht).symm
  have hEq := tendsto_nhds_unique hl hr
  have heq : e = (δ/2) • ((1:ℝ),0) := by simp [e]
  rw [heq, map_smul, smul_eq_mul] at hEq
  exact mul_left_cancel₀ (half_pos hδ).ne' hEq


/-- A differentiated rectangle identity gives the horizontal slice derivative
at each interior point. -/
private theorem incomingFromRectangles {G : Set (ℝ × ℝ)} {g b : ℝ × ℝ → ℝ}
    (hb : ContinuousOn b G)
    (hrect : ∀ {a u l v h : ℝ}, a ≤ u → l < v → v < h →
      Icc a u ×ˢ Icc l h ⊆ G →
      g (u,v)-g (a,v) = ∫ t in a..u, b (t,v))
    {q : ℝ × ℝ} (hq : q ∈ interior G) :
    HasDerivAt (fun t => g (t,q.2)) (b q) q.1 := by
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  let J := Icc (q.1-δ/2) (q.1+δ/2)
  have hBox : J ×ˢ Icc (q.2-δ/2) (q.2+δ/2) ⊆ G := by
    intro p hp
    apply interior_subset (hball _)
    rw [Metric.mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff]
    simp only [Prod.fst_sub, Prod.snd_sub]
    have h₁ : q.1-δ/2 ≤ p.1 ∧ p.1 ≤ q.1+δ/2 := hp.1
    have h₂ : q.2-δ/2 ≤ p.2 ∧ p.2 ≤ q.2+δ/2 := hp.2
    exact ⟨abs_lt.mpr ⟨by linarith [h₁.1],by linarith [h₁.2]⟩,
      abs_lt.mpr ⟨by linarith [h₂.1],by linarith [h₂.2]⟩⟩
  have hJ : J ∈ 𝓝 q.1 := Icc_mem_nhds (by linarith) (by linarith)
  have hqJ : q.1 ∈ J := mem_of_mem_nhds hJ
  have hbJ : ContinuousOn (fun t => b (t,q.2)) J :=
    hb.comp (by fun_prop) (fun t ht => hBox ⟨ht,by constructor <;> linarith⟩)
  let f : C(J,ℝ) := ⟨fun t => b (t.1,q.2), continuousOn_iff_continuous_domRestrict.mp hbJ⟩
  obtain ⟨B,hB⟩ := f.exists_restrict_eq isClosed_Icc
  have hEq (t : ℝ) (ht : t ∈ J) : B t = b (t,q.2) :=
    congrArg (fun F : C(J,ℝ) => F ⟨t,ht⟩) hB
  have hD := (intervalIntegral.integral_hasDerivAt_right
    (B.continuous.intervalIntegrable (q.1-δ/2) q.1)
    B.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    B.continuous.continuousAt).const_add (g (q.1-δ/2,q.2))
  rw [hEq _ hqJ,Prod.mk.eta] at hD
  apply hD.congr_of_eventuallyEq
  filter_upwards [hJ] with u hu
  have hI : (∫ t in q.1-δ/2..u, B t) = ∫ t in q.1-δ/2..u, b (t,q.2) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu.1]
    exact fun t ht => hEq t ⟨ht.1,ht.2.trans hu.2⟩
  rw [hI,← hrect hu.1 (by linarith) (by linarith)
    (fun p hp => hBox ⟨⟨hp.1.1,hp.1.2.trans hu.2⟩,hp.2⟩)]
  ring

/-- R63B-4 K6c. On the entire clipped domain, the literal fourth mixed
lapse partial is bounded by the twice differentiated wave source. -/
theorem r63b4_closedLapseIncomingOrder {G : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ G Ω r φ)
    (hG0 : G ⊆ D0) (hG : Convex ℝ G)
    (hCl : G ⊆ closure (interior G)) {p : ℝ × ℝ} (hp : p ∈ G) :
    let L := logLapseError Ω c
    |partialU G (partialV G (partialV G (partialV G L))) p| ≤
      |partialV G (partialV G (partialU G (partialV G L))) p| := by
  intro L
  let g := partialV G (partialV G (partialV G L))
  let b := partialV G (partialV G (partialU G (partialV G L)))
  change |partialU G g p| ≤ |b p|
  by_cases hd : DifferentiableWithinAt ℝ g G p
  · have hRef := garfExact_solution c 3 (by norm_num)
    have hL : ContDiffOn ℝ 3 L G :=
      (hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')).sub
        ((hRef.2.2.1.log (fun q hq => (hRef.2.2.2.2.2.1 q hq).ne')).mono hG0)
    have hL₁ := contDiffOn_partialV (n := 2) hL hs.2.1
    have hL₂ := contDiffOn_partialV (n := 1) hL₁ hs.2.1
    have hQ := contDiffOn_partialV (n := 1)
      (ribC3lapse_waveSourceRegularity (c := c) (LocRi191.gtContU_solution_two hs)
        hG0 hs.2.2.2.2.1) hs.2.1
    have hComm : EqOn (partialU G (partialV G (partialV G L)))
        (partialV G (partialU G (partialV G L))) G :=
      fun q hq => partialU_partialV_comm hL₁ hs.2.1 hq (hCl hq)
    have hg : ContinuousOn g G :=
      (contDiffOn_partialV (n := 0) hL₂ hs.2.1).continuousOn
    have hb : ContinuousOn b G :=
      (contDiffOn_partialV (n := 0) hQ hs.2.1).continuousOn
    have hn : (interior G).Nonempty := closure_nonempty_iff.mp ⟨p,hCl hp⟩
    have hLine (q : ℝ × ℝ) (hq : q ∈ interior G) :
        HasDerivAt (fun t => g (t,q.2)) (b q) q.1 :=
      incomingFromRectangles hb
        (fun hau hlv hvh hrect =>
          ribLapse2_rectangle_transport hau hlv hvh hs.2.1 hL₂ hQ hrect hComm) hq
    rw [incomingOrderOnConvex hG hn hg hb hLine hp hd]
  · simp only [partialU,fderivWithin_zero_of_not_differentiableWithinAt hd,zero_apply,abs_zero]
    exact abs_nonneg _

/-- R63B-4 K6a. The literal mixed fourth weighted-scalar partial is
bounded by the twice differentiated wave source throughout the off-centre domain. -/
theorem r63b4_closedWeightedIncomingOrder {G : Set (ℝ × ℝ)} {Λ c : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ G Ω r φ)
    (hG0 : G ⊆ D0) (hG : Convex ℝ G)
    (hCl : G ⊆ closure (interior G))
    (hPos : ∀ q ∈ G, q.1 < q.2 → 0 < r q)
    {p : ℝ × ℝ} (hp : p ∈ G) (hp' : p.1 < p.2) :
    let w := fun q => Real.sqrt (r q)*(φ q-phi c q)
    |partialU G (partialV G (partialV G (partialV G w))) p| ≤
      |partialV G (partialV G (partialU G (partialV G w))) p| := by
  intro w
  let O : Set (ℝ × ℝ) := {q | q.1 < q.2}
  let E := G ∩ O
  let g := partialV G (partialV G (partialV G w))
  let b := partialV G (partialV G (partialU G (partialV G w)))
  change |partialU G g p| ≤ |b p|
  have hO : IsOpen O := isOpen_lt continuous_fst continuous_snd
  have hpE : p ∈ E := ⟨hp,hp'⟩
  by_cases hd : DifferentiableWithinAt ℝ g G p
  · let F := LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ
    have hConvO : Convex ℝ O := by
      convert convex_halfSpace_lt F.isLinear (0:ℝ) using 1
      ext q
      simp [O,F,sub_neg]
    have hE := hG.inter hConvO
    have hne : (interior E).Nonempty := by
      obtain ⟨q,hqO,hqG⟩ := mem_closure_iff_nhds.mp (hCl hp) O (hO.mem_nhds hp')
      change (interior (G ∩ O)).Nonempty
      rw [interior_inter,hO.interior_eq]
      exact ⟨q,hqG,hqO⟩
    have hW : ContDiffOn ℝ 3 w E :=
      (((hs.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 3 r G).mono inter_subset_left).sqrt (fun q hq => (hPos q hq.1 hq.2).ne')).mul
        ((hs.2.2.2.2.1.sub (((garfExact_smooth c).2.of_le (by norm_num)).mono hG0)).mono inter_subset_left)
    have hED : UniqueDiffOn ℝ E := hs.2.1.inter hO
    have hg : ContinuousOn g E := by
      have hv := (contDiffOn_partialV (n := 0)
        (contDiffOn_partialV (n := 1) (contDiffOn_partialV (n := 2) hW hED) hED) hED).continuousOn
      apply hv.congr
      intro q hq
      simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply,g] using
        (iteratedV_inter_open6 (D := G) hO w 3 hq).symm
    have hs₂ := LocRi191.gtContU_solution_two hs
    have hb : ContinuousOn b E := ribC3phi_waveSecond_continuous_off6 hs₂ hG0 hPos
    have hLine (q : ℝ × ℝ) (hq : q ∈ interior E) :
        HasDerivAt (fun t => g (t,q.2)) (b q) q.1 :=
      incomingFromRectangles hb (fun {a u l v h} hau hlv hvh hrect => by
        have hOff := (hrect (a := (u,l)) ⟨⟨hau,le_rfl⟩,⟨le_rfl,hlv.le.trans hvh.le⟩⟩).2
        exact ribC3phi_source_rectangle6 (c := c) hs₂ hG0 hs.2.2.2.2.1 hCl hPos
          hau hOff hlv hvh (hrect.trans inter_subset_left)) hq
    have hEq := incomingOrderOnConvex hE hne hg hb hLine hpE (hd.mono inter_subset_left)
    unfold partialU at hEq
    change fderivWithin ℝ g (G ∩ O) p (1,0) = b p at hEq
    rw [fderivWithin_inter (hO.mem_nhds hp')] at hEq
    rw [partialU,hEq]
  · simp only [partialU,fderivWithin_zero_of_not_differentiableWithinAt hd,zero_apply,abs_zero]
    exact abs_nonneg _


/-- Region I is convex. The upper graph is the negative of a positive
multiple of a convex power on the negative cone interval. -/
theorem r63b4_convexEpsilonRegion {uIn a c Λ eps : ℝ}
    (ha : a < 0) (hΛ : Λ < 0) (hce : cEps c eps ≠ 0) :
    Convex ℝ (regionIEps uIn a c Λ eps) := by
  intro p hp q hq s t hs ht hst
  let d := (cEps c eps)^2+2
  let K := curveCoeffEps c Λ eps
  have hK : 0 < K := by
    unfold K curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hp' : uIn ≤ p.1 ∧ p.1 ≤ a ∧ p.1 ≤ p.2 ∧ p.2 ≤ vCurveEps c Λ eps p.1 := hp
  have hq' : uIn ≤ q.1 ∧ q.1 ≤ a ∧ q.1 ≤ q.2 ∧ q.2 ≤ vCurveEps c Λ eps q.1 := hq
  have hp0 := hp'.2.1.trans_lt ha
  have hq0 := hq'.2.1.trans_lt ha
  have hsum (z : ℝ) : s*z+t*z = z := by rw [← add_mul,hst,one_mul]
  have hlow : uIn ≤ s*p.1+t*q.1 := by
    rw [← hsum uIn]
    exact add_le_add (mul_le_mul_of_nonneg_left hp'.1 hs) (mul_le_mul_of_nonneg_left hq'.1 ht)
  have hhigh : s*p.1+t*q.1 ≤ a := by
    rw [← hsum a]
    exact add_le_add (mul_le_mul_of_nonneg_left hp'.2.1 hs) (mul_le_mul_of_nonneg_left hq'.2.1 ht)
  have hdiag := add_le_add (mul_le_mul_of_nonneg_left hp'.2.2.1 hs)
    (mul_le_mul_of_nonneg_left hq'.2.2.1 ht)
  have hpow := (convexOn_rpow (show 1 ≤ d by dsimp [d]; nlinarith [sq_nonneg (cEps c eps)])).2
    (show -p.1 ∈ Ici (0:ℝ) by exact neg_nonneg.mpr hp0.le)
    (show -q.1 ∈ Ici (0:ℝ) by exact neg_nonneg.mpr hq0.le) hs ht hst
  simp only [smul_eq_mul,mul_neg] at hpow
  have hpow' : (-(s*p.1+t*q.1))^d ≤ s*(-p.1)^d+t*(-q.1)^d := by
    convert hpow using 2
    ring
  have hpv := hp'.2.2.2
  have hqv := hq'.2.2.2
  rw [rrP_curveFormula hce,abs_of_neg hp0] at hpv
  rw [rrP_curveFormula hce,abs_of_neg hq0] at hqv
  change uIn ≤ s*p.1+t*q.1 ∧ s*p.1+t*q.1 ≤ a ∧ s*p.1+t*q.1 ≤ s*p.2+t*q.2 ∧
    s*p.2+t*q.2 ≤ vCurveEps c Λ eps (s*p.1+t*q.1)
  refine ⟨hlow,hhigh,hdiag,?_⟩
  rw [rrP_curveFormula hce,abs_of_neg (hhigh.trans_lt ha)]
  change s*p.2+t*q.2 ≤ -(K*(-(s*p.1+t*q.1))^d)
  nlinarith only [mul_le_mul_of_nonneg_left hpv hs,mul_le_mul_of_nonneg_left hqv ht,
    mul_le_mul_of_nonneg_left hpow' hK.le]

end CriticalCollapse.Prio7
