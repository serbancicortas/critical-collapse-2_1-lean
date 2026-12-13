module

public import CriticalCollapse.Proofs.BnChainE.TopData
public import CriticalCollapse.Proofs.Bnc181.Assembly
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.CovRootA.Chart
public import CriticalCollapse.Proofs.DoubleNull.Diffeo
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Section3.PhiCenterLog

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology Function B0 Bnc181 BnChainE DoubleNull Elem

set_option autoImplicit false

private theorem top_left_endpoint {l b t X : ℝ} {K : ℝ → ℝ}
    (hX : t ≤ X) (hK : IsIncrDiffeoOn 4 K (invFunOn K (Icc l b)) (Icc l b) (Icc t X)) :
    l ∈ Icc l b ∧ K l = t := by
  obtain ⟨v, hv⟩ := hK.nontrivial.nonempty
  have hl : l ∈ Icc l b := ⟨le_rfl, hv.1.trans hv.2⟩
  have ht : t ∈ Icc t X := ⟨le_rfl, hX⟩
  have hi := hK.mapsTo_inv ht
  have hle := hK.strictMonoOn.monotoneOn hl hi hi.1
  rw [hK.rightInvOn ht] at hle
  exact ⟨hl, le_antisymm hle (hK.mapsTo hl).1⟩

private theorem centre_trace_derivative {D : Set (ℝ × ℝ)} {I : Set ℝ} {t j : ℝ}
    {g : ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hg : HasDerivWithinAt g j I t) (hmap : MapsTo (fun u => (u, g u)) I D)
    (hf : DifferentiableWithinAt ℝ f D (t, g t)) :
    HasDerivWithinAt (fun u => f (u, g u))
      (partialU D f (t, g t) + j * partialV D f (t, g t)) I t := by
  have h := hf.hasFDerivWithinAt.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t I).prodMk hg) hmap
  change HasDerivWithinAt (fun u => f (u, g u)) (fderivWithin ℝ f D (t, g t) (1, j)) I t at h
  convert h using 1
  change fderivWithin ℝ f D (t, g t) (1, 0) + j * fderivWithin ℝ f D (t, g t) (0, 1) =
    fderivWithin ℝ f D (t, g t) (1, j)
  rw [show ((1, j) : ℝ × ℝ) = (1, 0) + j • (0, 1) by ext <;> simp, map_add, map_smul]
  rfl

private theorem scalar_centre_derivative {D : Set (ℝ × ℝ)} {I : Set ℝ}
    {Λ t j F' : ℝ} {g F : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (ht : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t) (hg : HasDerivWithinAt g j I t)
    (hF : HasDerivWithinAt F F' I t) (hmap : MapsTo (fun u => (u, g u)) I D)
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hzero : ∀ u ∈ I, r (u, g u) = 0) (hdata : ∀ u ∈ I, φ (u, g u) = F u)
    (hslope : 0 < partialV D r (t, g t)) :
    2 * j * partialV D φ (t, g t) = F' := by
  have hr := centre_trace_derivative hg hmap
    (hsol.2.2.2.1.differentiableOn (by norm_num) _ (hmap ht))
  have hφ := centre_trace_derivative hg hmap
    (hsol.2.2.2.2.1.differentiableOn (by norm_num) _ (hmap ht))
  have hrt := hI.eq_deriv _ (hr.congr (fun u hu => (hzero u hu).symm) (hzero t ht).symm)
    (hasDerivWithinAt_const t I (0 : ℝ))
  have hφt := hI.eq_deriv _ (hφ.congr (fun u hu => (hdata u hu).symm) (hdata t ht).symm) hF
  have heq := (hsol.2.2.2.2.2.2 _ (hmap ht)).1
  rw [hzero t ht] at heq
  have hru : partialU D r (t, g t) = -(j * partialV D r (t, g t)) := by linarith
  rw [hru] at heq
  have hprod : partialV D r (t, g t) *
      (j * partialV D φ (t, g t) - partialU D φ (t, g t)) = 0 := by nlinarith only [heq]
  have hsplit := (mul_eq_zero.mp hprod).resolve_left hslope.ne'
  linarith

/-- The top chart has the centre-chart first derivative at the vertex,
and the radius and lapse there have the required background normalization.
The scalar wave equation determines the outgoing scalar derivative from
the centre trace in each chart. -/
theorem bndThmp_vertex_chart_derivative
    {n : ℕ} (hn : 4 ≤ n) {Λ a t X b ε : ℝ} {D S : Set (ℝ × ℝ)} {J : Set ℝ}
    {K : ℝ → ℝ} {Ωbg rbg φbg Ω r φ : ℝ × ℝ → ℝ}
    (ht : t = uEps ε)
    (hta : a < t) (htX : t < X) (ht₀ : t < 0) (hε : ε ≠ 1)
    (htJ : t ∈ J) (hJ : UniqueDiffWithinAt ℝ J t)
    (hmap : MapsTo (fun u => (u, b0VGamma n u)) J D)
    (hbg : IsDoubleNullSolution 3 Λ D Ωbg rbg φbg)
    (hrbg : ∀ u ∈ J, rbg (u, b0VGamma n u) = 0)
    (hφbg : ∀ u ∈ J, φbg (u, b0VGamma n u) = phiCenterLog (b0c n) u)
    (hslope : 0 < partialV D rbg (t, b0VGamma n t))
    (hS : S = bnc04Domain a t X)
    (hsol : IsDoubleNullSolution 3 Λ S Ω r φ)
    (hcen : ∀ u ∈ Icc a t, r (u, u) = 0 ∧ partialV S r (u, u) = 1 / 2 ∧ Ω (u, u) = 1 ∧
      φ (u, u) = (1 - ε) * phiCenterLog (b0c n) u) :
    let l := b0VGamma n t
    let I := Icc l b
    IsIncrDiffeoOn 4 K (invFunOn K I) I (Icc t X) →
    (∀ V ∈ I, (t, V) ∈ D) →
    (∀ V ∈ I, r (t, K V) = rbg (t, V) ∧ φ (t, K V) = (1 - ε) * φbg (t, V) ∧
      Ω (t, K V) * derivWithin K I V = Real.exp (bndTopData D Ωbg rbg φbg ε V).2.1) →
    derivWithin K I l * deriv (b0VGamma n) t = 1 ∧
      partialV D rbg (t, l) = derivWithin K I l / 2 ∧ Ωbg (t, l) = 2 * partialV D rbg (t, l) := by
  intro l I hK htopmap htop
  obtain ⟨hIleft, hKl⟩ := top_left_endpoint htX.le hK
  have hlog : HasDerivAt (phiCenterLog (b0c n)) (-b0c n / t) t := by
    have h : HasDerivAt (fun u : ℝ => Real.log (-u)) (1 / t) t := by
      simpa only [Pi.neg_apply, id_eq, neg_div_neg_eq] using
        ((hasDerivAt_id t).neg.log (neg_ne_zero.mpr ht₀.ne))
    change HasDerivAt (fun u : ℝ => -b0c n * Real.log (-u)) (-b0c n / t) t
    simpa only [mul_one_div] using h.const_mul (-b0c n)
  have hlogne : -b0c n / t ≠ 0 := div_ne_zero (neg_ne_zero.mpr (b0Par_c_pos n hn).ne') ht₀.ne
  have hbgφ := scalar_centre_derivative htJ hJ (CovRootA.centreChartJacobian hn ht₀).2.1.hasDerivWithinAt
    hlog.hasDerivWithinAt hmap hbg hrbg hφbg hslope
  have hdiag : MapsTo (fun u : ℝ => (u, u)) (Icc a t) S := by
    rw [hS]
    exact fun _ hu => ⟨hu.1, hu.2, le_rfl, hu.2.trans htX.le⟩
  have hvt : t ∈ Icc a t := ⟨hta.le, le_rfl⟩
  have hrt := (hcen t hvt).2.1
  have hφ := scalar_centre_derivative hvt (uniqueDiffOn_Icc hta t hvt) (hasDerivWithinAt_id t _)
    (hlog.hasDerivWithinAt.const_mul (1 - ε)) hdiag hsol
    (fun _ hu => (hcen _ hu).1) (fun _ hu => (hcen _ hu).2.2.2) (hrt ▸ by norm_num)
  simp only [id_eq, mul_one] at hφ
  have hSmap : MapsTo (fun v => (t, v)) (Icc t X) S := by
    rw [hS]
    exact fun _ hv => ⟨hta.le, le_rfl, hv.1, hv.2⟩
  have hK' := hK.hasDerivWithinAt (by norm_num) hIleft
  have hrK := ((GammaCe.trace_hasDerivWithinAt hSmap
    (hsol.2.2.2.1.differentiableOn (by norm_num) _ (hSmap (hK.mapsTo hIleft)))).comp l hK' hK.mapsTo)
  have hrB := GammaCe.trace_hasDerivWithinAt htopmap
    (hbg.2.2.2.1.differentiableOn (by norm_num) _ (htopmap l hIleft))
  have hrEq := (hK.uniqueDiffOn l hIleft).eq_deriv _ (hrK.congr
    (fun V hV => (htop V hV).1.symm) (htop l hIleft).1.symm) hrB
  rw [hKl, hrt, div_eq_mul_inv] at hrEq
  have hφK := ((GammaCe.trace_hasDerivWithinAt hSmap
    (hsol.2.2.2.2.1.differentiableOn (by norm_num) _ (hSmap (hK.mapsTo hIleft)))).comp l hK' hK.mapsTo)
  have hφB := (GammaCe.trace_hasDerivWithinAt htopmap
    (hbg.2.2.2.2.1.differentiableOn (by norm_num) _ (htopmap l hIleft))).const_mul (1 - ε)
  have hφEq := (hK.uniqueDiffOn l hIleft).eq_deriv _ (hφK.congr
    (fun V hV => (htop V hV).2.1.symm) (htop l hIleft).2.1.symm) hφB
  rw [hKl] at hφEq
  change 2 * deriv (b0VGamma n) t * partialV D φbg (t, l) = -b0c n / t at hbgφ
  have hcoef : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  refine ⟨?_, by linarith, ?_⟩
  · apply (mul_right_cancel₀ (mul_ne_zero hcoef hlogne))
    linear_combination
      2 * deriv (b0VGamma n) t * hφEq - (derivWithin K I l * deriv (b0VGamma n) t) * hφ +
        (1 - ε) * hbgφ
  · let z := partialV D rbg (t, l)
    have hz : 0 < z := hslope
    have hchart : derivWithin K I l = 2 * z := by dsimp [z]; linarith
    have hΩ := (htop l hIleft).2.2
    rw [hKl, (hcen t hvt).2.2.1, one_mul, hchart] at hΩ
    have he := congrArg Real.log hΩ
    rw [Real.log_exp, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hz.ne'] at he
    simp only [bndTopData, ← ht] at he
    change Real.log 2 + Real.log z = ε * (2 - ε) * Real.log 2 + (1 - ε)^2 *
      (Real.log (Ωbg (t, l)) - Real.log z) + Real.log z at he
    have hprod : (1 - ε)^2 * (Real.log (Ωbg (t, l)) - (Real.log 2 + Real.log z)) = 0 := by
      linear_combination -he
    have heq := (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 hcoef)
    have hΩpos := hbg.2.2.2.2.2.1 _ (htopmap l hIleft)
    apply Real.strictMonoOn_log.injOn hΩpos (mul_pos (by norm_num) hz)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hz.ne']
    exact sub_eq_zero.mp heq

/-- The prescribed top and centre traces determine the background centre
trace on the entire time interval swept out by the vertices. -/
theorem bndThmp_background_centre_trace
    {n : ℕ} {εa εb : ℝ} {K : ℝ → ℝ → ℝ} {cut X : ℝ → ℝ}
    {rbg φbg : ℝ × ℝ → ℝ} {r φ : ℝ → ℝ × ℝ → ℝ}
    (ha : 0 < εa) (hab : εa ≤ εb) (havoid : (1 : ℝ) ∉ Icc εa εb)
    (hB : ∀ ε ∈ Icc εa εb,
      let t := uEps ε
      let I := Icc (b0VGamma n t) (cut ε)
      t < X ε ∧ IsIncrDiffeoOn 4 (K ε) (invFunOn (K ε) I) I (Icc t (X ε)) ∧
      (∀ V ∈ I, r ε (t, K ε V) = rbg (t, V) ∧ φ ε (t, K ε V) = (1 - ε) * φbg (t, V)) ∧
      r ε (t, t) = 0 ∧ φ ε (t, t) = (1 - ε) * phiCenterLog (b0c n) t) :
    ∀ u ∈ Icc (uEps εb) (uEps εa),
      rbg (u, b0VGamma n u) = 0 ∧ φbg (u, b0VGamma n u) = phiCenterLog (b0c n) u := by
  have hmem : Icc εa εb ⊆ Ioi (0 : ℝ) := fun _ h => ha.trans_le h.1
  have him := (bn01_continuousOn.mono hmem).image_Icc_of_antitoneOn hab
    (bn01_strictAntiOn.antitoneOn.mono hmem)
  rw [← him]
  rintro _ ⟨ε, hε, rfl⟩
  obtain ⟨hX, hK, htop, hr, hφ⟩ := hB ε hε
  obtain ⟨hl, he⟩ := top_left_endpoint hX.le hK
  obtain ⟨hrbg, hφbg⟩ := htop _ hl
  rw [he, hr] at hrbg
  rw [he, hφ] at hφbg
  have hcoef : 1 - ε ≠ 0 := sub_ne_zero.mpr (fun he => havoid (he ▸ hε))
  exact ⟨hrbg.symm, (mul_left_cancel₀ hcoef hφbg).symm⟩

/-- The member data force the background to be normalized along the open
vertex-time interval. Continuity gives the same identities at the vertex
of the scalar-free member when that parameter is in the interval. -/
theorem bndThmp_background_centre_normalized
    {n : ℕ} (hn : 4 ≤ n) {Λ a V₀ εa εb : ℝ} (hV₀ : 0 < V₀)
    (ha : 0 < εa) (hab : εa < εb)
    {K : ℝ → ℝ → ℝ} {cut X : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (hbg : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωbg rbg φbg)
    (hslope : ∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) rbg p)
    (hleft : a < uEps εb)
    (hB : ∀ ε ∈ Ioo εa εb,
      let t := uEps ε
      let I := Icc (b0VGamma n t) (cut ε)
      let D := bnc04Domain a t (X ε)
      cut ε ≤ V₀ ∧ t < X ε ∧
      IsIncrDiffeoOn 4 (K ε) (invFunOn (K ε) I) I (Icc t (X ε)) ∧
      IsDoubleNullSolution 3 Λ D (Ω ε) (r ε) (φ ε) ∧
      (∀ V ∈ I,
        r ε (t,K ε V) = rbg (t,V) ∧ φ ε (t,K ε V) = (1-ε) * φbg (t,V) ∧
        Ω ε (t,K ε V) * derivWithin (K ε) I V =
          Real.exp (bndTopData (b0P n a V₀) Ωbg rbg φbg ε V).2.1) ∧
      (∀ u ∈ Icc a t, r ε (u,u) = 0 ∧ partialV D (r ε) (u,u) = 1 / 2 ∧
        Ω ε (u,u) = 1 ∧ φ ε (u,u) = (1-ε)*phiCenterLog (b0c n) u)) :
    ∀ u ∈ Ioo (uEps εb) (uEps εa),
      let p := (u,b0VGamma n u)
      rbg p = 0 ∧ φbg p = phiCenterLog (b0c n) u ∧
      Ωbg p = 2 * partialV (b0P n a V₀) rbg p ∧
      2 * partialV (b0P n a V₀) rbg p * deriv (b0VGamma n) u = 1 := by
  let J := Ioo (uEps εb) (uEps εa)
  let J' := J ∩ ({uEps 1}ᶜ : Set ℝ)
  let D := b0P n a V₀
  let Γ := fun u => (u,b0VGamma n u)
  have hneg (u : ℝ) (hu : u ∈ J) : u < 0 := hu.2.trans (uEps_neg ha)
  have hm : MapsTo Γ J D := fun _ hu =>
    ⟨hleft.le.trans hu.1.le,hneg _ hu,le_rfl,(b0Vchart_neg (hneg _ hu)).le.trans hV₀.le⟩
  have hdg (u : ℝ) (hu : u ∈ J) := (CovRootA.centreChartJacobian hn (hneg u hu)).2.1
  have hcΓ : ContinuousOn Γ J :=
    continuousOn_id.prodMk (fun u hu => (hdg u hu).continuousAt.continuousWithinAt)
  have hJ' : J ⊆ closure J' := (dense_compl_singleton (uEps 1)).open_subset_closure_inter isOpen_Ioo
  have hsub : J' ⊆ J := inter_subset_left
  have him : uEps '' Ioo εa εb = J := by
    have hsub' : Icc εa εb ⊆ Ioi (0 : ℝ) := fun _ h => ha.trans_le h.1
    exact (bn01_continuousOn.mono hsub').image_Ioo_of_strictAntiOn hab.le
      (bn01_strictAntiOn.mono hsub')
  have hre (u : ℝ) (hu : u ∈ J') : ∃ ε ∈ Ioo εa εb, ε ≠ 1 ∧ uEps ε = u := by
    obtain ⟨ε,hε,he⟩ := show u ∈ uEps '' Ioo εa εb from him ▸ hu.1
    refine ⟨ε,hε,?_ ,he⟩
    rintro rfl
    exact hu.2 (by simpa using he.symm)
  have htrace (u : ℝ) (hu : u ∈ J') :
      rbg (Γ u) = 0 ∧ φbg (Γ u) = phiCenterLog (b0c n) u := by
    obtain ⟨ε,hε,hne,rfl⟩ := hre u hu
    obtain ⟨_,hX,hK,_,htop,hc⟩ := hB ε hε
    obtain ⟨hl,hKl⟩ := top_left_endpoint hX.le hK
    obtain ⟨hr,hφ,_⟩ := htop _ hl
    have hmem : uEps ε ∈ Icc a (uEps ε) := ⟨hleft.le.trans hu.1.1.le,le_rfl⟩
    rw [hKl,(hc _ hmem).1] at hr
    rw [hKl,(hc _ hmem).2.2.2] at hφ
    exact ⟨hr.symm,(mul_left_cancel₀ (sub_ne_zero.mpr hne.symm) hφ).symm⟩
  have hr : EqOn (fun u => rbg (Γ u)) (fun _ => 0) J :=
    EqOn.of_subset_closure (fun u hu => (htrace u hu).1)
      (hbg.2.2.2.1.continuousOn.comp hcΓ hm) continuousOn_const hsub hJ'
  have hlog : ContinuousOn (phiCenterLog (b0c n)) J :=
    continuousOn_const.mul (continuousOn_id.neg.log (fun u hu => (neg_pos.mpr (hneg u hu)).ne'))
  have hφ : EqOn (fun u => φbg (Γ u)) (phiCenterLog (b0c n)) J :=
    EqOn.of_subset_closure (fun u hu => (htrace u hu).2)
      (hbg.2.2.2.2.1.continuousOn.comp hcΓ hm) hlog hsub hJ'
  have hj (u : ℝ) (hu : u ∈ J') : Ωbg (Γ u) = 2 * partialV D rbg (Γ u) ∧
      2 * partialV D rbg (Γ u) * deriv (b0VGamma n) u = 1 := by
    obtain ⟨ε,hε,hne,rfl⟩ := hre u hu
    obtain ⟨hcut,hX,hK,hs,htop,hc⟩ := hB ε hε
    have htime := hneg _ hu.1
    have hleft' := hleft.trans hu.1.1
    have hJdiff : UniqueDiffWithinAt ℝ J (uEps ε) := isOpen_Ioo.uniqueDiffOn _ hu.1
    obtain ⟨h₁,h₂,h₃⟩ := bndThmp_vertex_chart_derivative hn rfl hleft' hX htime hne
      hu.1 hJdiff hm hbg (fun _ hv => hr hv) (fun _ hv => hφ hv)
      (hslope _ (hm hu.1)) rfl hs hc hK
      (fun V hV => ⟨hleft'.le,htime,hV.1,hV.2.trans hcut⟩) htop
    refine ⟨h₃,?_⟩
    rw [h₂]
    linarith only [h₁]
  have hdc : ContinuousOn (fun u => deriv (b0VGamma n) u) J := by
    have hC : ContDiffOn ℝ 2 (b0VGamma n) (Iio 0) := by
      change ContDiffOn ℝ 2 (fun u : ℝ => -(|u| ^ (1 / (2 * (n : ℝ))))) (Iio 0)
      have hbase : ContDiffOn ℝ 2 (fun u : ℝ => -u) (Iio 0) := by fun_prop
      have hp : ContDiffOn ℝ 2 (fun u : ℝ => (-u) ^ (1 / (2 * (n : ℝ)))) (Iio 0) :=
        fun u hu => (Real.contDiffAt_rpow_const_of_ne (neg_pos.mpr hu).ne').comp_contDiffWithinAt
          u (hbase u hu)
      apply hp.neg.congr
      intro u hu
      simp [abs_of_neg (show u < 0 from hu)]
    have hc := hC.continuousOn_derivWithin isOpen_Iio.uniqueDiffOn (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    exact (hc.mono hneg).congr
      (fun u hu => (derivWithin_of_mem_nhds (Iio_mem_nhds (hneg u hu))).symm)
  have hd := (Calc.contDiffOn_partialV hbg.2.1 hbg.2.2.2.1).continuousOn.comp hcΓ hm
  have hΩ : EqOn (fun u => Ωbg (Γ u)) (fun u => 2 * partialV D rbg (Γ u)) J :=
    EqOn.of_subset_closure (fun u hu => (hj u hu).1)
      (hbg.2.2.1.continuousOn.comp hcΓ hm) (continuousOn_const.mul hd) hsub hJ'
  have hV : EqOn (fun u => 2 * partialV D rbg (Γ u) * deriv (b0VGamma n) u) (fun _ => 1) J :=
    EqOn.of_subset_closure (fun u hu => (hj u hu).2)
      ((continuousOn_const.mul hd).mul hdc) continuousOn_const hsub hJ'
  exact fun u hu => ⟨hr hu,hφ hu,hΩ hu,hV hu⟩

end CriticalCollapse.Cond
