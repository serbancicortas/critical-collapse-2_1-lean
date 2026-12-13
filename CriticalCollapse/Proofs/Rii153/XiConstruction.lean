module

public import CriticalCollapse.Proofs.Rii153.Approximate
public import CriticalCollapse.Proofs.Rii153.GammaSmooth
public import CriticalCollapse.Proofs.Rii153.RegionGeometry

@[expose] public section

namespace CriticalCollapse.Rii153

open Set Filter Topology RiiX2
open scoped ContDiff

/-- Graph node RII-GA (RII-MAIN-GAPS §3(ii), arXiv v1 L.1437):
the explicit xi is smooth and positive on the source Region II. -/
theorem xiA_regular {Λ c a : ℝ} (hΛ : Λ < 0) (hc : 0 < c ^ 2) (hc1 : c ^ 2 < 1) :
    ContDiffOn ℝ ∞ (xiA |Λ| (c ^ 2)) (XiOde.regionII a (XiOde.paperCurve Λ c)) ∧
      (∀ p ∈ XiOde.regionII a (XiOde.paperCurve Λ c), 0 < xiA |Λ| (c ^ 2) p) := by
  let D := XiOde.regionII a (XiOde.paperCurve Λ c)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hsub : D ⊆ {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0 ∧ p.1 ≤ curveU |Λ| (c ^ 2) p.2} :=
    fun p hp => ⟨hp.1.2,hp.2.2,(paperCurve_le_iff hΛ hp.1.2 hp.2.2).1 hp.2.1⟩
  have hg := (riiGa_smooth hL hc hc1).mono hsub
  have ha : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => |p.1|) D :=
    contDiffOn_fst.neg.congr (fun p hp => abs_of_neg hp.1.2)
  have hΓ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => curveGamma |Λ| (regionAlpha (c ^ 2)) p.1) D :=
    contDiffOn_const.mul (ha.rpow_const_of_ne (fun p hp => abs_ne_zero.mpr hp.1.2.ne))
  have hΓpos : ∀ p ∈ D, 0 < curveGamma |Λ| (regionAlpha (c ^ 2)) p.1 := by
    intro p hp
    dsimp [curveGamma]
    exact mul_pos (div_pos (by norm_num) hL)
      (Real.rpow_pos_of_pos (abs_pos.mpr hp.1.2.ne) _)
  refine ⟨hg.div hΓ (fun p hp => (hΓpos p hp).ne'),?_⟩
  intro p hp
  exact div_pos (riiGa_pos hL hc hp.2.2 (hsub hp).2.2) (hΓpos p hp)

/-- Graph node RII-GA (RII-MAIN-GAPS §3(ii), arXiv v1 L.1426):
the constructed xi solves the ODE with the frozen within-Region-II
partial, including both source boundaries and the initial corner. -/
theorem xiA_sourceOde {Λ c a : ℝ} (hΛ : Λ < 0) (hc : 0 < c ^ 2) (hc1 : c ^ 2 < 1) :
    ∀ p ∈ XiOde.regionII a (XiOde.paperCurve Λ c),
      partialU (XiOde.regionII a (XiOde.paperCurve Λ c)) (xiA |Λ| (c ^ 2)) p =
        |p.1|⁻¹ * xiA |Λ| (c ^ 2) p *
          ((xiA |Λ| (c ^ 2) p - 1) * |p.1| ^ (2 - regionAlpha (c ^ 2)) -
            c ^ 2 - regionAlpha (c ^ 2)) := by
  let D := XiOde.regionII a (XiOde.paperCurve Λ c)
  let f := xiA |Λ| (c ^ 2)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  obtain ⟨hD,hcl⟩ := sourceRegionII_calculus a Λ c hΛ
  have hf : ContDiffOn ℝ ∞ f D := (xiA_regular hΛ hc hc1).1
  have hf2 : ContDiffOn ℝ 2 f D := hf.of_le (by simp)
  have hpc : ContinuousOn (partialU D f) D :=
    (DoubleNull.contDiffOn_partialU (n := 1) hf2 hD).continuousOn
  have ha : ContinuousOn (fun p : ℝ × ℝ => |p.1|) D := (continuous_abs.comp continuous_fst).continuousOn
  have hn : ∀ p ∈ D, |p.1| ≠ 0 := fun p hp => abs_ne_zero.mpr hp.1.2.ne
  have hR : ContinuousOn (fun p => |p.1|⁻¹ * f p *
      ((f p - 1) * |p.1| ^ (2 - regionAlpha (c ^ 2)) - c ^ 2 - regionAlpha (c ^ 2))) D :=
    ((ha.inv₀ hn).mul hf.continuousOn).mul
      ((((hf.continuousOn.sub continuousOn_const).mul
        (ha.rpow_const (fun p hp => Or.inl (hn p hp)))).sub continuousOn_const).sub continuousOn_const)
  have he : EqOn (partialU D f) (fun p => |p.1|⁻¹ * f p *
      ((f p - 1) * |p.1| ^ (2 - regionAlpha (c ^ 2)) - c ^ 2 - regionAlpha (c ^ 2))) (interior D) := by
    intro p hp
    have hpD : p ∈ D := interior_subset hp
    have hnhds : D ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp hp
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hright : (p.1+r/2,p.2) ∈ D := by
      apply hball
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq]
      simp only [add_sub_cancel_left,dist_self,abs_of_pos (half_pos hr),max_eq_left (half_pos hr).le]
      linarith
    have hps : p.1 < curveU |Λ| (c ^ 2) p.2 := by
      have h := (paperCurve_le_iff hΛ hright.1.2 hright.2.2).1 hright.2.1
      linarith
    have hd := xiA_ode hL hc hc1 hpD.2.2
      (a := p.1-1) (by linarith : p.1-1 ≤ curveU |Λ| (c ^ 2) p.2) p.1 ⟨by linarith,hps.le⟩
    have hdAt := hd.hasDerivAt (Icc_mem_nhds (by linarith) hps)
    have hfull := ((hf2.differentiableOn (by norm_num)) p hpD).hasFDerivWithinAt.hasFDerivAt hnhds
    have hline := hfull.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    have hline' : HasDerivAt (fun t => f (t,p.2)) (partialU D f p) p.1 := by
      simpa only [Function.comp_def,partialU,Prod.mk.eta,id_eq] using! hline
    exact hline'.unique hdAt
  exact he.of_subset_closure hpc hR interior_subset hcl

/-- The source approximate second unknown T=(theta² d_v r)_a,
defined by d_v log xi_a, arXiv v1 L.1413 and L.1378. -/
noncomputable def thetaA (a Λ c : ℝ) (p : ℝ × ℝ) : ℝ :=
  partialV (XiOde.regionII a (XiOde.paperCurve Λ c)) (fun p => Real.log (xiA |Λ| (c ^ 2) p)) p

/-- Graph node RII-GA (RII-MAIN-GAPS §3(ii), source L.1354):
the logarithmic chain rule for the constructed xi in both directions. -/
theorem xiA_logPartials {Λ c a : ℝ} (hΛ : Λ < 0) (hc : 0 < c ^ 2) (hc1 : c ^ 2 < 1)
    {p : ℝ × ℝ} (hp : p ∈ XiOde.regionII a (XiOde.paperCurve Λ c)) :
    partialU (XiOde.regionII a (XiOde.paperCurve Λ c))
      (fun p => Real.log (xiA |Λ| (c ^ 2) p)) p =
      (xiA |Λ| (c ^ 2) p)⁻¹ * partialU (XiOde.regionII a (XiOde.paperCurve Λ c)) (xiA |Λ| (c ^ 2)) p ∧
    partialV (XiOde.regionII a (XiOde.paperCurve Λ c))
      (fun p => Real.log (xiA |Λ| (c ^ 2) p)) p =
      (xiA |Λ| (c ^ 2) p)⁻¹ * partialV (XiOde.regionII a (XiOde.paperCurve Λ c)) (xiA |Λ| (c ^ 2)) p := by
  obtain ⟨hf,hpos⟩ := xiA_regular hΛ hc hc1 (a := a)
  have hD := (sourceRegionII_calculus a Λ c hΛ).1 p hp
  have hd := (((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiableOn (by norm_num)) p hp).hasFDerivWithinAt
  have hlog := hd.log (hpos p hp).ne'
  constructor
  · rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt hlog hD]
    rfl
  · rw [DoubleNull.partialV_eq_of_hasFDerivWithinAt hlog hD]
    rfl

/-- Graph node RII-GA (source L.1354–1357): a differentiable weight
of u alone has zero v partial, for the frozen within-domain calculus. -/
theorem partialV_fstWeight {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} {f : ℝ → ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) (hf : DifferentiableAt ℝ f p.1) :
    partialV D (fun q => f q.1) p = 0 := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ => f q.1)
      (deriv f p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hf.hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst
  rw [DoubleNull.partialV_eq_of_hasFDerivWithinAt hd.hasFDerivWithinAt hD]
  simp

/-- Graph node RII-GA (RII-MAIN-GAPS §3(ii), source L.1367):
the u logarithmic derivative of the constructed xi, written in a form
whose v derivative gives the approximate transport equation. -/
theorem xiA_logU {Λ c a : ℝ} (hΛ : Λ < 0) (hc : 0 < c ^ 2) (hc1 : c ^ 2 < 1)
    {p : ℝ × ℝ} (hp : p ∈ XiOde.regionII a (XiOde.paperCurve Λ c)) :
    partialU (XiOde.regionII a (XiOde.paperCurve Λ c))
      (fun p => Real.log (xiA |Λ| (c ^ 2) p)) p =
      |p.1| ^ (1 - regionAlpha (c ^ 2)) * xiA |Λ| (c ^ 2) p -
        (|p.1| ^ (1 - regionAlpha (c ^ 2)) + (c ^ 2 + regionAlpha (c ^ 2)) / |p.1|) := by
  rw [(xiA_logPartials hΛ hc hc1 hp).1,xiA_sourceOde hΛ hc hc1 p hp]
  have hx := (xiA_regular hΛ hc hc1).2 p hp
  have hX : |p.1| ≠ 0 := abs_ne_zero.mpr hp.1.2.ne
  have he : |p.1| ^ (1 - regionAlpha (c ^ 2)) = |p.1| ^ (2 - regionAlpha (c ^ 2)) / |p.1| := by
    convert Real.rpow_sub_one hX (2 - regionAlpha (c ^ 2)) using 1
    congr 1
    ring
  rw [he]
  field_simp [hx.ne',hX]
  ring

/-- Graph node RII-GA (RII-MAIN-GAPS §3(ii), arXiv v1 L.1416):
the constructed second unknown satisfies its source transport equation.
Schwarz is applied within the actual region and extended to its edges. -/
theorem thetaA_transport {Λ c a : ℝ} (hΛ : Λ < 0) (hc : 0 < c ^ 2) (hc1 : c ^ 2 < 1) :
    ∀ p ∈ XiOde.regionII a (XiOde.paperCurve Λ c),
      partialU (XiOde.regionII a (XiOde.paperCurve Λ c)) (thetaA a Λ c) p =
        Λ / 4 * p.1 * curveGamma |Λ| (regionAlpha (c ^ 2)) p.1 *
          partialV (XiOde.regionII a (XiOde.paperCurve Λ c)) (xiA |Λ| (c ^ 2)) p := by
  let D := XiOde.regionII a (XiOde.paperCurve Λ c)
  let f := xiA |Λ| (c ^ 2)
  let α := regionAlpha (c ^ 2)
  obtain ⟨hD,hcl⟩ := sourceRegionII_calculus a Λ c hΛ
  obtain ⟨hf,hpos⟩ := xiA_regular hΛ hc hc1 (a := a)
  have hlog : ContDiffOn ℝ 2 (fun p => Real.log (f p)) D :=
    (hf.log (fun p hp => (hpos p hp).ne')).of_le (by simp)
  have ha : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => |p.1|) D :=
    contDiffOn_fst.neg.congr (fun p hp => abs_of_neg hp.1.2)
  have hn : ∀ p ∈ D, |p.1| ≠ 0 := fun p hp => abs_ne_zero.mpr hp.1.2.ne
  have hA : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => |p.1| ^ (1 - α)) D := ha.rpow_const_of_ne hn
  have hB : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => |p.1| ^ (1 - α) + (c ^ 2 + α) / |p.1|) D :=
    hA.add (contDiffOn_const.div ha hn)
  have he : EqOn (partialU D (fun p => Real.log (f p)))
      (fun p => |p.1| ^ (1 - α) * f p - (|p.1| ^ (1 - α) + (c ^ 2 + α) / |p.1|)) D :=
    fun p hp => xiA_logU hΛ hc hc1 hp
  intro p hp
  have hdA := (hA.differentiableOn (by norm_num)) p hp
  have hdB := (hB.differentiableOn (by norm_num)) p hp
  have hdf := ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiableOn (by norm_num)) p hp
  have hAb : DifferentiableAt ℝ (fun x : ℝ => |x| ^ (1 - α)) p.1 :=
    (differentiableAt_abs hp.1.2.ne).rpow_const (Or.inl (hn p hp))
  have hBb : DifferentiableAt ℝ (fun x : ℝ => |x| ^ (1 - α) + (c ^ 2 + α) / |x|) p.1 :=
    hAb.add ((differentiableAt_const (c := c ^ 2 + α)).div (differentiableAt_abs hp.1.2.ne) (hn p hp))
  have hAv := partialV_fstWeight (hD p hp) hAb
  have hBv := partialV_fstWeight (hD p hp) hBb
  change partialU D (partialV D (fun p => Real.log (f p))) p = _
  rw [DoubleNull.partialU_partialV_comm hlog hD hp (hcl hp),DoubleNull.partialV_congr he hp]
  have hs := DoubleNull.partialV_sub (hD p hp) (hdA.mul hdf) hdB
  simp only [Pi.mul_apply] at hs
  rw [hs]
  change partialV D (fun q => |q.1| ^ (1 - α) * f q) p -
    partialV D (fun q => |q.1| ^ (1 - α) + (c ^ 2 + α) / |q.1|) p = _
  have hm := DoubleNull.partialV_mul (hD p hp) hdA hdf
  rw [hm,hAv,hBv]
  simp only [zero_mul,zero_add,sub_zero]
  have hcoef : |p.1| ^ (1 - α) = Λ / 4 * p.1 * curveGamma |Λ| α p.1 := by
    unfold curveGamma
    rw [show 1 - α = -α + 1 by ring,Real.rpow_add_one (hn p hp),
      abs_of_neg hΛ,abs_of_neg hp.1.2]
    field_simp [hΛ.ne]
  rw [hcoef]

/-- Graph node RII-GA (RII-MAIN-GAPS §3(ii), arXiv v1 L.1397):
the explicit xi has the prescribed value on the source matching curve. -/
theorem xiA_onPaperCurve {Λ c t : ℝ} (hΛ : Λ < 0) (hc : 0 < c ^ 2) (ht : t < 0) :
    xiA |Λ| (c ^ 2) (t,XiOde.paperCurve Λ c t) = 1 := by
  have hK : 0 < curveK |Λ| (c ^ 2) := curveK_pos (abs_pos.mpr hΛ.ne)
  have hv : XiOde.paperCurve Λ c t < 0 := XiOde.sourceCurve_neg hK ht
  have hi := (energyDomain_degenerate hK (show 0 < c ^ 2 + 2 by positivity) ht hv
    (show energyCurve (curveK |Λ| (c ^ 2)) (c ^ 2 + 2) t = XiOde.paperCurve Λ c t by rfl)).1
  have he : curveU |Λ| (c ^ 2) (XiOde.paperCurve Λ c t) = t := by
    simpa only [energyInverse,curveU,abs_of_neg hv] using hi
  have h := xiA_onCurve (abs_pos.mpr hΛ.ne) hc hv
  rwa [he] at h

/-- Graph node RII-GA (RII-MAIN-GAPS §3(ii), arXiv v1 L.1398):
differentiating the unit xi trace along C gives exactly the prescribed
second-unknown datum, with within-domain derivatives at the initial edge. -/
theorem thetaA_onCurve {Λ c a t : ℝ} (hΛ : Λ < 0) (hc : 0 < c ^ 2) (hc1 : c ^ 2 < 1)
    (ht : t ∈ Ico a 0) :
    thetaA a Λ c (t,XiOde.paperCurve Λ c t) =
      (c ^ 2 + regionAlpha (c ^ 2)) /
        (|t| * derivWithin (XiOde.paperCurve Λ c) (Iio 0) t) := by
  let D := XiOde.regionII a (XiOde.paperCurve Λ c)
  let f := xiA |Λ| (c ^ 2)
  let J := Ico a (0 : ℝ)
  let pc := XiOde.paperCurve Λ c
  let p := (t,pc t)
  have hK : 0 < curveK |Λ| (c ^ 2) := curveK_pos (abs_pos.mpr hΛ.ne)
  have hv : pc t < 0 := XiOde.sourceCurve_neg hK ht.2
  have hp : p ∈ D := ⟨ht,le_rfl,hv⟩
  have hf : ContDiffOn ℝ 1 f D := (xiA_regular hΛ hc hc1).1.of_le (by simp)
  have hpc : HasDerivAt pc (derivWithin pc (Iio 0) t) t :=
    (((XiOde.sourceCurve_C1 _ _).differentiableOn (by norm_num)) t ht.2).hasDerivWithinAt.hasDerivAt
      (Iio_mem_nhds ht.2)
  have hpcn : derivWithin pc (Iio 0) t ≠ 0 := by
    rw [derivWithin_of_isOpen isOpen_Iio ht.2]
    exact (XiOde.sourceCurve_deriv_pos hK ht.2).ne'
  have hmap : MapsTo (fun s => (s,pc s)) J D :=
    fun s hs => ⟨hs,le_rfl,XiOde.sourceCurve_neg hK hs.2⟩
  have hd := (((hf.differentiableOn (by norm_num)) p hp).hasFDerivWithinAt).comp_hasDerivWithinAt t
    ((hasDerivWithinAt_id t J).prodMk hpc.hasDerivWithinAt) hmap
  have hd' : HasDerivWithinAt (fun s => f (s,pc s))
      (partialU D f p + derivWithin pc (Iio 0) t * partialV D f p) J t := by
    simpa only [Function.comp_def,XiOde.differential_pair,one_mul,id_eq,p] using! hd
  have hd0 : HasDerivWithinAt (fun s => f (s,pc s)) 0 J t :=
    (hasDerivWithinAt_const t J (1 : ℝ)).congr_of_mem
      (fun s hs => xiA_onPaperCurve hΛ hc hs.2) ht
  have he : partialU D f p + derivWithin pc (Iio 0) t * partialV D f p = 0 :=
    (hd'.derivWithin (uniqueDiffOn_Ico a 0 t ht)).symm.trans
      (hd0.derivWithin (uniqueDiffOn_Ico a 0 t ht))
  have hx : f p = 1 := xiA_onPaperCurve hΛ hc ht.2
  have hU := xiA_sourceOde hΛ hc hc1 p hp
  have hθ : thetaA a Λ c p = partialV D f p := by
    dsimp only [thetaA]
    rw [(xiA_logPartials hΛ hc hc1 hp).2]
    change (f p)⁻¹ * partialV D f p = partialV D f p
    rw [hx,inv_one,one_mul]
  change thetaA a Λ c p = _
  rw [hθ]
  change partialU D f p = |t|⁻¹ * f p *
    ((f p - 1) * |t| ^ (2 - regionAlpha (c ^ 2)) - c ^ 2 - regionAlpha (c ^ 2)) at hU
  rw [hx] at hU
  simp only [sub_self,zero_mul,mul_one,zero_sub] at hU
  have hX : |t| ≠ 0 := abs_ne_zero.mpr ht.2.ne
  apply (eq_div_iff (mul_ne_zero hX hpcn)).2
  field_simp [hX] at hU
  linear_combination |t| * he - hU

/-- Graph node RII-GA (RII-MAIN-GAPS §3(ii), arXiv v1 L.1437):
the constructed second unknown is C¹ on the source domain, so it and
its u derivative have the regularity required by the approximate system. -/
theorem thetaA_regular {Λ c a : ℝ} (hΛ : Λ < 0) (hc : 0 < c ^ 2) (hc1 : c ^ 2 < 1) :
    ContDiffOn ℝ 1 (thetaA a Λ c) (XiOde.regionII a (XiOde.paperCurve Λ c)) := by
  obtain ⟨hf,hpos⟩ := xiA_regular hΛ hc hc1 (a := a)
  exact DoubleNull.contDiffOn_partialV (n := 1)
    ((hf.log (fun p hp => (hpos p hp).ne')).of_le (by simp))
    (sourceRegionII_calculus a Λ c hΛ).1

/-- Graph node RII-GA (RII-MAIN-GAPS §3(ii), arXiv v1 L.1416):
both equivalent forms of the approximate transport equation hold for
the explicitly constructed source unknowns. -/
theorem thetaA_transport_forms {Λ c a : ℝ} (hΛ : Λ < 0) (hc : 0 < c ^ 2) (hc1 : c ^ 2 < 1) :
    ∀ p ∈ XiOde.regionII a (XiOde.paperCurve Λ c),
      (partialU (XiOde.regionII a (XiOde.paperCurve Λ c)) (thetaA a Λ c) p =
        -(Λ / 2) * (-p.1 / 2) * gammaA |Λ| (c ^ 2) p * thetaA a Λ c p) ∧
      (partialU (XiOde.regionII a (XiOde.paperCurve Λ c)) (thetaA a Λ c) p =
        Λ / 4 * p.1 * curveGamma |Λ| (regionAlpha (c ^ 2)) p.1 *
          partialV (XiOde.regionII a (XiOde.paperCurve Λ c)) (xiA |Λ| (c ^ 2)) p) := by
  intro p hp
  have hd := thetaA_transport hΛ hc hc1 p hp
  refine ⟨?_,hd⟩
  have hξ := (xiA_regular hΛ hc hc1).2 p hp
  have hΓ : curveGamma |Λ| (regionAlpha (c ^ 2)) p.1 ≠ 0 := by
    dsimp [curveGamma]
    exact mul_ne_zero (div_ne_zero (by norm_num) (abs_ne_zero.mpr hΛ.ne))
      (Real.rpow_pos_of_pos (abs_pos.mpr hp.1.2.ne) _).ne'
  have hg : gammaA |Λ| (c ^ 2) p = xiA |Λ| (c ^ 2) p * curveGamma |Λ| (regionAlpha (c ^ 2)) p.1 := by
    dsimp [xiA]
    rw [div_mul_cancel₀ _ hΓ]
  have hθ : thetaA a Λ c p = (xiA |Λ| (c ^ 2) p)⁻¹ *
      partialV (XiOde.regionII a (XiOde.paperCurve Λ c)) (xiA |Λ| (c ^ 2)) p :=
    (xiA_logPartials hΛ hc hc1 hp).2
  rw [hd,hg,hθ]
  field_simp [hξ.ne']
  ring

end CriticalCollapse.Rii153
