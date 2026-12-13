module

public import Mathlib
public import CriticalCollapse.Proofs.Chi.Profile
public import CriticalCollapse.Model.IsDevelopment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.BPIds2.Geometry

@[expose] public section

namespace CriticalCollapse
namespace BpTheta2

open Filter MeasureTheory

/-- Source GT-06: restriction to the initial outgoing cone turns
the within-domain partial `partialV` into the one-dimensional within-interval derivative. -/
theorem gt06_partialV_eq_derivWithin_trace {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {I : Set ℝ} {t : ℝ} (hI : UniqueDiffWithinAt ℝ I t)
    (hf : ContDiffOn ℝ 1 f D) (ht : t ∈ I)
    (hseg : ∀ s ∈ I, (0, s) ∈ D) :
    partialV D f (0, t) = derivWithin (fun s => f (0, s)) I t := by
  have hfa : HasFDerivWithinAt f (fderivWithin ℝ f D (0, t)) D (0, t) :=
    ((hf (0, t) (hseg t ht)).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have hpath : HasDerivWithinAt (fun s : ℝ => ((0, s) : ℝ × ℝ)) (0, 1) I t := by
    simpa using ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have hc := hfa.comp_hasDerivWithinAt t hpath hseg
  have heq' := hc.derivWithin hI
  have heq : derivWithin (fun s => f (0, s)) I t =
      fderivWithin ℝ f D (0, t) (0, 1) := by
    simpa [Function.comp_def] using heq'
  simpa [partialV] using heq.symm

/-- Graph node GT-06: the frozen development
contract directly supplies the forced radius and scalar data on the initial cone. -/
theorem gt06_coneRadiusAndScalar {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ rIn φd D Ω2 r φ) {p : ℝ × ℝ}
    (hp : p ∈ initialCone rIn) :
    r p = p.2 / 2 ∧ φ p = φd (p.2 / 2) := by
  exact h.2.2.2.2.2.2.2.2 p hp

/-- Graph node GT-06: the cone gauge forces the outgoing radius
derivative to be one half, interpreted as a derivative along the initial cone. -/
theorem gt06_coneRadiusDerivative {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ rIn φd D Ω2 r φ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (2 * rIn)) :
    partialV D r (0, t) = 1 / 2 := by
  have hpos : 0 < rIn := h.1
  have hcone : initialCone rIn ⊆ D := h.2.2.2.2.1
  have hseg : ∀ s ∈ Set.Icc 0 (2 * rIn), (0, s) ∈ D := by
    intro s hs
    exact hcone ⟨rfl, hs.1, hs.2⟩
  have hI : UniqueDiffWithinAt ℝ (Set.Icc 0 (2 * rIn)) t :=
    uniqueDiffOn_Icc (by linarith) t ht
  have hrad : ContDiffOn ℝ 1 r D := by
    have hsol := h.2.2.2.2.2.1
    exact hsol.2.2.2.1.of_le (by norm_num)
  have htrace := gt06_partialV_eq_derivWithin_trace hI hrad ht hseg
  have hdata : ∀ s ∈ Set.Icc 0 (2 * rIn), r (0, s) = s / 2 := by
    intro s hs
    exact (gt06_coneRadiusAndScalar h ⟨rfl, hs.1, hs.2⟩).1
  have hlin : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
    convert (hasDerivAt_id t).div_const 2 using 1; norm_num
  have hlinI : HasDerivWithinAt (fun s : ℝ => s / 2) (1 / 2)
      (Set.Icc 0 (2 * rIn)) t := hlin.hasDerivWithinAt
  have htraceI := hlinI.congr hdata (hdata t ht)
  rw [htrace]
  exact htraceI.derivWithin hI

/-- Graph node GT-06: the one-sided cone derivative is half the
closed-interval data derivative in area-radius parameter. -/
theorem gt06_coneScalarDerivative {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ rIn φd D Ω2 r φ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * rIn)) :
    partialV D φ (0, t) = derivWithin φd (Set.Icc 0 rIn) (t / 2) / 2 := by
  have hcone : initialCone rIn ⊆ D := h.2.2.2.2.1
  have hseg : ∀ s ∈ Set.Icc 0 (2 * rIn), (0, s) ∈ D := by
    intro s hs
    exact hcone ⟨rfl, hs.1, hs.2⟩
  have hsol := h.2.2.2.2.2.1
  rcases hsol with ⟨hk0, huniq, hΩ, hr, hφ, hΩpos, heq⟩
  have hk1 : (1 : ℕ) ≤ k := le_trans (by decide) hk0
  have hphi : ContDiffOn ℝ 1 φ D := hφ.of_le (by exact_mod_cast hk1)
  have hmap : ∀ s ∈ Set.Icc 0 rIn, (0, 2 * s) ∈ D := by
    intro s hs
    exact hcone ⟨rfl, by linarith [hs.1], by nlinarith [hs.2]⟩
  have hI : UniqueDiffWithinAt ℝ (Set.Icc 0 (2 * rIn)) t :=
    uniqueDiffOn_Icc (by linarith [h.1]) t ht
  have hID : UniqueDiffWithinAt ℝ (Set.Icc 0 rIn) (t / 2) := by
    apply uniqueDiffOn_Icc h.1
    constructor <;> nlinarith [ht.1, ht.2]
  have hfa : HasFDerivWithinAt φ (fderivWithin ℝ φ D (0, t)) D (0, t) :=
    (hphi (0, t) (hseg t ht)).differentiableWithinAt (by norm_num) |>.hasFDerivWithinAt
  have hpath : HasDerivWithinAt (fun s : ℝ => ((0, 2 * s) : ℝ × ℝ)) (0, 2)
      (Set.Icc 0 rIn) (t / 2) := by
    convert ((hasDerivAt_const (t / 2) (0 : ℝ)).prodMk
      ((hasDerivAt_id (t / 2)).mul_const 2)).hasDerivWithinAt using 1 <;> ext <;> simp [mul_comm]
  have hfa' : HasFDerivWithinAt φ (fderivWithin ℝ φ D (0, t)) D (0, 2 * (t / 2)) := by
    convert hfa using 1 <;> congr 1 <;> ring
  have hcomp := hfa'.comp_hasDerivWithinAt (t / 2) hpath hmap
  have htraceData : ∀ s ∈ Set.Icc 0 rIn, φ (0, 2 * s) = φd s := by
    intro s hs
    have hp : (0, 2 * s) ∈ initialCone rIn := by
      exact ⟨rfl, by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have heq' := (gt06_coneRadiusAndScalar h hp).2
    change φ (0, 2 * s) = φd ((2 * s) / 2) at heq'
    have hs' : (2 * s) / 2 = s := by ring
    simpa [hs'] using heq'
  have hdataAt := hcomp.congr
    (fun s hs => by simpa [Function.comp_def] using (htraceData s hs).symm)
    (by simpa [Function.comp_def] using
      (htraceData (t / 2) (by constructor <;> nlinarith [ht.1, ht.2, h.1])).symm)
  have hdataDeriv := hdataAt.derivWithin hID
  have hpartial : fderivWithin ℝ φ D (0, t) (0, 2) = 2 * partialV D φ (0, t) := by
    simpa [partialV] using
      (fderivWithin ℝ φ D (0, t)).map_smul (2 : ℝ) (0, 1)
  rw [hpartial] at hdataDeriv
  nlinarith [hdataDeriv]

/-- GT-06 Raychaudhuri reduction: the squared-lapse cone trace satisfies the scalar linear ODE
forced by the prescribed data. -/
theorem gt06_coneOmegaDerivative {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ rIn φd D Ω2 r φ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * rIn)) :
    derivWithin (fun s : ℝ => Ω2 (0, s)) (Set.Icc 0 (2 * rIn)) t =
      (t / 4) * (derivWithin φd (Set.Icc 0 rIn) (t / 2)) ^ 2 * Ω2 (0, t) := by
  let I : Set ℝ := Set.Icc 0 (2 * rIn)
  let y : ℝ → ℝ := fun s => Ω2 (0, s)
  let q : ℝ × ℝ → ℝ := fun p => (Ω2 p)⁻¹ * partialV D r p
  let qtrace : ℝ → ℝ := fun s => q (0, s)
  have hcone : initialCone rIn ⊆ D := h.2.2.2.2.1
  have hseg : ∀ s ∈ I, (0, s) ∈ D := by
    intro s hs
    exact hcone ⟨rfl, hs.1, by simpa [I] using hs.2⟩
  have hI : UniqueDiffWithinAt ℝ I t := by
    dsimp [I]
    exact uniqueDiffOn_Icc (by linarith [h.1]) t ht
  have hsol := h.2.2.2.2.2.1
  rcases hsol with ⟨hk0, huniq, hΩ, hr, hφ, hΩpos, heq⟩
  have hk : 2 ≤ k := hk0
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D :=
    hΩ.of_le (by have hk' := hk; norm_cast at hk' ⊢; omega)
  have hr2 : ContDiffOn ℝ 2 r D :=
    hr.of_le (by have hk' := hk; norm_cast at hk' ⊢; omega)
  have hΩinv : ContDiffOn ℝ 1 (fun p => (Ω2 p)⁻¹) D :=
    hΩ1.inv (fun p hp => ne_of_gt (hΩpos p hp))
  have hpr : ContDiffOn ℝ 1 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := 1) hr2 huniq
  have hq : ContDiffOn ℝ 1 q D := by
    exact hΩinv.mul hpr
  have hyTrace := gt06_partialV_eq_derivWithin_trace hI hΩ1 ht hseg
  have hqTrace := gt06_partialV_eq_derivWithin_trace hI (by simpa [q] using hq) ht hseg
  have hrad : ∀ s ∈ I, partialV D r (0, s) = 1 / 2 := by
    intro s hs
    exact gt06_coneRadiusDerivative h (by simpa [I] using hs)
  have hqEq : ∀ s ∈ I, qtrace s = (y s)⁻¹ * (1 / 2) := by
    intro s hs
    simp [qtrace, q, y, hrad s hs]
  have hyCD : ContDiffOn ℝ 1 y I := by
    dsimp [y, I]
    exact hΩ1.comp (contDiffOn_const.prodMk contDiffOn_id) hseg
  have hyDiff : DifferentiableWithinAt ℝ y I t :=
    (hyCD.differentiableOn (by norm_num) t ht)
  have hyNe : y t ≠ 0 := ne_of_gt (hΩpos (0, t) (hseg t ht))
  have hyInvDiff : DifferentiableWithinAt ℝ (fun s => (y s)⁻¹) I t := hyDiff.inv hyNe
  have hyInvDeriv : derivWithin (fun s => (y s)⁻¹) I t =
      -derivWithin y I t / y t ^ 2 := derivWithin_fun_inv' hyDiff hyNe
  have hprofAt := hyInvDiff.hasDerivWithinAt.mul_const (1 / 2)
  have hqAt := hprofAt.congr (fun s hs => hqEq s hs) (hqEq t ht)
  have hqDeriv : derivWithin qtrace I t =
      (-derivWithin y I t / y t ^ 2) * (1 / 2) := by
    have hh := hqAt.derivWithin hI
    rw [hyInvDeriv] at hh
    exact hh
  have htraceEq : derivWithin qtrace I t = partialV D q (0, t) := by
    simpa [qtrace] using hqTrace.symm
  have hphiPart : partialV D φ (0, t) = derivWithin φd (Set.Icc 0 rIn) (t / 2) / 2 :=
    gt06_coneScalarDerivative h ht
  rcases heq (0, t) (hseg t ht) with ⟨_, _, _, _, hrayV⟩
  have hRay := hrayV
  have hRadius : r (0, t) = t / 2 :=
    (gt06_coneRadiusAndScalar h ⟨rfl, ht.1, by simpa using ht.2⟩).1
  rw [← htraceEq, hqDeriv, hphiPart] at hRay
  have hΩp : Ω2 (0, t) ≠ 0 := hyNe
  dsimp [y] at hRay ⊢
  rw [hRadius] at hRay
  field_simp at hRay ⊢
  nlinarith [hRay]

/-- Graph node GT-06: integrating the cone lapse ODE from the
corner gives the exponential formula with the data derivative taken within its closed interval. -/
theorem gt06_coneOmegaFormula {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ rIn φd D Ω2 r φ) {v : ℝ}
    (hv : v ∈ Set.Icc 0 (2 * rIn)) :
    Ω2 (0, v) = Real.exp (∫ s in 0..(v / 2),
      s * (derivWithin φd (Set.Icc 0 rIn) s) ^ 2) := by
  by_cases hv0 : v = 0
  · subst v
    have hcone : initialCone rIn ⊆ D := h.2.2.2.2.1
    have hp : (0, 0) ∈ D := hcone ⟨rfl, le_rfl, by linarith [h.1]⟩
    have hgt04 := BPIds2.gt04_regularCentre_of_isDevelopment h
    have hfirst := BPIds2.gt04_centre_firstOrder hgt04 hp
    have hrad := gt06_coneRadiusDerivative h (show (0 : ℝ) ∈ Set.Icc 0 (2 * rIn) by
      constructor <;> simp [le_of_lt h.1])
    rw [hrad] at hfirst
    have hcorner : Ω2 (0, 0) = 1 := by nlinarith [hfirst.2.2.1]
    rw [hcorner]
    simp
  have hcone : initialCone rIn ⊆ D := h.2.2.2.2.1
  have hseg : ∀ s ∈ Set.Icc 0 (2 * rIn), (0, s) ∈ D := by
    intro s hs
    exact hcone ⟨rfl, hs.1, hs.2⟩
  have hsol := h.2.2.2.2.2.1
  rcases hsol with ⟨hk0, huniq, hΩ, hr, hφ, hΩpos, heq⟩
  have hφ1 : ContDiffOn ℝ 1 φ D := hφ.of_le (by exact_mod_cast (le_trans (by decide) hk0))
  have hmap : ∀ s ∈ Set.Icc 0 rIn, (0, 2 * s) ∈ D := by
    intro s hs
    exact hcone ⟨rfl, by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hdataEq : ∀ s ∈ Set.Icc 0 rIn, φ (0, 2 * s) = φd s := by
    intro s hs
    have hp : (0, 2 * s) ∈ initialCone rIn := ⟨rfl, by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have hh := (gt06_coneRadiusAndScalar h hp).2
    change φ (0, 2 * s) = φd ((2 * s) / 2) at hh
    simpa using hh
  have hφd : ContDiffOn ℝ 1 φd (Set.Icc 0 rIn) := by
    have htrace := hφ1.comp (by fun_prop) hmap
    exact htrace.congr fun s hs => (hdataEq s hs).symm
  let I : Set ℝ := Set.Icc 0 rIn
  let J : Set ℝ := Set.Icc 0 (2 * rIn)
  let d : ℝ → ℝ := derivWithin φd I
  let c : ℝ → ℝ := fun x => (x / 4) * (d (x / 2)) ^ 2
  let y : ℝ → ℝ := fun x => Ω2 (0, x)
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc h.1
  have hdcont : ContinuousOn d I := hφd.continuousOn_derivWithin hI (by norm_num)
  have hccont : ContinuousOn c J := by
    have hscale : ContinuousOn (fun x : ℝ => x / 4) J := continuousOn_id.div_const 4
    have hhalf : ContinuousOn (fun x : ℝ => x / 2) J := continuousOn_id.div_const 2
    have hhalfMap : ∀ x ∈ J, x / 2 ∈ I := by
      intro x hx
      dsimp [J, I] at hx ⊢
      constructor <;> nlinarith [hx.1, hx.2]
    have hderiv : ContinuousOn (fun x => d (x / 2)) J := hdcont.comp hhalf hhalfMap
    exact hscale.mul (hderiv.pow 2)
  have hcint : IntervalIntegrable c volume 0 v :=
    (hccont.mono (by
      intro x hx
      rw [Set.uIcc_of_le hv.1] at hx
      exact ⟨hx.1, le_trans hx.2 hv.2⟩)).intervalIntegrable
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (by linarith [h.1])
  have hyCD : ContDiffOn ℝ 1 y J := by
    dsimp [y, J]
    exact (hΩ.of_le (by exact_mod_cast (le_trans (by decide) hk0))).comp
      (contDiffOn_const.prodMk contDiffOn_id) hseg
  have hlogcont : ContinuousOn (fun x => Real.log (y x)) J :=
    Real.continuousOn_log.comp (hyCD.continuousOn) (by
      intro x hx
      exact ne_of_gt (hΩpos (0, x) (hseg x hx)))
  have hlogderiv : ∀ x ∈ Set.Ioo 0 v,
      HasDerivAt (fun z => Real.log (y z)) (c x) x := by
    intro x hx
    have hxJ : x ∈ J := ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) hv.2⟩
    have hyD := (hyCD x hxJ).differentiableWithinAt (by norm_num)
    have hyHas := hyD.hasDerivWithinAt
    have hODE := gt06_coneOmegaDerivative h hxJ
    have hyDeriv : derivWithin y J x = c x * y x := by
      simpa [y, c, d, I, J] using hODE
    have hlogWithin : HasDerivWithinAt (fun z => Real.log (y z)) (c x) J x := by
      have hyne : y x ≠ 0 := ne_of_gt (hΩpos (0, x) (hseg x hxJ))
      have hlog' := hyHas.log hyne
      rw [hyDeriv] at hlog'
      convert hlog' using 1; field_simp [hyne]
    have hxInterior : J ∈ nhds x := Icc_mem_nhds hx.1
      (lt_of_lt_of_le hx.2 hv.2)
    have hlogAt := hlogWithin.hasDerivAt hxInterior
    exact hlogAt
  have hlogInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (a := 0) (b := v) (f := fun x => Real.log (y x)) (f' := c)
    (le_of_lt (lt_of_le_of_ne hv.1 (Ne.symm hv0)))
    (hlogcont.mono (by
      intro x hx
      exact ⟨hx.1, le_trans hx.2 hv.2⟩)) (fun x hx => hlogderiv x hx) hcint
  have hcorner : y 0 = 1 := by
    have hcone0 : (0, 0) ∈ D := hcone ⟨rfl, le_rfl, by linarith [h.1]⟩
    have hgt04 := BPIds2.gt04_regularCentre_of_isDevelopment h
    have hfirst := BPIds2.gt04_centre_firstOrder hgt04 hcone0
    have hrad := gt06_coneRadiusDerivative h (show (0 : ℝ) ∈ J from by
      dsimp [J]
      constructor <;> simp [le_of_lt h.1])
    rw [hrad] at hfirst
    simpa [y] using (show Ω2 (0, 0) = 1 by nlinarith [hfirst.2.2.1])
  have hyPos : 0 < y v := hΩpos (0, v) (hseg v hv)
  have hchange : (∫ x in 0..v, c x) = ∫ s in 0..(v / 2), s * (d s) ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_mul_right (f := c) (a := 0) (b := v / 2)
      (c := 2) (by norm_num)
    have hvhalf : (v / 2) * 2 = v := by ring
    rw [show (0 : ℝ) * 2 = 0 by ring, hvhalf] at hcomp
    have hcomp' : (∫ x in 0..(v / 2), c (x * 2)) =
        (1 / 2) * (∫ x in 0..v, c x) := by simpa [smul_eq_mul] using hcomp
    calc
      (∫ x in 0..v, c x) = 2 * (∫ x in 0..(v / 2), c (x * 2)) := by
        rw [hcomp']
        ring
      _ = ∫ s in 0..(v / 2), s * (d s) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro s hs
        simp [c, d]
        ring
  have hlog : Real.log (y v) = ∫ s in 0..(v / 2), s * (d s) ^ 2 := by
    rw [hchange] at hlogInt
    simpa [hcorner] using hlogInt.symm
  have hresult := congrArg Real.exp hlog
  simpa [y, d, I, Real.exp_log hyPos] using hresult


open Set

/-- BP-FAM: the positive-branch scalar datum,
using the landed integral profile with the source's fixed exponent five. -/
noncomputable def family (phiZero : ℝ → ℝ) (rhoStar lambda : ℝ) : ℝ → ℝ :=
  fun x => phiZero x + lambda * Chi.profile 5 rhoStar x

/-- Auxiliary for BP-theta: the full
closed-interval derivative on the upper interval includes the cutoff. -/
theorem profile_derivWithin_above {rhoStar rIn x : ℝ}
    (hs : 0 < rhoStar) (hr : rhoStar < rIn) (hx : x ∈ Icc rhoStar rIn) :
    derivWithin (Chi.profile 5 rhoStar) (Icc 0 rIn) x =
      (2 : ℝ) ^ 5 * (x - rhoStar) ^ 5 / Real.sqrt x := by
  have hd := (Chi.profile_contDiffOn_one (p := 5) (by norm_num) hs hr).differentiableOn
    (by norm_num) x (show x ∈ Icc 0 rIn from ⟨hs.le.trans hx.1, hx.2⟩)
  rw [← derivWithin_subset (Icc_subset_Icc hs.le le_rfl)
    (uniqueDiffOn_Icc hr x hx) hd]
  exact Chi.profile_derivWithin_upper hs hr hx

/-- Auxiliary for BP-theta: on the unchanged
inner data interval the full-interval derivative of the profile vanishes. -/
theorem profile_derivWithin_below {rhoStar rIn x : ℝ}
    (hs : 0 < rhoStar) (hr : rhoStar < rIn) (hx : x ∈ Icc 0 rhoStar) :
    derivWithin (Chi.profile 5 rhoStar) (Icc 0 rIn) x = 0 := by
  have hd := (Chi.profile_contDiffOn_one (p := 5) (by norm_num) hs hr).differentiableOn
    (by norm_num) x (show x ∈ Icc 0 rIn from ⟨hx.1, hx.2.trans hr.le⟩)
  rw [← derivWithin_subset (Icc_subset_Icc le_rfl hr.le)
    (uniqueDiffOn_Icc hs x hx) hd]
  have hz : EqOn (Chi.profile 5 rhoStar) (fun _ => (0 : ℝ)) (Icc 0 rhoStar) :=
    fun y hy => Chi.profile_eq_zero_of_le 5 hy.2
  rw [derivWithin_congr hz (hz hx)]
  simp

/-- Auxiliary for BP-theta: the derivative
of BP-FAM is the sum of the background and perturbation derivatives. -/
theorem family_derivWithin {phiZero : ℝ → ℝ} {rhoStar rIn lambda x : ℝ}
    (hs : 0 < rhoStar) (hr : rhoStar < rIn)
    (hphi : ContDiffOn ℝ 3 phiZero (Icc 0 rIn)) (hx : x ∈ Icc 0 rIn) :
    derivWithin (family phiZero rhoStar lambda) (Icc 0 rIn) x =
      derivWithin phiZero (Icc 0 rIn) x +
        lambda * derivWithin (Chi.profile 5 rhoStar) (Icc 0 rIn) x := by
  have hd0 := (hphi.differentiableOn (by norm_num) x hx).hasDerivWithinAt
  have hdc := ((Chi.profile_contDiffOn_one (p := 5) (by norm_num) hs hr).differentiableOn
    (by norm_num) x hx).hasDerivWithinAt
  exact (hd0.add (hdc.const_mul lambda)).derivWithin
    (uniqueDiffOn_Icc (hs.trans hr) x hx)

/-- Graph node BP-theta: the theta shift
holds on the entire closed exterior interval, including both endpoints. -/
theorem bpTheta_closedExterior {phiZero : ℝ → ℝ} {rhoStar rIn lambda x : ℝ}
    (hs : 0 < rhoStar) (hr : rhoStar < rIn)
    (hphi : ContDiffOn ℝ 3 phiZero (Icc 0 rIn)) (hx : x ∈ Icc rhoStar rIn) :
    Real.sqrt x * derivWithin (family phiZero rhoStar lambda) (Icc 0 rIn) x =
      Real.sqrt x * derivWithin phiZero (Icc 0 rIn) x +
        lambda * (2 * (x - rhoStar)) ^ 5 := by
  rw [family_derivWithin hs hr hphi ⟨hs.le.trans hx.1, hx.2⟩,
    profile_derivWithin_above hs hr hx]
  have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 (hs.trans_le hx.1)).ne'
  field_simp

/-- Auxiliary for BP-theta: equality of the
forced cone lapses follows from equality of the inner data derivatives. -/
theorem bpTheta_innerOmega {phiZero : ℝ → ℝ} {rhoStar rIn lambda v : ℝ}
    {D0 DL : Set (ℝ × ℝ)} {O0 OL r0 rL phi0 phiL : ℝ × ℝ → ℝ} {Λ : ℝ}
    (hs : 0 < rhoStar) (hr : rhoStar < rIn)
    (hphi : ContDiffOn ℝ 3 phiZero (Icc 0 rIn))
    (h0 : IsDevelopment 3 Λ rIn phiZero D0 O0 r0 phi0)
    (hL : IsDevelopment 3 Λ rIn (family phiZero rhoStar lambda) DL OL rL phiL)
    (hv : v ∈ Icc 0 (2 * rhoStar)) : OL (0, v) = O0 (0, v) := by
  have hvFull : v ∈ Icc 0 (2 * rIn) := ⟨hv.1, by linarith [hv.2]⟩
  rw [gt06_coneOmegaFormula hL hvFull, gt06_coneOmegaFormula h0 hvFull]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by linarith [hv.1] : (0 : ℝ) ≤ v / 2)] at hx
  have hxs : x ∈ Icc 0 rhoStar := ⟨hx.1, by linarith [hx.2, hv.2]⟩
  dsimp only
  rw [family_derivWithin hs hr hphi ⟨hx.1, hxs.2.trans hr.le⟩,
    profile_derivWithin_below hs hr hxs]
  simp

/-- Graph node BP-theta: for BP-FAM
on classical developments, cone radii coincide; theta changes by lambda times
vbar^5 on the closed exterior; radius, scalar and lapse are unchanged on the
inner cone, so their perturbation is supported in r >= rhoStar. Lapses are
squared as in the frozen model; their positive square roots agree too. -/
theorem bpTheta {phiZero : ℝ → ℝ} {rhoStar rIn lambda Λ : ℝ}
    {D0 DL : Set (ℝ × ℝ)} {O0 OL r0 rL phi0 phiL : ℝ × ℝ → ℝ}
    (hs : 0 < rhoStar) (hr : rhoStar < rIn) (_hLambda : 0 ≤ lambda)
    (hphi : ContDiffOn ℝ 3 phiZero (Icc 0 rIn))
    (h0 : IsDevelopment 3 Λ rIn phiZero D0 O0 r0 phi0)
    (hL : IsDevelopment 3 Λ rIn (family phiZero rhoStar lambda) DL OL rL phiL) :
    (∀ v ∈ Icc 0 (2 * rIn), rL (0, v) = r0 (0, v)) ∧
    (∀ v ∈ Icc (2 * rhoStar) (2 * rIn),
      Real.sqrt (rL (0, v)) * partialV DL phiL (0, v) / partialV DL rL (0, v) =
        Real.sqrt (r0 (0, v)) * partialV D0 phi0 (0, v) / partialV D0 r0 (0, v) +
          lambda * (v - 2 * rhoStar) ^ 5) ∧
    (∀ v ∈ Icc 0 (2 * rhoStar),
      rL (0, v) = r0 (0, v) ∧ phiL (0, v) = phi0 (0, v) ∧
        OL (0, v) = O0 (0, v) ∧ Real.sqrt (OL (0, v)) = Real.sqrt (O0 (0, v))) ∧
    (∀ v ∈ Icc 0 (2 * rIn),
      (rL (0, v) ≠ r0 (0, v) ∨ phiL (0, v) ≠ phi0 (0, v) ∨ OL (0, v) ≠ O0 (0, v)) →
        rhoStar ≤ r0 (0, v)) := by
  have hrad : ∀ v ∈ Icc 0 (2 * rIn), rL (0, v) = r0 (0, v) := by
    intro v hv
    exact (gt06_coneRadiusAndScalar hL (p := (0, v)) ⟨rfl, hv.1, hv.2⟩).1.trans
      (gt06_coneRadiusAndScalar h0 (p := (0, v)) ⟨rfl, hv.1, hv.2⟩).1.symm
  have hinner : ∀ v ∈ Icc 0 (2 * rhoStar),
      rL (0, v) = r0 (0, v) ∧ phiL (0, v) = phi0 (0, v) ∧ OL (0, v) = O0 (0, v) := by
    intro v hv
    have hvFull : v ∈ Icc 0 (2 * rIn) := ⟨hv.1, by linarith [hv.2]⟩
    refine ⟨hrad v hvFull, ?_, bpTheta_innerOmega hs hr hphi h0 hL hv⟩
    rw [(gt06_coneRadiusAndScalar hL (p := (0, v)) ⟨rfl, hvFull.1, hvFull.2⟩).2,
      (gt06_coneRadiusAndScalar h0 (p := (0, v)) ⟨rfl, hvFull.1, hvFull.2⟩).2]
    simp [family, Chi.profile_eq_zero_of_le 5 (show v / 2 ≤ rhoStar by linarith [hv.2])]
  refine ⟨hrad, ?_, ?_, ?_⟩
  · intro v hv
    have hvFull : v ∈ Icc 0 (2 * rIn) := ⟨by linarith [hv.1], hv.2⟩
    rw [(gt06_coneRadiusAndScalar hL (p := (0, v)) ⟨rfl, hvFull.1, hvFull.2⟩).1,
      (gt06_coneRadiusAndScalar h0 (p := (0, v)) ⟨rfl, hvFull.1, hvFull.2⟩).1,
      gt06_coneScalarDerivative hL hvFull, gt06_coneScalarDerivative h0 hvFull,
      gt06_coneRadiusDerivative hL hvFull, gt06_coneRadiusDerivative h0 hvFull]
    have hshift := bpTheta_closedExterior (lambda := lambda) hs hr hphi
      (show v / 2 ∈ Icc rhoStar rIn from ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    convert hshift using 1 <;> ring
  · intro v hv
    obtain ⟨h1, h2, h3⟩ := hinner v hv
    exact ⟨h1, h2, h3, congrArg Real.sqrt h3⟩
  · intro v hv hdiff
    rw [(gt06_coneRadiusAndScalar h0 (p := (0, v)) ⟨rfl, hv.1, hv.2⟩).1]
    by_contra hnot
    have hsmall : v ∈ Icc 0 (2 * rhoStar) := ⟨hv.1, by linarith⟩
    obtain ⟨h1, h2, h3⟩ := hinner v hsmall
    exact hdiff.elim (fun h => h h1) (fun h => h.elim (fun h => h h2) (fun h => h h3))


/-- BP-theta: the initial-cone data consist
of radius, scalar, theta, and squared lapse. This unfrozen carrier imposes no
existence premise for a spacetime development. -/
structure ConeData where
  radius : ℝ → ℝ
  scalar : ℝ → ℝ
  theta : ℝ → ℝ
  omegaSquared : ℝ → ℝ

/-- BP-theta (GT-06 amended by): in the model cone gauge the radius is v/2, the scalar
is phi_d(v/2), theta is sqrt(rho) times the within-data derivative, and Ray v
with the centre normalization forces the displayed exponential squared lapse.
Only v in [0,2 rIn] is used. The formula's realization in the frozen model
is proved by coneData_matches_development below. -/
noncomputable def coneData (rIn : ℝ) (phiDatum : ℝ → ℝ) : ConeData where
  radius := fun v => v / 2
  scalar := fun v => phiDatum (v / 2)
  theta := fun v => Real.sqrt (v / 2) * derivWithin phiDatum (Icc 0 rIn) (v / 2)
  omegaSquared := fun v => Real.exp (∫ s in 0..(v / 2),
    s * (derivWithin phiDatum (Icc 0 rIn) s) ^ 2)

/-- Graph node BP-theta: the BP-FAM
cone datum has unchanged radius, the exact closed-exterior theta shift,
unchanged inner radius/scalar/lapse, and support in r >= rhoStar. This statement
uses only the node's data hypotheses and does not assume development existence. -/
theorem bpTheta_coneData {phiZero : ℝ → ℝ} {rhoStar rIn lambda : ℝ}
    (hs : 0 < rhoStar) (hr : rhoStar < rIn) (_hLambda : 0 ≤ lambda)
    (hphi : ContDiffOn ℝ 3 phiZero (Icc 0 rIn)) :
    let base := coneData rIn phiZero
    let pert := coneData rIn (family phiZero rhoStar lambda)
    (∀ v ∈ Icc 0 (2 * rIn), pert.radius v = base.radius v) ∧
    (∀ v ∈ Icc (2 * rhoStar) (2 * rIn),
      pert.theta v = base.theta v + lambda * (v - 2 * rhoStar) ^ 5) ∧
    (∀ v ∈ Icc 0 (2 * rhoStar), pert.radius v = base.radius v ∧
      pert.scalar v = base.scalar v ∧ pert.omegaSquared v = base.omegaSquared v ∧
      Real.sqrt (pert.omegaSquared v) = Real.sqrt (base.omegaSquared v)) ∧
    (∀ v ∈ Icc 0 (2 * rIn),
      (pert.radius v ≠ base.radius v ∨ pert.scalar v ≠ base.scalar v ∨
        pert.omegaSquared v ≠ base.omegaSquared v) → rhoStar ≤ base.radius v) := by
  dsimp only
  have hinner : ∀ v ∈ Icc 0 (2 * rhoStar),
      (coneData rIn (family phiZero rhoStar lambda)).scalar v = (coneData rIn phiZero).scalar v ∧
      (coneData rIn (family phiZero rhoStar lambda)).omegaSquared v =
        (coneData rIn phiZero).omegaSquared v := by
    intro v hv
    constructor
    · change family phiZero rhoStar lambda (v / 2) = phiZero (v / 2)
      simp [family, Chi.profile_eq_zero_of_le 5 (show v / 2 ≤ rhoStar by linarith [hv.2])]
    · change Real.exp _ = Real.exp _
      congr 1
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by linarith [hv.1] : (0 : ℝ) ≤ v / 2)] at hx
      have hxs : x ∈ Icc 0 rhoStar := ⟨hx.1, by linarith [hx.2, hv.2]⟩
      dsimp only
      rw [family_derivWithin hs hr hphi ⟨hx.1, hxs.2.trans hr.le⟩,
        profile_derivWithin_below hs hr hxs]
      simp
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro v hv
    change Real.sqrt (v / 2) * derivWithin (family phiZero rhoStar lambda) (Icc 0 rIn) (v / 2) = _
    have hshift := bpTheta_closedExterior (lambda := lambda) hs hr hphi
      (show v / 2 ∈ Icc rhoStar rIn from ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    convert hshift using 1 <;> dsimp only [coneData] <;> ring
  · intro v hv
    exact ⟨rfl, (hinner v hv).1, (hinner v hv).2, congrArg Real.sqrt (hinner v hv).2⟩
  · intro v hv hdiff
    change rhoStar ≤ v / 2
    by_contra hnot
    have hvInner : v ∈ Icc 0 (2 * rhoStar) := ⟨hv.1, by linarith⟩
    exact hdiff.elim (fun h => h rfl)
      (fun h => h.elim (fun h => h (hinner v hvInner).1) (fun h => h (hinner v hvInner).2))

/-- Auxiliary for BP-theta: the minimal
cone-data carrier agrees with the traces and within-domain derivatives of
every frozen-model development, including the forced squared lapse. -/
theorem coneData_matches_development {k : ℕ} {Λ rIn : ℝ} {phiDatum : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ rIn phiDatum D O r phi)
    {v : ℝ} (hv : v ∈ Icc 0 (2 * rIn)) :
    r (0, v) = (coneData rIn phiDatum).radius v ∧
    phi (0, v) = (coneData rIn phiDatum).scalar v ∧
    O (0, v) = (coneData rIn phiDatum).omegaSquared v ∧
    Real.sqrt (r (0, v)) * partialV D phi (0, v) / partialV D r (0, v) =
      (coneData rIn phiDatum).theta v := by
  have hcone := gt06_coneRadiusAndScalar h (p := (0, v)) ⟨rfl, hv.1, hv.2⟩
  refine ⟨hcone.1, hcone.2, gt06_coneOmegaFormula h hv, ?_⟩
  rw [hcone.1, gt06_coneScalarDerivative h hv, gt06_coneRadiusDerivative h hv]
  dsimp only [coneData]
  ring

end BpTheta2
end CriticalCollapse
