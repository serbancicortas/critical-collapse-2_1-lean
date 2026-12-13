module

public import CriticalCollapse.Proofs.Elem.DataMass
public import CriticalCollapse.Proofs.Gt06b.GT06
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
namespace CriticalCollapse.Mgapp295
open Set MeasureTheory

/-- Graph node MG-APP-DATA#gauge-lapse, model lapse regularity
: C3 data give a C3 forced model squared lapse
on the closed radius interval, with its precise logarithmic derivative. -/
theorem mgAppData_modelLapse {R : ℝ} {d : ℝ → ℝ} (hR : 0 < R)
    (hd : ContDiffOn ℝ 3 d (Icc 0 R)) :
    ContDiffOn ℝ 3 (Elem.dataOmega2 R d) (Icc 0 R) ∧
    Elem.dataOmega2 R d 0 = 1 ∧
    ∀ x ∈ Icc 0 R,
      HasDerivWithinAt (fun y => Real.log (Elem.dataOmega2 R d y))
        (x * (derivWithin d (Icc 0 R) x)^2) (Icc 0 R) x := by
  let I := Icc 0 R
  let q := fun s => s * (derivWithin d I s)^2
  let Q := fun x => ∫ s in (0 : ℝ)..x, q s
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hR
  have hq : ContDiffOn ℝ 2 q I :=
    contDiffOn_id.mul ((hd.derivWithin hI (by norm_num)).pow 2)
  have hQ : ∀ x ∈ I, HasDerivWithinAt Q (q x) I x := by
    intro x hx
    let : Fact (x ∈ I) := ⟨hx⟩
    have hi : IntervalIntegrable q volume 0 x :=
      (hq.continuousOn.mono (by
        intro y hy
        rw [uIcc_of_le hx.1] at hy
        exact ⟨hy.1,hy.2.trans hx.2⟩)).intervalIntegrable
    have hm := hq.continuousOn.stronglyMeasurableAtFilter_nhdsWithin
      (μ := volume) measurableSet_Icc x
    exact intervalIntegral.integral_hasDerivWithinAt_right hi
      (s := I) (t := I) hm (hq.continuousOn x hx)
  have hQc : ContDiffOn ℝ 3 Q I := by
    apply (contDiffOn_succ_iff_derivWithin (n := 2) hI).2
    refine ⟨fun x hx => (hQ x hx).differentiableWithinAt,?_,?_⟩
    · intro h; cases h
    · exact hq.congr (fun x hx => (hQ x hx).derivWithin (hI x hx))
  refine ⟨hQc.exp,by simp [Elem.dataOmega2],?_⟩
  simpa only [Elem.dataOmega2,Real.log_exp] using hQ

/-- Graph node MG-APP-DATA#gauge-lapse, covariance and uniqueness
: in any positive C4 outgoing radius chart,
the normalized Raychaudhuri prescription equals the Jacobian times
the forced model lapse. This proves identification and C3 regularity
without a global smoothness premise or a prescribed-lapse formula. -/
theorem mgAppData_lapseIdentification {a b : ℝ} (hab : a < b)
    {f p d L : ℝ → ℝ} (ε : ℝ)
    (hf : ContDiffOn ℝ 4 f (Icc a b))
    (_hp : ContDiffOn ℝ 3 p (Icc a b))
    (hfa : f a = 0) (hf' : ∀ x ∈ Icc a b, 0 < derivWithin f (Icc a b) x)
    (hR : 0 < f b)
    (himage : f '' Icc a b = Icc 0 (f b))
    (hd : ContDiffOn ℝ 3 d (Icc 0 (f b)))
    (htrace : ∀ x ∈ Icc a b, d (f x) = (1-ε)*p x)
    (hL : ∀ x ∈ Icc a b, 0 < L x)
    (hLa : L a = 2 * derivWithin f (Icc a b) a)
    (hRay : ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun y => Real.log (L y))
        ((derivWithin (derivWithin f (Icc a b)) (Icc a b) x +
          f x * ((1-ε)*derivWithin p (Icc a b) x)^2) /
          derivWithin f (Icc a b) x) (Icc a b) x) :
    (∀ x ∈ Icc a b,
      L x = 2 * derivWithin f (Icc a b) x * Elem.dataOmega2 (f b) d (f x)) ∧
    ContDiffOn ℝ 3 L (Icc a b) := by
  let I := Icc a b
  let J := Icc 0 (f b)
  let F := fun x => 2 * derivWithin f I x * Elem.dataOmega2 (f b) d (f x)
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hmap : MapsTo f I J := by
    intro x hx
    change f x ∈ Icc 0 (f b)
    rw [← himage]
    exact ⟨x,hx,rfl⟩
  have hfc : ContDiffOn ℝ 3 (derivWithin f I) I := hf.derivWithin hI (by norm_num)
  have hmodel := mgAppData_modelLapse hR hd
  have hFc : ContDiffOn ℝ 3 F I :=
    (contDiffOn_const.mul hfc).mul (hmodel.1.comp (hf.of_le (by norm_num)) hmap)
  have hFpos : ∀ x ∈ I, 0 < F x := by
    intro x hx
    exact mul_pos (mul_pos (by norm_num) (hf' x hx)) (Elem.dataOmega2_pos _ _ _)
  have hFa : F a = 2 * derivWithin f I a := by
    dsimp only [F]
    rw [hfa,hmodel.2.1,mul_one]
  have hchain : ∀ x ∈ I,
      derivWithin d J (f x) * derivWithin f I x = (1-ε)*derivWithin p I x := by
    intro x hx
    have hh := ((hd.differentiableOn (by norm_num) (f x) (hmap hx)).hasDerivWithinAt.comp x
      (hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt hmap)
    have he : ∀ y ∈ I, (d ∘ f) y = (1-ε)*p y := htrace
    have hder := (hh.congr (fun y hy => (he y hy).symm) (he x hx).symm).derivWithin (hI x hx)
    rw [derivWithin_const_mul_field] at hder
    exact hder.symm
  have hFd : ∀ x ∈ I,
      HasDerivWithinAt (fun y => Real.log (F y))
        ((derivWithin (derivWithin f I) I x +
          f x * ((1-ε)*derivWithin p I x)^2) / derivWithin f I x) I x := by
    intro x hx
    have h1 := (((hfc.differentiableOn (by norm_num) x hx).hasDerivWithinAt).const_mul 2).log
      (mul_pos (by norm_num) (hf' x hx)).ne'
    have h2 := (hmodel.2.2 (f x) (hmap hx)).comp x
      (hf.differentiableOn (by norm_num) x hx).hasDerivWithinAt hmap
    have he : ∀ y ∈ I, Real.log (F y) =
        Real.log (2 * derivWithin f I y) + Real.log (Elem.dataOmega2 (f b) d (f y)) := by
      intro y hy
      exact Real.log_mul (mul_pos (by norm_num) (hf' y hy)).ne'
        (Elem.dataOmega2_pos _ _ _).ne'
    convert (h1.add h2).congr (fun y hy => he y hy) (he x hx) using 1
    rw [← hchain x hx]
    dsimp only [I,J]
    field_simp [(hf' x hx).ne']
  have heq : ∀ x ∈ I, Real.log (L x) = Real.log (F x) := by
    apply eq_of_has_deriv_right_eq
    · intro x hx
      exact (hRay x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
    · intro x hx
      exact (hFd x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
    · exact fun x hx => (hRay x hx).continuousWithinAt
    · exact fun x hx => (hFd x hx).continuousWithinAt
    · rw [hLa,hFa]
  have hLF : ∀ x ∈ I, L x = F x := fun x hx =>
    Real.log_injOn_pos (hL x hx) (hFpos x hx) (heq x hx)
  exact ⟨hLF,hFc.congr hLF⟩

end CriticalCollapse.Mgapp295
