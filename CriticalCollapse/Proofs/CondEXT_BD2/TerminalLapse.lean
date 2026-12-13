module

public import CriticalCollapse.Proofs.Rrx294.CoordinateDerivative
public import CriticalCollapse.Proofs.Elem.BN01
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory
open scoped Topology

/-- A positive Jacobian on the comparison interval gives a unique preimage
for each interior outgoing label even if the primitive has flat portions
elsewhere in the source interval. -/
theorem primitive_invFunOn_of_mem_Ioo
    {W : ℝ} {S : Set ℝ} {f : ℝ → ℝ}
    (hS : Icc 0 W ⊆ S) (hNonneg : ∀ z, 0 ≤ f z)
    (hCont : ContinuousOn f (Icc 0 W))
    (hPos : ∀ z ∈ Icc 0 W, 0 < f z) {v : ℝ} (hv : v ∈ Ioo 0 W) :
    let χ := fun y => ∫ z in (0 : ℝ)..y, f z
    Function.invFunOn χ S (χ v) = v := by
  intro χ
  have hW : 0 < W := hv.1.trans hv.2
  have hχd (z : ℝ) (hz : z ∈ Icc 0 W) : HasDerivWithinAt χ (f z) (Icc 0 W) z := by
    letI : Fact (z ∈ Icc 0 W) := ⟨hz⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hCont.mono (Icc_subset_Icc le_rfl hz.2)).intervalIntegrable_of_Icc hz.1)
      (hCont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc z) (hCont z hz)
  have hm : StrictMonoOn χ (Icc 0 W) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 W)
    · exact fun z hz => (hχd z hz).continuousWithinAt
    · intro z hz
      have hz' := interior_subset (s := Icc (0 : ℝ) W) hz
      rw [((hχd z hz').hasDerivAt (mem_interior_iff_mem_nhds.mp hz)).deriv]
      exact hPos z hz'
  have hv' : v ∈ Icc 0 W := ⟨hv.1.le, hv.2.le⟩
  have hvpos : 0 < χ v := by
    simpa [χ] using hm (show (0 : ℝ) ∈ Icc 0 W from ⟨le_rfl, hW.le⟩) hv' hv.1
  have hpre : χ (Function.invFunOn χ S (χ v)) = χ v :=
    Function.invFunOn_eq ⟨v, hS hv', rfl⟩
  generalize Function.invFunOn χ S (χ v) = y at hpre ⊢
  have hyInt : IntervalIntegrable f volume 0 y :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by
      change χ y ≠ 0
      rw [hpre]
      exact hvpos.ne')
  have hyPos : 0 < y := by
    by_contra! hy
    have hn : 0 ≤ ∫ z in y..(0 : ℝ), f z :=
      intervalIntegral.integral_nonneg_of_forall hy hNonneg
    rw [intervalIntegral.integral_symm] at hn
    change 0 ≤ -(χ y) at hn
    rw [hpre] at hn
    linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hy | hy
  · exact (hm ⟨hyPos.le, hy.le.trans hv.2.le⟩ hv' hy).ne hpre
  · let z := min y W
    have hvz : v < z := lt_min hy hv.2
    have hz : z ∈ Icc 0 W := ⟨hv.1.le.trans hvz.le, min_le_right _ _⟩
    have hzy : z ≤ y := min_le_left _ _
    have hz0 := hz.1
    have hzInt : IntervalIntegrable f volume 0 z :=
      (hCont.mono (Icc_subset_Icc le_rfl hz.2)).intervalIntegrable_of_Icc hz0
    have hzyInt : IntervalIntegrable f volume z y :=
      hyInt.mono_set (by
        rw [uIcc_of_le hzy, uIcc_of_le hyPos.le]
        exact Icc_subset_Icc hz0 le_rfl)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hzInt hzyInt
    have hcomp := intervalIntegral.integral_nonneg_of_forall (μ := volume) hzy hNonneg
    change χ z + _ = χ y at hadd
    rw [hpre] at hadd
    linarith only [hadd, hcomp, hm hv' hz hvz]

/-- The terminal log-lapse trace and the same-label D2 slope difference
bound the background slope by a contraction on the common interval. -/
theorem terminal_logSlope_of_contraction {W E : ℝ} {χ A AE f fE J : ℝ → ℝ}
    (hW : 0 < W) (hE : 0 ≤ E)
    (hMap : MapsTo χ (Icc 0 W) (Icc 0 W))
    (hχ : ∀ v ∈ Icc 0 W, HasDerivWithinAt χ (J v) (Icc 0 W) v)
    (hJ : ∀ v ∈ Icc 0 W, J v ∈ Icc (0 : ℝ) (1/2))
    (hA : ∀ v ∈ Icc 0 W, HasDerivWithinAt A (f v) (Icc 0 W) v)
    (hAE : ∀ v ∈ Icc 0 W, HasDerivWithinAt AE (fE v) (Icc 0 W) v)
    (hf : ContinuousOn f (Icc 0 W))
    {shift : ℝ} (hTrace : ∀ v ∈ Ioo 0 W, AE (χ v) = shift + A v)
    (hDiff : ∀ v ∈ Icc 0 W, |fE v - f v| ≤ E) :
    ∀ v ∈ Icc 0 W, |f v| ≤ E := by
  let L := Icc (0 : ℝ) W
  have hEq : EqOn (AE ∘ χ) (fun v => shift + A v) L := by
    apply (show EqOn (AE ∘ χ) (fun v => shift + A v) (Ioo 0 W) from hTrace).of_subset_closure
    · exact (show ContinuousOn AE L from fun v hv => (hAE v hv).continuousWithinAt).comp
        (fun v hv => (hχ v hv).continuousWithinAt) hMap
    · exact continuousOn_const.add (fun v hv => (hA v hv).continuousWithinAt)
    · exact Ioo_subset_Icc_self
    · rw [closure_Ioo hW.ne]
  have hSlope (v : ℝ) (hv : v ∈ L) : f v = fE (χ v) * J v := by
    have h1 := (hAE (χ v) (hMap hv)).comp v (hχ v hv) hMap
    have h2 := ((hasDerivWithinAt_const v L shift).add (hA v hv)).congr hEq (hEq hv)
    rw [zero_add] at h2
    exact ((show HasDerivWithinAt (AE ∘ χ) (f v) L v from h2).derivWithin
      (uniqueDiffOn_Icc hW v hv)).symm.trans (h1.derivWithin (uniqueDiffOn_Icc hW v hv))
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show L.Nonempty from ⟨0, le_rfl, hW.le⟩) hf.abs
  have hbound : |f m| ≤ E := by
    have ht : |fE (χ m)| ≤ E + |f m| := by
      calc
        |fE (χ m)| = |(fE (χ m) - f (χ m)) + f (χ m)| := by rw [sub_add_cancel]
        _ ≤ |fE (χ m) - f (χ m)| + |f (χ m)| := abs_add_le _ _
        _ ≤ E + |f m| := add_le_add (hDiff _ (hMap hm)) (hmax (hMap hm))
    have h1 := mul_le_mul ht (hJ m hm).2 (hJ m hm).1
      (add_nonneg hE (abs_nonneg _))
    have hm' : |f m| ≤ (E + |f m|) * (1/2) := by
      conv_lhs => rw [hSlope m hm, abs_mul, abs_of_nonneg (hJ m hm).1]
      exact h1
    linarith only [hm']
  exact fun v hv => (hmax hv).trans hbound

open Elem Rrx294

/-- The actual terminal chart has Jacobian at most one half on a sufficiently
small common interval. Only the lower Bondi gamma bound is used here. -/
theorem terminal_logSlope_of_tildeV
    {W ε q C E : ℝ} {old : Set ℝ} {γ A AE f fE : ℝ → ℝ}
    (hW : 0 < W) (hε : 0 < ε) (hε₄ : ε ≤ 1/4)
    (hq : 0 ≤ q) (hC : 0 < C)
    (hsmall : 2 * C * |uEps ε| ≤ 1)
    (hOld : Icc 0 W ⊆ old)
    (hγ : ContinuousOn γ (Icc 0 W))
    (hγlo : ∀ v ∈ Icc 0 W, C⁻¹ / |uEps ε|^2 ≤ γ v)
    (hE : 0 ≤ E)
    (hA : ∀ v ∈ Icc 0 W, HasDerivWithinAt A (f v) (Icc 0 W) v)
    (hAE : ∀ v ∈ Icc 0 W, HasDerivWithinAt AE (fE v) (Icc 0 W) v)
    (hf : ContinuousOn f (Icc 0 W))
    {shift : ℝ}
    (hTrace : let χ := tildeV ε q |uEps ε| γ
      ∀ w ∈ Icc 0 W, AE w = shift + A (Function.invFunOn χ old w))
    (hDiff : ∀ v ∈ Icc 0 W, |fE v - f v| ≤ E) :
    ∀ v ∈ Icc 0 W, |f v| ≤ E := by
  let x := |uEps ε|
  let s := ε * (2 - ε)
  let L := Icc (0 : ℝ) W
  let J : ℝ → ℝ := fun v => (2 * x^q / γ v)^s
  let χ := tildeV ε q x γ
  have hx : 0 < x := abs_pos.mpr (uEps_neg hε).ne
  have hs : 0 < s := mul_pos hε (by linarith)
  have hs2 : s ≤ 1/2 := by dsimp [s]; nlinarith [sq_nonneg ε]
  have hγpos (v : ℝ) (hv : v ∈ L) : 0 < γ v :=
    (div_pos (inv_pos.mpr hC) (sq_pos_of_pos hx)).trans_le (hγlo v hv)
  have hBase (v : ℝ) (hv : v ∈ L) : 0 < 2 * x^q / γ v := by
    exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hx _)) (hγpos v hv)
  have hJpos (v : ℝ) (hv : v ∈ L) : 0 < J v := Real.rpow_pos_of_pos (hBase v hv) _
  have hJnonneg (v : ℝ) : 0 ≤ J v := by
    dsimp only [J]
    by_cases hp : 0 ≤ 2 * x^q / γ v
    · exact Real.rpow_nonneg hp _
    · rw [Real.rpow_def_of_neg (lt_of_not_ge hp)]
      apply mul_nonneg (Real.exp_pos _).le
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · exact (neg_nonpos.mpr (by positivity : 0 ≤ Real.pi / 2)).trans
          (mul_nonneg hs.le Real.pi_pos.le)
      · simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using
          mul_le_mul_of_nonneg_right hs2 Real.pi_pos.le
  have hJcont : ContinuousOn J L := by
    apply (continuousOn_const.div hγ (fun v hv => (hγpos v hv).ne')).rpow_const
    intro v hv
    exact Or.inl (hBase v hv).ne'
  have hJupper (v : ℝ) (hv : v ∈ L) : J v ≤ 1/2 := by
    have hp : 2 * x^q / γ v ≤ x^(q+1) := by
      apply (div_le_iff₀ (hγpos v hv)).mpr
      calc
        2 * x^q ≤ x^(q+1) * (C⁻¹ / x^2) := by
          rw [Real.rpow_add hx, Real.rpow_one]
          have hsmall' : 2 * x ≤ C⁻¹ := by
            rw [← one_div]
            exact (le_div_iff₀ hC).2 (by
            calc
              2 * x * C = 2 * C * x := by ring
              _ ≤ 1 := hsmall)
          calc
            2 * x^q = (x^q / x) * (2 * x) := by field_simp
            _ ≤ (x^q / x) * C⁻¹ := mul_le_mul_of_nonneg_left hsmall' (by positivity)
            _ = _ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hγlo v hv) (Real.rpow_nonneg hx.le _)
    calc
      J v ≤ (x^(q+1))^s := Real.rpow_le_rpow (hBase v hv).le hp hs.le
      _ = (2 : ℝ) ^ (-((q+1)*(2-ε))) := by
        rw [← Real.rpow_mul hx.le, show x = |uEps ε| from rfl, bn01_abs_rpow]
        congr 1
        dsimp only [s]
        field_simp
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hh := mul_nonneg hq (show 0 ≤ 2-ε by linarith)
        nlinarith
      _ = 1/2 := by norm_num
  have hχd (z : ℝ) (hz : z ∈ L) : HasDerivWithinAt χ (J z) L z := by
    letI : Fact (z ∈ L) := ⟨hz⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hJcont.mono (Icc_subset_Icc le_rfl hz.2)).intervalIntegrable_of_Icc hz.1)
      (hJcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc z) (hJcont z hz)
  have hmap : MapsTo χ L L := by
    intro v hv
    have hInt := (hJcont.mono (Icc_subset_Icc le_rfl hv.2)).intervalIntegrable_of_Icc
      (μ := volume) hv.1
    change (∫ z in 0..v, J z) ∈ Icc 0 W
    refine ⟨intervalIntegral.integral_nonneg_of_forall hv.1 hJnonneg, ?_⟩
    calc
      _ ≤ ∫ _ in (0 : ℝ)..v, (1/2 : ℝ) :=
        intervalIntegral.integral_mono_on hv.1 hInt intervalIntegrable_const
          (fun z hz => hJupper z ⟨hz.1, hz.2.trans hv.2⟩)
      _ ≤ W := by
        rw [intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul]
        linarith only [hv.1, hv.2]
  refine terminal_logSlope_of_contraction hW hE hmap hχd
    (fun v hv => ⟨hJnonneg v, hJupper v hv⟩) hA hAE hf (shift := shift) ?_ hDiff
  intro v hv
  change AE (χ v) = shift + A v
  change (∀ w ∈ L, AE w = shift + A (Function.invFunOn χ old w)) at hTrace
  rw [hTrace (χ v) (hmap (Ioo_subset_Icc_self hv))]
  have hInv : Function.invFunOn χ old (χ v) = v :=
    primitive_invFunOn_of_mem_Ioo hOld hJnonneg hJcont hJpos hv
  rw [hInv]

end CriticalCollapse.Cond
