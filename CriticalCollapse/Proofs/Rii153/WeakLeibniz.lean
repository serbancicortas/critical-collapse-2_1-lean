module

public import CriticalCollapse.Proofs.Rii153.XiUniqueness

@[expose] public section

namespace CriticalCollapse.Rii153

open Set MeasureTheory RiiX2

/-- Graph node RII-GA (RII-MAIN-GAPS §3(iii), arXiv v1 L.1419–1425):
the moving-lower-endpoint rule needs only continuity of T and T_u,
and the within-slice u derivative. The proof extends each horizontal
slice by the landed arctangent extension; it assumes no v derivative of T. -/
theorem weak_movingLower {Λ c a l b x v : ℝ} {T TU : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hal : a ≤ l) (hlb : l < b) (hb : b < 0)
    (hx : x ∈ Icc l b) (hv : v < 0) (hwidth : XiOde.paperCurve Λ c b < v)
    (hT : ContinuousOn T (XiOde.regionII a (XiOde.paperCurve Λ c)))
    (hTU : ContinuousOn TU (XiOde.regionII a (XiOde.paperCurve Λ c)))
    (hd : ∀ y < 0, ∀ t ∈ Icc a (curveU |Λ| (c ^ 2) y),
      HasDerivWithinAt (fun s => T (s,y)) (TU (t,y)) (Icc a (curveU |Λ| (c ^ 2) y)) t) :
    HasDerivWithinAt (fun s => ∫ y in XiOde.paperCurve Λ c s..v, T (s,y))
      ((∫ y in XiOde.paperCurve Λ c x..v, TU (x,y)) -
        derivWithin (XiOde.paperCurve Λ c) (Iio 0) x * T (x,XiOde.paperCurve Λ c x))
      (Icc l b) x := by
  let pc := XiOde.paperCurve Λ c
  let K := curveK |Λ| (c ^ 2)
  have hK : 0 < K := curveK_pos (abs_pos.mpr hΛ.ne)
  have hl : l < 0 := hlb.trans hb
  have hpc : MonotoneOn pc (Iio 0) := XiOde.sourceCurve_monotone hK
  have hpc0 : pc l < 0 := XiOde.sourceCurve_neg hK hl
  have hlv : pc l < v := (hpc hl hb hlb.le).trans_lt hwidth
  have hpcCont : Continuous pc :=
    continuous_const.mul ((Real.continuous_rpow_const (by positivity : 0 ≤ c ^ 2 + 2)).comp continuous_id.neg)
  let cv : ℝ → ℝ := fun y => max (pc l) (min y v)
  have hcv : Continuous cv := continuous_const.max (continuous_id.min continuous_const)
  have hcvI (y : ℝ) : cv y ∈ Icc (pc l) v := ⟨le_max_left _ _,max_le hlv.le (min_le_right _ _)⟩
  have hcv0 (y : ℝ) : cv y < 0 := (hcvI y).2.trans_lt hv
  have hcve (y : ℝ) (hy : y ∈ Icc (pc l) v) : cv y = y := by
    simp only [cv,min_eq_left hy.2,max_eq_right hy.1]
  let upper : ℝ → ℝ := fun y => min b (curveU |Λ| (c ^ 2) (cv y))
  have hcurve : Continuous (curveU |Λ| (c ^ 2)) :=
    (((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / (c ^ 2 + 2))).comp
      (continuous_abs.div_const K)).neg)
  have hupp : Continuous upper := continuous_const.min (hcurve.comp hcv)
  have hlupp (y : ℝ) : l ≤ upper y :=
    le_min hlb.le ((paperCurve_le_iff hΛ hl (hcv0 y)).1 (hcvI y).1)
  let cu : ℝ × ℝ → ℝ := fun p => max l (min p.1 (upper p.2))
  have hcu : Continuous cu := continuous_const.max (continuous_fst.min (hupp.comp continuous_snd))
  have hcuI (p : ℝ × ℝ) : cu p ∈ Icc l (upper p.2) :=
    ⟨le_max_left _ _,max_le (hlupp _) (min_le_right _ _)⟩
  let P : ℝ × ℝ → ℝ × ℝ := fun p => (cu p,cv p.2)
  have hP : Continuous P := hcu.prodMk (hcv.comp continuous_snd)
  have hPm : ∀ p, P p ∈ XiOde.regionII a pc := by
    intro p
    have hupi : upper p.2 ≤ curveU |Λ| (c ^ 2) (cv p.2) := min_le_right _ _
    have hupb : upper p.2 ≤ b := min_le_left _ _
    have hu0 : cu p < 0 := (hcuI p).2.trans_lt (hupb.trans_lt hb)
    exact ⟨⟨hal.trans (hcuI p).1,hu0⟩,
      (paperCurve_le_iff hΛ hu0 (hcv0 p.2)).2 ((hcuI p).2.trans hupi),hcv0 p.2⟩
  let E : ℝ × ℝ → ℝ := fun p => T (P p) + TU (P p) * Real.arctan (p.1-cu p)
  let EU : ℝ × ℝ → ℝ := fun p => TU (P p) * (1 / (1+(p.1-cu p)^2))
  have hTc : Continuous (fun p => T (P p)) := hT.comp_continuous hP hPm
  have hTUc : Continuous (fun p => TU (P p)) := hTU.comp_continuous hP hPm
  have hEc : Continuous E := hTc.add (hTUc.mul (Real.continuous_arctan.comp (continuous_fst.sub hcu)))
  have hEUc : Continuous EU := hTUc.mul (continuous_const.div
    (by fun_prop) (fun p => by positivity))
  have hEd : ∀ s y, HasDerivAt (fun s => E (s,y)) (EU (s,y)) s := by
    intro s y
    have hmaps : Icc l (upper y) ⊆ Icc a (curveU |Λ| (c ^ 2) (cv y)) :=
      Icc_subset_Icc hal (min_le_right _ _)
    exact Abel.hasDerivAt_arctanExt (hlupp y)
      (fun z hz => (hd (cv y) (hcv0 y) z (hmaps hz)).mono hmaps) s
  have heq : ∀ s ∈ Icc l b, ∀ y ∈ Icc (pc s) v, P (s,y) = (s,y) := by
    intro s hs y hy
    have hs0 : s < 0 := hs.2.trans_lt hb
    have hy0 : y < 0 := hy.2.trans_lt hv
    have hyl : pc l ≤ y := (hpc hl hs0 hs.1).trans hy.1
    have huC : s ≤ curveU |Λ| (c ^ 2) y := (paperCurve_le_iff hΛ hs0 hy0).1 hy.1
    have hcvy := hcve y ⟨hyl,hy.2⟩
    have hupper : s ≤ upper y := by dsimp [upper]; rw [hcvy]; exact le_min hs.2 huC
    have hcus : cu (s,y) = s := by simp only [cu,min_eq_left hupper,max_eq_right hs.1]
    exact Prod.ext hcus hcvy
  have hEeq : ∀ s ∈ Icc l b, ∀ y ∈ Icc (pc s) v, E (s,y) = T (s,y) := by
    intro s hs y hy
    have he := heq s hs y hy
    have hu := congrArg Prod.fst he
    simp only [P] at hu
    simp only [E,he,hu,sub_self,Real.arctan_zero,mul_zero,add_zero]
  have hEUeq : ∀ s ∈ Icc l b, ∀ y ∈ Icc (pc s) v, EU (s,y) = TU (s,y) := by
    intro s hs y hy
    have he := heq s hs y hy
    have hu := congrArg Prod.fst he
    simp only [P] at hu
    simp only [EU,he,hu,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,div_one,mul_one]
  have hxd : HasDerivAt pc (derivWithin pc (Iio 0) x) x :=
    (((XiOde.sourceCurve_C1 _ _).differentiableOn (by norm_num)) x (hx.2.trans_lt hb)).hasDerivWithinAt.hasDerivAt
      (Iio_mem_nhds (hx.2.trans_lt hb))
  have hi := SideS2.hasDerivAt_movingIntegral
    (F := fun s y => E (s,y)) (F' := fun s y => EU (s,y)) hEc hEUc hEd hxd (hasDerivAt_const x v)
  have hi' : HasDerivWithinAt (fun s => ∫ y in pc s..v, E (s,y))
      ((∫ y in pc x..v, TU (x,y)) - derivWithin pc (Iio 0) x * T (x,pc x)) (Icc l b) x := by
    have hwx : pc x ≤ v := (hpc (hx.2.trans_lt hb) hb hx.2).trans hwidth.le
    have hI : (∫ y in pc x..v, EU (x,y)) = ∫ y in pc x..v, TU (x,y) :=
      intervalIntegral.integral_congr (fun y hy => hEUeq x hx y (by simpa [uIcc_of_le hwx] using hy))
    simpa only [mul_zero,zero_mul,add_zero,sub_zero,hI,mul_comm,hEeq x hx (pc x) ⟨le_rfl,hwx⟩] using hi.hasDerivWithinAt
  apply hi'.congr_of_mem _ hx
  intro s hs
  have hws : pc s ≤ v := (hpc (hs.2.trans_lt hb) hb hs.2).trans hwidth.le
  exact intervalIntegral.integral_congr (fun y hy =>
    (hEeq s hs y (by change y ∈ uIcc (pc s) v at hy; rwa [uIcc_of_le hws] at hy)).symm)

end CriticalCollapse.Rii153
