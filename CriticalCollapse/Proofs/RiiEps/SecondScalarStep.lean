module

public import CriticalCollapse.Proofs.RiiEps.SecondScalarSource
public import CriticalCollapse.Proofs.RiiEps.SecondScalarKernel
public import CriticalCollapse.Proofs.RiiEps.SecondScalarMajorant

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory

private theorem second_sqrt_upper {r U C : ℝ} (hU : 0 < U) (hC : 1 ≤ C)
    (hr : r ≤ C*U) : Real.sqrt r ≤ C*U^((1/2) : ℝ) := by
  have hC0 : 0 ≤ C := by linarith
  have hs : Real.sqrt C ≤ C := by
    nlinarith [Real.sq_sqrt hC0,Real.sqrt_nonneg C]
  calc
    _ ≤ Real.sqrt (C*U) := Real.sqrt_le_sqrt hr
    _ = Real.sqrt C*U^((1/2) : ℝ) := by rw [Real.sqrt_mul hC0,Real.sqrt_eq_rpow U]
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hU.le _)

/-- Graph node STRIP2-G, G3 (STRIP2-CLOSE section 4.4): actual
outgoing scalar jets and primitive radius data bound the weighted second
scalar datum. The derivative expansion is proved by the landed calculus;
the radius correction and its seam value are estimated internally. -/
theorem second_scalar_weighted_datum {D : Set (ℝ × ℝ)}
    {Omega2 r phi : ℝ × ℝ → ℝ} {L U t a n C K : ℝ}
    (hsol : IsDoubleNullSolution 2 L D Omega2 r phi) {p : ℝ × ℝ} (hp : p ∈ D)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 ≤ a) (hn : 3 ≤ n) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hwidth : t^n ≤ K*U^((a+2)/2))
    (hrlo : U/4 ≤ r p) (hrhi : r p ≤ C*U)
    (hrv : |partialV D r p| ≤ C*(U^(a+2)+t^(2*n-1)))
    (hpv : |partialV D phi p| ≤ C*(U^(a+1)+t^(n-1)*U^(-(1/2) : ℝ)))
    (hsecond : |partialV D (partialV D phi) p| ≤ C*(U^(2*a+2)+t^(n-2)*U^(-(1/2) : ℝ))) :
    |partialV D (fun q => Real.sqrt (r q)*partialV D phi q) p| ≤
      C^2*(4+K^2)*(U^(2*a+5/2)+t^(n-2)) := by
  have hC0 : 0 ≤ C := by linarith
  have hr0 : 0 < r p := (by positivity : 0 < U/4).trans_le hrlo
  have hroot := RiiOwnerB.inverse_sqrt_radius_le hU hrlo
  have hsqrt := second_sqrt_upper hU hC hrhi
  have hprod1 : |partialV D r p/(2*Real.sqrt (r p))*partialV D phi p| ≤
      C^2*(3+K^2)*(U^(2*a+5/2)+t^(n-2)) := by
    rw [abs_mul,abs_div,abs_of_pos (by positivity : 0 < 2*Real.sqrt (r p)),div_eq_mul_one_div]
    have hh1 := mul_le_mul hrv hroot (by positivity : 0 ≤ 1/(2*Real.sqrt (r p)))
      (by positivity : 0 ≤ C*(U^(a+2)+t^(2*n-1)))
    have hh := mul_le_mul hh1 hpv (abs_nonneg _)
      (by positivity : 0 ≤ C*(U^(a+2)+t^(2*n-1))*U^(-(1/2) : ℝ))
    have hm := mul_le_mul_of_nonneg_left
      (second_scalar_boundary_product hU hU1 ht ht1 ha hn hK hwidth) (sq_nonneg C)
    have he : (C*(U^(a+2)+t^(2*n-1))*U^(-(1/2) : ℝ))*
        (C*(U^(a+1)+t^(n-1)*U^(-(1/2) : ℝ))) =
        C^2*((U^(a+2)+t^(2*n-1))*(U^(a+1)+t^(n-1)*U^(-(1/2) : ℝ))*U^(-(1/2) : ℝ)) := by ring
    rw [he] at hh
    exact hh.trans (by convert hm using 1 <;> ring)
  have hprod2 : |Real.sqrt (r p)*partialV D (partialV D phi) p| ≤
      C^2*(U^(2*a+5/2)+t^(n-2)) := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hh := mul_le_mul hsqrt hsecond (abs_nonneg _)
      (by positivity : 0 ≤ C*U^((1/2) : ℝ))
    apply hh.trans_eq
    have he1 : U^((1/2) : ℝ)*U^(2*a+2) = U^(2*a+5/2) := by
      rw [← Real.rpow_add hU]; congr 1; ring
    have he2 : U^((1/2) : ℝ)*U^(-(1/2) : ℝ) = 1 := by
      rw [← Real.rpow_add hU]; norm_num
    calc
      _ = C^2*(U^((1/2) : ℝ)*U^(2*a+2)+t^(n-2)*(U^((1/2) : ℝ)*U^(-(1/2) : ℝ))) := by ring
      _ = _ := by rw [he1,he2,mul_one]
  rw [RiiOwnerB.weightedSecond_scalar_expansion hsol hp hr0]
  exact (abs_add_le _ _).trans (by nlinarith only [hprod1,hprod2])

/-- Graph node STRIP2-G, G3 (STRIP2-CLOSE section 4.4): the full
second scalar estimate on actual solution fields, derived from first
scalar/geometric and G2 rows and the outgoing second scalar datum.
The mixed wave estimate, commuted transport, finite integrals, all
lower-endpoint terms, and zero seam are handled inside this theorem.
These explicit analytic rows are not full named graph predecessors. -/
theorem second_scalar_from_solution
    {T Umax W a n C K L : ℝ} {Omega2 r phi : ℝ × ℝ → ℝ}
    (hT : 0 < T) (hTU : T < Umax) (hUmax : Umax ≤ 1)
    (hW : 0 < W) (hW1 : W ≤ 1)
    (ha : 0 ≤ a) (hn : 3 ≤ n) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hwidth : W^n ≤ K*T^((a+2)/2))
    (hsol : IsDoubleNullSolution 3 L (strip (-Umax) (-T) (-W)) Omega2 r phi)
    (hrows : ∀ p ∈ strip (-Umax) (-T) (-W),
      |p.1|/4 ≤ r p ∧ r p ≤ C*|p.1| ∧
      |partialU (strip (-Umax) (-T) (-W)) r p| ≤ C ∧
      |partialV (strip (-Umax) (-T) (-W)) r p| ≤ C*(|p.1|^(a+2)+|p.2|^(2*n-1)) ∧
      |partialU (strip (-Umax) (-T) (-W)) phi p| ≤ C*|p.1|^(-(1 : ℝ)) ∧
      |partialV (strip (-Umax) (-T) (-W)) phi p| ≤ C*(|p.1|^(a+1)+|p.2|^(n-1)*|p.1|^(-(1/2) : ℝ)) ∧
      |partialV (strip (-Umax) (-T) (-W)) (partialV (strip (-Umax) (-T) (-W)) r) p| ≤
        C*(|p.1|^(2*a+3)+|p.1|^(a+2)*|p.2|^(n-1-n/(a+2))+|p.2|^(2*n-2)))
    (hDT : ∀ t ∈ Icc 0 W,
      |partialV (strip (-Umax) (-T) (-W)) (partialV (strip (-Umax) (-T) (-W)) phi) (-T,-t)| ≤
        C*(T^(2*a+2)+t^(n-2)*T^(-(1/2) : ℝ))) :
    ∀ p ∈ strip (-Umax) (-T) (-W),
      |partialV (strip (-Umax) (-T) (-W)) (partialV (strip (-Umax) (-T) (-W)) phi) p| ≤
        (2*(C^2*(7+2*K^2)+4*C^3*(12+2*K+K^2+K^3)))*
          (|p.1|^(2*a+2)+|p.2|^(n-2)*|p.1|^(-(1/2) : ℝ)) := by
  let D := strip (-Umax) (-T) (-W)
  have hC0 : 0 ≤ C := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hsol2 : IsDoubleNullSolution 2 L D Omega2 r phi :=
    ⟨by norm_num,hsol.2.1,hsol.2.2.1.of_le (by norm_num),
      hsol.2.2.2.1.of_le (by norm_num),hsol.2.2.2.2.1.of_le (by norm_num),
      hsol.2.2.2.2.2⟩
  have hrad (p : ℝ × ℝ) (hp : p ∈ D) : 0 < r p := by
    have hneg := hp.1.2.trans_lt (neg_neg_of_pos hT)
    have hpU : 0 < |p.1| := abs_pos.mpr hneg.ne
    exact (by positivity : 0 < |p.1|/4).trans_le (hrows p hp).1
  let F : ℝ × ℝ → ℝ := fun p =>
    -(partialV D r p^2*partialU D phi p)/(4*r p*Real.sqrt (r p))+
    partialV D (partialV D r) p*partialU D phi p/(2*Real.sqrt (r p))+
    partialV D r p*partialU D (partialV D phi) p/(2*Real.sqrt (r p))
  have hR := hsol.2.2.2.1.continuousOn
  have hRV := (DoubleNull.contDiffOn_partialV (n := 2)
    (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1).continuousOn
  have hRR := (DoubleNull.contDiffOn_partialV (n := 1)
    (DoubleNull.contDiffOn_partialV (n := 2) (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1) hsol.2.1).continuousOn
  have hPU := (DoubleNull.contDiffOn_partialU (n := 2) hsol.2.2.2.2.1 hsol.2.1).continuousOn
  have hMixed := (DoubleNull.contDiffOn_partialU (n := 1)
    (DoubleNull.contDiffOn_partialV (n := 2) hsol.2.2.2.2.1 hsol.2.1) hsol.2.1).continuousOn
  have hFc : ContinuousOn F D :=
    (((((hRV.pow 2).mul hPU).neg.div ((hR.const_mul 4).mul hR.sqrt)
      (fun p hp => mul_ne_zero (mul_ne_zero (by norm_num) (hrad p hp).ne')
        (Real.sqrt_pos.mpr (hrad p hp)).ne')).add
      ((hRR.mul hPU).div (hR.sqrt.const_mul 2)
        (fun p hp => by have := hrad p hp; positivity))).add
      ((hRV.mul hMixed).div (hR.sqrt.const_mul 2)
        (fun p hp => by have := hrad p hp; positivity)))
  intro p hp
  let U := |p.1|
  let t := |p.2|
  have hneg := hp.1.2.trans_lt (neg_neg_of_pos hT)
  have hU : 0 < U := abs_pos.mpr hneg.ne
  have hUI : U ∈ Icc T Umax := by
    dsimp [U]; rw [abs_of_neg hneg]
    exact ⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩
  have hU1 := hUI.2.trans hUmax
  have ht : t ∈ Icc 0 W := by
    dsimp [t]; rw [abs_of_nonpos hp.2.2]
    exact ⟨neg_nonneg.mpr hp.2.2,by linarith [hp.2.1]⟩
  have ht1 := ht.2.trans hW1
  have hflip : (-U,-t) = p := by
    dsimp [U,t]; rw [abs_of_neg hneg,abs_of_nonpos hp.2.2]; simp
  have hmap : ∀ s ∈ Icc T U, (-s,-t) ∈ D := by
    intro s hs
    exact ⟨⟨by linarith [hs.2,hUI.2],neg_le_neg hs.1⟩,
      ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩⟩
  have htwidth : t^n ≤ K*T^((a+2)/2) :=
    (Real.rpow_le_rpow ht.1 ht.2 (by linarith)).trans hwidth
  have htwidthU : t^n ≤ K*U^((a+2)/2) := htwidth.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hUI.1 (by linarith)) hK0)
  have hform := second_scalar_source_representation (by linarith : -Umax < -T)
    (neg_neg_of_pos hW) hsol hrad
    (show -U ∈ Icc (-Umax) (-T) from ⟨neg_le_neg hUI.2,neg_le_neg hUI.1⟩)
    (show -t ∈ Icc (-W) 0 from ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩)
  change partialV D (fun p => Real.sqrt (r p)*partialV D phi p) (-U,-t) =
    partialV D (fun p => Real.sqrt (r p)*partialV D phi p) (-T,-t)+
      ∫ s in (-U)..(-T), F (s,-t) at hform
  have he : (∫ s in (-U)..(-T), F (s,-t)) = ∫ s in T..U, F (-s,-t) := by
    simpa only [neg_neg] using (intervalIntegral.integral_comp_neg
      (fun s => F (s,-t)) (a := T) (b := U)).symm
  rw [he,hflip] at hform
  have hpow (q : ℝ) : ContinuousOn (fun s : ℝ => s^q) (Icc T U) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (hT.trans_le hs.1).ne')
  let J : ℝ → ℝ := fun s =>
    (s^(2*a+3)+s^(a+2)*t^(n-1-n/(a+2))+t^(2*n-2))*s^(-(3/2) : ℝ)+
    (s^(a+2)+t^(2*n-1))*(s^(a+1)+t^(n-1)*s^(-(1/2) : ℝ))*s^(-(3/2) : ℝ)+
    (s^(a+2)+t^(2*n-1))^2*s^(-(5/2) : ℝ)
  have hJ : ContinuousOn J (Icc T U) :=
    (((((hpow _).add ((hpow _).mul continuousOn_const)).add continuousOn_const).mul (hpow _)).add
      ((((hpow _).add continuousOn_const).mul
        ((hpow _).add (continuousOn_const.mul (hpow _)))).mul (hpow _))).add
      ((((hpow _).add continuousOn_const).pow 2).mul (hpow _))
  have hc := hFc.comp (continuous_id.neg.prodMk continuous_const).continuousOn hmap
  have hpoint : ∀ s ∈ Icc T U, |F (-s,-t)| ≤ 4*C^3*J s := by
    intro s hs
    have hs0 := hT.trans_le hs.1
    have hg := hrows (-s,-t) (hmap s hs)
    simp only [abs_neg,abs_of_pos hs0,abs_of_nonneg ht.1] at hg
    exact second_scalar_algebra_majorant hs0 hC (by positivity) (by positivity) (by positivity)
      hg.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2.2.2 hg.2.2.2.2.1 hg.2.2.2.2.2.1
      (by simpa only [neg_mul] using (hsol.2.2.2.2.2.2 _ (hmap s hs)).1)
  have hi := intervalIntegral.integral_mono_on (μ := volume) hUI.1
    (hc.abs.intervalIntegrable_of_Icc hUI.1)
    ((continuousOn_const.mul hJ).intervalIntegrable_of_Icc hUI.1) hpoint
  change (∫ s in T..U, |F (-s,-t)|) ≤ ∫ s in T..U, 4*C^3*J s at hi
  rw [intervalIntegral.integral_const_mul] at hi
  have hkernel := second_scalar_transport_kernel hT hUI.1 hU1 ht.1 ht1 ha hn hK htwidth
  have hib := hi.trans (mul_le_mul_of_nonneg_left hkernel (by positivity : 0 ≤ 4*C^3))
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun s => F (-s,-t)) hUI.1
  have hedge : (-T,-t) ∈ D := hmap T ⟨le_rfl,hUI.1⟩
  have hdata := hrows (-T,-t) hedge
  simp only [abs_neg,abs_of_pos hT,abs_of_nonneg ht.1] at hdata
  have hd := second_scalar_weighted_datum hsol2 hedge hT (hUI.1.trans hU1)
    ht.1 ht1 ha hn hC hK htwidth hdata.1 hdata.2.1 hdata.2.2.2.1
    hdata.2.2.2.2.2.1 (hDT t ht)
  have hdm : T^(2*a+5/2) ≤ U^(2*a+5/2) := Real.rpow_le_rpow hT.le hUI.1 (by linarith)
  have hd' := hd.trans (mul_le_mul_of_nonneg_left (add_le_add hdm le_rfl)
    (by positivity : 0 ≤ C^2*(4+K^2)))
  have hg := hrows p hp
  have hcor : |partialV D r p/(2*Real.sqrt (r p))*partialV D phi p| ≤
      C^2*(3+K^2)*(U^(2*a+5/2)+t^(n-2)) := by
    rw [abs_mul,abs_div,abs_of_pos (by have := hrad p hp; positivity : 0 < 2*Real.sqrt (r p)),
      div_eq_mul_one_div]
    have hh1 := mul_le_mul hg.2.2.2.1 (RiiOwnerB.inverse_sqrt_radius_le hU hg.1)
      (by have := hrad p hp; positivity : 0 ≤ 1/(2*Real.sqrt (r p))) (by positivity)
    have hh := mul_le_mul hh1 hg.2.2.2.2.2.1 (abs_nonneg _) (by positivity)
    have hm := mul_le_mul_of_nonneg_left
      (second_scalar_boundary_product hU hU1 ht.1 ht1 ha hn hK htwidthU) (sq_nonneg C)
    apply hh.trans
    convert hm using 1 <;> ring
  have heX := RiiOwnerB.weightedSecond_scalar_expansion hsol2 hp (hrad p hp)
  have htri := (abs_add_le _ _).trans (add_le_add hd' (habs.trans hib))
  rw [← hform] at htri
  have hsec : Real.sqrt (r p)*|partialV D (partialV D phi) p| ≤
      (C^2*(7+2*K^2)+4*C^3*(12+2*K+K^2+K^3))*(U^(2*a+5/2)+t^(n-2)) := by
    have hh := abs_sub (partialV D (fun q => Real.sqrt (r q)*partialV D phi q) p)
      (partialV D r p/(2*Real.sqrt (r p))*partialV D phi p)
    nth_rw 1 [heX] at hh
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at hh
    nlinarith only [hh,htri,hcor]
  have hinv : 1/Real.sqrt (r p) ≤ 2*U^(-(1/2) : ℝ) := by
    have hh := RiiOwnerB.inverse_sqrt_radius_le hU hg.1
    convert mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2) using 1 <;> ring
  have hfinal := mul_le_mul hsec hinv (by have := hrad p hp; positivity : 0 ≤ 1/Real.sqrt (r p))
    (by positivity : 0 ≤ (C^2*(7+2*K^2)+4*C^3*(12+2*K+K^2+K^3))*(U^(2*a+5/2)+t^(n-2)))
  have hcancel : (Real.sqrt (r p)*|partialV D (partialV D phi) p|)*(1/Real.sqrt (r p)) =
      |partialV D (partialV D phi) p| := by
    have hne : Real.sqrt (r p) ≠ 0 := (Real.sqrt_pos.mpr (hrad p hp)).ne'
    field_simp
  rw [hcancel] at hfinal
  apply hfinal.trans_eq
  have hepow : U^(2*a+5/2)*U^(-(1/2) : ℝ) = U^(2*a+2) := by
    rw [← Real.rpow_add hU]; congr 1; ring
  calc
    _ = (2*(C^2*(7+2*K^2)+4*C^3*(12+2*K+K^2+K^3)))*
      (U^(2*a+5/2)*U^(-(1/2) : ℝ)+t^(n-2)*U^(-(1/2) : ℝ)) := by ring
    _ = _ := by rw [hepow]

end CriticalCollapse.RiiEps
