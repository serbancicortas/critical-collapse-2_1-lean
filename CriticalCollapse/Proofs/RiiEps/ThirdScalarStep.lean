module

public import CriticalCollapse.Proofs.RiiEps.ThirdScalarSourceBound
public import CriticalCollapse.Proofs.RiiEps.ThirdScalarTransport
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarPointwise

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory DoubleNull

/-- The weight for the square-root-radius multiple of the third outgoing
scalar jet in STRIP2-CLOSE §4.5. -/
noncomputable def thirdScalarNumerator (a n t U : ℝ) : ℝ :=
  U^(3*a+7/2)+t^(n-3)+U^(a+3/2)*t^(n-2-n/(a+2))

private theorem third_scalar_numerator_scale {a n t U : ℝ} (hU : 0 < U) :
    U^(-(1/2):ℝ)*thirdScalarNumerator a n t U =
      U^(3*a+3)+t^(n-3)*U^(-(1/2):ℝ)+t^(n-2-n/(a+2))*U^(a+1) := by
  dsimp only [thirdScalarNumerator]
  rw [mul_add,mul_add,← mul_assoc,← Real.rpow_add hU, ← Real.rpow_add hU]
  rw [show -(1/2:ℝ)+(3*a+7/2)=3*a+3 by ring,
    show -(1/2:ℝ)+(a+3/2)=a+1 by ring]
  ring

private theorem third_scalar_lower_jets {U t n K C r rv rvv pv pvv : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hn : 4 ≤ n) (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hr : U/4 ≤ r) :
    let a := (2*n-1)/(2*n)
    t^n ≤ K*U^((a+2)/2) →
    |rv| ≤ C*(U^(a+2)+t^(2*n-1)) →
    |rvv| ≤ C*(U^(2*a+3)+U^(a+2)*t^(n-1-n/(a+2))+t^(2*n-2)) →
    |pv| ≤ C*(U^(a+1)+t^(n-1)*U^(-(1/2):ℝ)) →
    |pvv| ≤ C*(U^(2*a+2)+t^(n-2)*U^(-(1/2):ℝ)) →
    |r^(-(1/2):ℝ)*rv*pvv+((1/2:ℝ)*r^(-(1/2):ℝ)*rvv-(1/4:ℝ)*r^(-(3/2):ℝ)*rv^2)*pv| ≤
      ((64+C)^4*(18*(1+K)^(6*n)*K^2))*thirdScalarNumerator a n t U := by
  intro a hw hrv hrvv hpv hpvv
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  let B := 64+C
  have hB : 1 ≤ B := by dsimp only [B]; linarith
  have scale {x y c : ℝ} (h : |x| ≤ c*y) (hy : 0 ≤ y) (hc : c ≤ B) :
      |x| ≤ B*y := h.trans (mul_le_mul_of_nonneg_right hc hy)
  have hBC : C ≤ B := by dsimp only [B]; linarith
  have hB64 : 64 ≤ B := by dsimp only [B]; linarith
  have H := RiiOwnerC.scalarThird_correction_polynomial hB
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (scale (strip_inverse_radius_power hU hr (by norm_num : -(1/2:ℝ) ≤ 0) (by norm_num)) (by positivity) hB64)
    (scale (strip_inverse_radius_power hU hr (by norm_num : -(3/2:ℝ) ≤ 0) (by norm_num)) (by positivity) hB64)
    (scale hrv (by positivity) hBC) (scale hrvv (by positivity) hBC)
    (scale hpv (by positivity) hBC) (scale hpvv (by positivity) hBC)
  refine H.trans ?_
  rw [mul_assoc ((64+C)^4)]
  exact mul_le_mul_of_nonneg_left (third_scalar_strip_correction_weights hU hU1 ht ht1 hn hK hw) (show 0 ≤ B^4 by dsimp only [B]; positivity)

private theorem third_scalar_kernel_continuous {T U a n t : ℝ} (hT : 0 < T) :
    ContinuousOn (thirdScalarStripKernel a n t) (Icc T U) := by
  have hp (e : ℝ) : ContinuousOn (fun s : ℝ => s^e) (Icc T U) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (hT.trans_le hs.1).ne')
  unfold thirdScalarStripKernel
  dsimp only
  fun_prop (disch := first | apply hp)

private theorem weighted_scalar_triangle {x y z P Q I W : ℝ}
    (hx : |x| ≤ (P+Q)*W) (hy : |y| ≤ I*W) (hz : |z| ≤ Q*W) :
    |x+y-z| ≤ (P+2*Q+I)*W := by
  exact ((abs_sub (x+y) z).trans (add_le_add (abs_add_le x y) le_rfl)).trans
    ((add_le_add (add_le_add hx hy) hz).trans_eq (by ring))

/-- Graph node STRIP2-G, G4 (STRIP2-CLOSE §4.5): the third scalar jet
on the actual closed strip has the three printed weights. The initial jet
on the outgoing edge, the restarted integral and the lower-jet correction
are each included. The standing constants and the coefficient of the
estimate are independent of the two strip endpoints. -/
theorem third_scalar_from_solution (n K C L : ℝ)
    (hn : 4 ≤ n) (hK : 1 ≤ K) (hC : 1 ≤ C) :
    let a := (2*n-1)/(2*n)
    ∃ M > 0,
      ∀ T Umax W : ℝ, 0 < T → T < Umax → Umax ≤ 1 → 0 < W → W ≤ 1 →
      W^n ≤ K*T^((a+2)/2) →
      ∀ O r phi : ℝ × ℝ → ℝ,
      let D := strip (-Umax) (-T) (-W)
      IsDoubleNullSolution 3 L D O r phi →
      (∀ p ∈ D, let U := |p.1|; let t := |p.2|;
        U/4 ≤ r p ∧ |r p| ≤ C*U ∧ O p ≤ C*U^a ∧
        |partialU D r p| ≤ C ∧ |partialV D r p| ≤ C*(U^(a+2)+t^(2*n-1)) ∧
        |partialU D phi p| ≤ C*U^(-(1:ℝ)) ∧
        |partialV D phi p| ≤ C*(U^(a+1)+t^(n-1)*U^(-(1/2):ℝ)) ∧
        |partialV D (partialV D r) p| ≤ C*(U^(2*a+3)+U^(a+2)*t^(n-1-n/(a+2))+t^(2*n-2)) ∧
        |partialV D (partialV D phi) p| ≤ C*(U^(2*a+2)+t^(n-2)*U^(-(1/2):ℝ)) ∧
        |partialV D (partialV D (partialV D r)) p| ≤
          C*(U^(3*a+4)+U^(a+2)*t^(n-2-n/(a+2))+t^(2*n-3))) →
      (∀ t ∈ Icc 0 W,
        |partialV D (partialV D (partialV D phi)) (-T,-t)| ≤
          C*(T^(3*a+3)+t^(n-3)*T^(-(1/2):ℝ)+t^(n-2-n/(a+2))*T^(a+1))) →
      ∀ p ∈ D, let U := |p.1|; let t := |p.2|;
        |partialV D (partialV D (partialV D phi)) p| ≤
          M*(U^(3*a+3)+t^(n-3)*U^(-(1/2):ℝ)+t^(n-2-n/(a+2))*U^(a+1)) := by
  intro a
  have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  let C1 := 2*C^2*(1+K)
  let C2 := 2*(3*C*C1*(1+2*K)+(|L|/2)*C^3+C^2+C^2*(1+2*K))
  let B := 64+C+C1+C2
  let Q := (64+C)^4*(18*(1+K)^(6*n)*K^2)
  let I := B^5*(424*(1+K)^(6*n)*K^2)
  let M := 2*(C^2+2*Q+I)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hI : 0 ≤ I := by dsimp [I,B,C1,C2]; positivity
  have hM : 0 < M := by
    dsimp only [M]
    nlinarith only [hC,hQ,hI,sq_nonneg (C-1)]
  refine ⟨M,hM,?_⟩
  intro T Umax W hT hTU hMax hW hW1 hwidth O r phi D hsol hrows hDT p hp
  let U := |p.1|
  let t := |p.2|
  have huNeg : p.1 < 0 := hp.1.2.trans_lt (neg_neg_of_pos hT)
  have hUI : U ∈ Icc T Umax := by
    dsimp only [U]
    rw [abs_of_neg huNeg]
    exact ⟨by linarith only [hp.1.2], by linarith only [hp.1.1]⟩
  have hU := hT.trans_le hUI.1
  have hU1 := hUI.2.trans hMax
  have ht : t ∈ Icc 0 W := by
    dsimp only [t]
    rw [abs_of_nonpos hp.2.2]
    exact ⟨neg_nonneg.mpr hp.2.2, by linarith only [hp.2.1]⟩
  have ht1 := ht.2.trans hW1
  have hwT : t^n ≤ K*T^((a+2)/2) :=
    (Real.rpow_le_rpow ht.1 ht.2 (by linarith)).trans hwidth
  have hw {s : ℝ} (hs : T ≤ s) : t^n ≤ K*s^((a+2)/2) :=
    hwT.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hs (by linarith)) hK0)
  have hflip : (-U,-t) = p := by
    dsimp only [U,t]
    rw [abs_of_neg huNeg,abs_of_nonpos hp.2.2]
    simp
  have hmap : ∀ s ∈ Icc T U, (-s,-t) ∈ D := by
    intro s hs
    exact ⟨⟨neg_le_neg (hs.2.trans hUI.2), neg_le_neg hs.1⟩, ⟨neg_le_neg ht.2, neg_nonpos.mpr ht.1⟩⟩
  have hr : ∀ x ∈ D, 0 < r x := by
    intro x hx
    have hx0 : 0 < |x.1| := abs_pos.mpr (hx.1.2.trans_lt (neg_neg_of_pos hT)).ne
    exact (by positivity : 0 < |x.1|/4).trans_le (hrows x hx).1
  have hcl : D ⊆ closure (interior D) := by
    have he : closure (interior D) = D := by
      dsimp only [D,strip]
      rw [interior_prod_eq,closure_prod_eq,
        closure_interior_Icc (neg_lt_neg hTU).ne, closure_interior_Icc (neg_neg_of_pos hW).ne]
    rw [he]
  let F := fun q => Real.sqrt (r q)*partialV D phi q
  let G := fun q => (1/(2*Real.sqrt (r q)))*partialV D r q*partialU D phi q
  let f := partialV D (partialV D F)
  let g := partialV D (partialV D G)
  have hform := third_scalar_source_representation (neg_lt_neg hTU) (neg_neg_of_pos hW)
    hsol hr (show -U ∈ Icc (-Umax) (-T) from ⟨neg_le_neg hUI.2,neg_le_neg hUI.1⟩)
    (show -t ∈ Icc (-W) 0 from ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩)
  change f (-U,-t) = f (-T,-t) + ∫ s in (-U)..(-T), g (s,-t) at hform
  have hneg : (∫ s in (-U)..(-T), g (s,-t)) = ∫ s in T..U, g (-s,-t) := by
    simpa only [neg_neg] using (intervalIntegral.integral_comp_neg
      (fun s => g (s,-t)) (a := T) (b := U)).symm
  rw [hneg,hflip] at hform
  have hG : ContDiffOn ℝ 2 G D := by
    have hsq : ContDiffOn ℝ 2 (fun q => Real.sqrt (r q)) D :=
      (hsol.2.2.2.1.of_le (by norm_num)).sqrt (fun q hq => (hr q hq).ne')
    have hquot : ContDiffOn ℝ 2 (fun q => 1/(2*Real.sqrt (r q))) D :=
      contDiffOn_const.div (contDiffOn_const.mul hsq) (fun q hq =>
        mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hr q hq)).ne')
    exact (hquot.mul (contDiffOn_partialV (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1)).mul
      (contDiffOn_partialU hsol.2.2.2.2.1 hsol.2.1)
  have hg : ContinuousOn (fun s => g (-s,-t)) (Icc T U) :=
    (contDiffOn_partialV (n := 0) (contDiffOn_partialV (n := 1) hG hsol.2.1) hsol.2.1).continuousOn.comp
      (continuous_id.neg.prodMk continuous_const).continuousOn hmap
  have hpoint : ∀ s ∈ Icc T U, |g (-s,-t)| ≤ B^5*thirdScalarStripKernel a n t s := by
    intro s hs
    have hs0 := hT.trans_le hs.1
    have hx := hmap s hs
    obtain ⟨hr0,hr1,hO,hru,hrv,hpu,hpv,hrvv,hpvv,hr3⟩ := hrows (-s,-t) hx
    simp only [abs_neg,abs_of_nonneg hs0.le,abs_of_nonneg ht.1] at hr0 hr1 hO hrv hpu hpv hrvv hpvv hr3
    exact third_scalar_strip_source_bound hsol hcl hr hx hs0 (hs.2.trans hU1) ht.1 ht1
      ha hn hK hC (hw hs.1) hr0 hr1 hO hru hrv hpu hpv hrvv hpvv hr3
  have hintegral : |∫ s in T..U, g (-s,-t)| ≤ I*thirdScalarNumerator a n t U := by
    have hi := intervalIntegral.integral_mono_on (μ := volume) hUI.1
      (hg.abs.intervalIntegrable_of_Icc hUI.1)
      ((continuousOn_const.mul (third_scalar_kernel_continuous hT)).intervalIntegrable_of_Icc hUI.1) hpoint
    change (∫ s in T..U, |g (-s,-t)|) ≤ ∫ s in T..U, B^5*thirdScalarStripKernel a n t s at hi
    rw [intervalIntegral.integral_const_mul] at hi
    have hkernel := third_scalar_strip_kernel hT hUI.1 hU1 ht.1 ht1 hn hK hwT
    exact ((intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun s => g (-s,-t)) hUI.1).trans hi).trans (by
        dsimp only [I]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hkernel (by dsimp [B,C1,C2]; positivity))
  let lower := fun q =>
    (r q)^(-(1/2):ℝ)*partialV D r q*partialV D (partialV D phi) q+
    ((1/2:ℝ)*(r q)^(-(1/2):ℝ)*partialV D (partialV D r) q-
      (1/4:ℝ)*(r q)^(-(3/2):ℝ)*(partialV D r q)^2)*partialV D phi q
  have hlower {s : ℝ} (hs : s ∈ Icc T U) : |lower (-s,-t)| ≤ Q*thirdScalarNumerator a n t s := by
    have hs0 := (hT.trans_le hs.1)
    obtain ⟨hlo,_,_,_,h1,_,h2,h3,h4,_⟩ := hrows (-s,-t) (hmap s hs)
    simp only [abs_neg,abs_of_nonneg hs0.le,abs_of_nonneg ht.1] at hlo h1 h2 h3 h4
    exact third_scalar_lower_jets hs0 (hs.2.trans hU1) ht.1 ht1 hn hK hC hlo (hw hs.1) h1 h3 h2 h4
  have htEdge := hmap T ⟨le_rfl,hUI.1⟩
  have hsEdge : Real.sqrt (r (-T,-t)) ≤ C*T^((1/2):ℝ) := by
    have hrEdge := le_abs_self (r (-T,-t))
    have hbound := (hrows (-T,-t) htEdge).2.1
    rw [abs_neg, abs_of_pos hT] at hbound
    have hcs : Real.sqrt C ≤ C := by nlinarith only [hC,Real.sq_sqrt hC0,Real.sqrt_nonneg C]
    calc
      _ ≤ Real.sqrt (C*T) := Real.sqrt_le_sqrt (hrEdge.trans hbound)
      _ = Real.sqrt C*T^((1/2):ℝ) := by rw [Real.sqrt_mul hC0,Real.sqrt_eq_rpow T]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcs (by positivity)
  have hdt := hDT t ht
  rw [← third_scalar_numerator_scale hT] at hdt
  have hwd : |Real.sqrt (r (-T,-t))*partialV D (partialV D (partialV D phi)) (-T,-t)| ≤
      C^2*thirdScalarNumerator a n t T := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul hsEdge hdt (abs_nonneg _) (by positivity)).trans_eq ?_
    calc
      _ = C^2*(T^((1/2):ℝ)*T^(-(1/2):ℝ))*thirdScalarNumerator a n t T := by ring
      _ = _ := by rw [← Real.rpow_add hT]; norm_num
  have he (x : ℝ × ℝ) (hx : x ∈ D) :
      f x = Real.sqrt (r x)*partialV D (partialV D (partialV D phi)) x+lower x := by
    unfold f F lower
    rw [RiiOwnerC.scalarThird_weighted_identity hsol hr hx,
      show (-3/2:ℝ) = -(3/2) by ring, show (-1/2:ℝ) = -(1/2) by ring, add_assoc]
  have hEdge : |f (-T,-t)| ≤ (C^2+Q)*thirdScalarNumerator a n t T := by
    rw [he _ htEdge,add_mul]
    exact (abs_add_le _ _).trans (add_le_add hwd (hlower ⟨le_rfl,hUI.1⟩))
  have hnumMon : thirdScalarNumerator a n t T ≤ thirdScalarNumerator a n t U := by
    dsimp only [thirdScalarNumerator]
    exact add_le_add (add_le_add (Real.rpow_le_rpow hT.le hUI.1 (by linarith)) le_rfl)
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hT.le hUI.1 (by linarith)) (by positivity))
  have hl := hlower (s := U) ⟨hUI.1,le_rfl⟩
  rw [hflip] at hl
  have hweighted : |Real.sqrt (r p)*partialV D (partialV D (partialV D phi)) p| ≤
      (C^2+2*Q+I)*thirdScalarNumerator a n t U := by
    have hEq : Real.sqrt (r p)*partialV D (partialV D (partialV D phi)) p =
        f (-T,-t)+(∫ s in T..U, g (-s,-t))-lower p := by
      apply eq_sub_of_add_eq
      rw [← he p hp]
      exact hform
    rw [hEq]
    have hbd := hEdge.trans (mul_le_mul_of_nonneg_left hnumMon (show 0 ≤ C^2+Q from add_nonneg (sq_nonneg C) hQ))
    exact weighted_scalar_triangle hbd hintegral hl
  let z := partialV D (partialV D (partialV D phi)) p
  have hz : |z| = (Real.sqrt (r p))⁻¹*|Real.sqrt (r p)*z| := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hr p hp)).ne',one_mul]
  have hInv : (Real.sqrt (r p))⁻¹ ≤ 2*U^(-(1/2):ℝ) := by
    have hh := RiiOwnerB.inverse_sqrt_radius_le hU (hrows p hp).1
    convert mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 2 by norm_num) using 1
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (hr p hp))]
  change |z| ≤ M*(U^(3*a+3)+t^(n-3)*U^(-(1/2):ℝ)+t^(n-2-n/(a+2))*U^(a+1))
  rw [hz, ← third_scalar_numerator_scale hU]
  calc
    _ ≤ (2*U^(-(1/2):ℝ))*((C^2+2*Q+I)*thirdScalarNumerator a n t U) :=
      mul_le_mul hInv hweighted (abs_nonneg _) (by positivity)
    _ = _ := by
      change (2*U^(-(1/2):ℝ))*((C^2+2*Q+I)*thirdScalarNumerator a n t U) =
        (2*(C^2+2*Q+I))*(U^(-(1/2):ℝ)*thirdScalarNumerator a n t U)
      rw [mul_assoc, mul_left_comm (U^(-(1/2):ℝ)), ← mul_assoc]

end CriticalCollapse.RiiEps
