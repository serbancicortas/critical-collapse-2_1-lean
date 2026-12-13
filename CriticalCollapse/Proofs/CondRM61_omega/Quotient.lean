module

public import Mathlib

/-!
The pointwise Ray-u estimates from EXTE-CLOSE §6.1. The proofs replay the
analytic calculation in RrChainE/RayQuotients, RayRemainder, RaySourceWeights
and RayCutoffs.
-/

@[expose] public section

namespace CriticalCollapse.Cond

/-- Bound the perturbation of the scaled Ray-u quotient by the errors
in the radius, scaled scalar derivative, and denominator. -/
private theorem rm61omega_quotientPerturbation {A B w eps r rE p pE d dE : ℝ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hw : 0 ≤ w)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1)
    (hr : |r| ≤ A) (hp : |p| ≤ A) (hpE : |pE| ≤ A)
    (hd : A⁻¹ ≤ d) (hdE : A⁻¹ ≤ dE)
    (hrdiff : |rE-r| ≤ B*w) (hpdiff : |pE-(1-eps)*p| ≤ B*w)
    (hddiff : |dE-d| ≤ B*w) :
    |rE*pE^2/dE-(1-eps)^2*(r*p^2/d)| ≤ (3*A^3+A^5)*B*w := by
  have hA0 : 0 < A := by linarith only [hA]
  have hd0 : 0 < d := (inv_pos.mpr hA0).trans_le hd
  have hdE0 : 0 < dE := (inv_pos.mpr hA0).trans_le hdE
  have hi : d⁻¹ ≤ A := by simpa using inv_anti₀ (inv_pos.mpr hA0) hd
  have hiE : dE⁻¹ ≤ A := by simpa using inv_anti₀ (inv_pos.mpr hA0) hdE
  have hs : |1-eps| ≤ 1 := by rw [abs_of_nonneg (by linarith only [he1])]; linarith only [he0]
  have hsp : |(1-eps)*p| ≤ A := by
    rw [abs_mul]
    exact (mul_le_mul hs hp (abs_nonneg _) (by positivity)).trans_eq (one_mul A)
  have hid : rE*pE^2/dE-(1-eps)^2*(r*p^2/d) =
      (rE-r)*pE^2/dE + r*(pE^2-((1-eps)*p)^2)/dE +
        r*((1-eps)*p)^2*(d-dE)/(dE*d) := by
    field_simp
    ring
  have hp2 : |pE^2| ≤ A^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hpE 2
  have hsp2 : |((1-eps)*p)^2| ≤ A^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hsp 2
  have hsq : |pE^2-((1-eps)*p)^2| ≤ B*w*(2*A) := by
    rw [show pE^2-((1-eps)*p)^2 = (pE-(1-eps)*p)*(pE+(1-eps)*p) by ring,abs_mul]
    apply mul_le_mul hpdiff _ (abs_nonneg _) (mul_nonneg hB hw)
    exact (abs_add_le _ _).trans (by linarith only [hpE,hsp])
  rw [hid]
  calc
    _ ≤ |(rE-r)*pE^2/dE|+|r*(pE^2-((1-eps)*p)^2)/dE|+
        |r*((1-eps)*p)^2*(d-dE)/(dE*d)| := by
      have h1 := abs_add_le ((rE-r)*pE^2/dE+r*(pE^2-((1-eps)*p)^2)/dE)
        (r*((1-eps)*p)^2*(d-dE)/(dE*d))
      have h2 := abs_add_le ((rE-r)*pE^2/dE) (r*(pE^2-((1-eps)*p)^2)/dE)
      linarith only [h1,h2]
    _ = |rE-r| *|pE^2| *dE⁻¹ + |r| *|pE^2-((1-eps)*p)^2| *dE⁻¹ +
        |r| *|((1-eps)*p)^2| *|dE-d| *(dE⁻¹*d⁻¹) := by
      simp only [abs_div,abs_mul,abs_of_pos hd0,abs_of_pos hdE0,
        abs_sub_comm d dE]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ (B*w)*A^2*A+A*(B*w*(2*A))*A+A*A^2*(B*w)*(A*A) := by
      gcongr
    _ = _ := by ring

/-- Bound the logarithm of the incoming-radius ratio using the shared
positive lower bound on the incoming derivatives. -/
theorem rm61omega_logRadiusRatio {A B w d dE : ℝ}
    (hA : 0 < A) (hd : A⁻¹ ≤ d) (hdE : A⁻¹ ≤ dE)
    (hdiff : |dE-d| ≤ B*w) :
    |Real.log (dE/d)| ≤ A*B*w := by
  have hd0 : 0 < d := (inv_pos.mpr hA).trans_le hd
  have hdE0 : 0 < dE := (inv_pos.mpr hA).trans_le hdE
  have hi : d⁻¹ ≤ A := by simpa using inv_anti₀ (inv_pos.mpr hA) hd
  have hiE : dE⁻¹ ≤ A := by simpa using inv_anti₀ (inv_pos.mpr hA) hdE
  have hbw : 0 ≤ B*w := (abs_nonneg _).trans hdiff
  have hlog := Real.log_le_sub_one_of_pos (div_pos hdE0 hd0)
  have hlogE := Real.log_le_sub_one_of_pos (div_pos hd0 hdE0)
  have hupper : Real.log (dE/d) ≤ A*B*w := by
    calc
      _ ≤ (dE-d)/d := hlog.trans_eq (by field_simp)
      _ ≤ |dE-d| *d⁻¹ := by rw [div_eq_mul_inv]; gcongr; exact le_abs_self _
      _ ≤ (B*w)*A := mul_le_mul hdiff hi (inv_nonneg.mpr hd0.le) hbw
      _ = _ := by ring
  have hlower : -Real.log (dE/d) ≤ A*B*w := by
    have heq : Real.log (d/dE) = -Real.log (dE/d) := by
      rw [Real.log_div hd0.ne' hdE0.ne',Real.log_div hdE0.ne' hd0.ne']
      ring
    rw [← heq]
    calc
      _ ≤ (d-dE)/dE := hlogE.trans_eq (by field_simp)
      _ ≤ |dE-d| *dE⁻¹ := by rw [div_eq_mul_inv,abs_sub_comm]; gcongr; exact le_abs_self _
      _ ≤ (B*w)*A := mul_le_mul hdiff hiE (inv_nonneg.mpr hdE0.le) hbw
      _ = _ := by ring
  exact abs_le.mpr ⟨by linarith only [hlower],hupper⟩

/-- Separate the leading Ray-u term using `U = |u|` and the common
positive error weight `Z`. -/
private theorem rm61omega_scaledRemainder {A B U Z eps c r rE p pE d dE : ℝ}
    (hA : 2 ≤ A) (hB : 0 ≤ B) (hU : 0 < U) (hZ : 0 ≤ Z) (hZ1 : Z ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (hc : |c| ≤ 1)
    (hr : |r/U-1/2| ≤ A*Z) (hp : |U*p-c| ≤ A*Z)
    (hd : |d-1/2| ≤ A*Z) (hd0 : A⁻¹ ≤ d) (hdE0 : A⁻¹ ≤ dE)
    (hrdiff : |rE/U-r/U| ≤ B*eps*Z)
    (hpdiff : |U*pE-(1-eps)*(U*p)| ≤ B*eps*Z)
    (hddiff : |dE-d| ≤ B*eps*Z) :
    |rE*pE^2/dE-r*p^2/d+eps*(2-eps)*c^2/U| ≤
      (3*(2*A+B+2)^3+(2*A+B+2)^5)*(B+2*A)*eps*Z/U := by
  let K := 2*A+B+2
  have hA0 : 0 < A := by linarith only [hA]
  have hK : 1 ≤ K := by dsimp only [K]; linarith only [hA,hB]
  have hAK : A ≤ K := by dsimp only [K]; linarith only [hA,hB]
  have hK0 : 0 < K := by linarith only [hK]
  have hlow : K⁻¹ ≤ d := (inv_anti₀ hA0 hAK).trans hd0
  have hlowE : K⁻¹ ≤ dE := (inv_anti₀ hA0 hAK).trans hdE0
  have hrb : |r/U| ≤ K := by
    have h : |r/U| ≤ |r/U-1/2|+|(1/2 : ℝ)| := by
      convert abs_add_le (r/U-1/2) (1/2 : ℝ) using 1; congr 1; ring
    have hw := mul_le_mul_of_nonneg_left hZ1 hA0.le
    norm_num at h
    dsimp only [K]
    linarith only [h,hr,hw,hB,hA]
  have hpb : |U*p| ≤ A+1 := by
    have h : |U*p| ≤ |U*p-c|+|c| := by
      convert abs_add_le (U*p-c) c using 1; congr 1; ring
    have hw := mul_le_mul_of_nonneg_left hZ1 hA0.le
    linarith only [h,hp,hw,hc]
  have hpbK : |U*p| ≤ K := hpb.trans (by dsimp only [K]; linarith only [hA,hB])
  have hsp : |(1-eps)*(U*p)| ≤ A+1 := by
    rw [abs_mul,abs_of_nonneg (by linarith only [he1] : 0 ≤ 1-eps)]
    exact (mul_le_mul_of_nonneg_right (by linarith only [he0] : 1-eps ≤ 1)
      (abs_nonneg _)).trans (by simpa only [one_mul] using hpb)
  have hepZ : eps*Z ≤ 1 := (mul_le_mul he1 hZ1 hZ (by norm_num)).trans_eq (one_mul 1)
  have hpEb : |U*pE| ≤ K := by
    have h : |U*pE| ≤ |U*pE-(1-eps)*(U*p)|+|(1-eps)*(U*p)| := by
      convert abs_add_le (U*pE-(1-eps)*(U*p)) ((1-eps)*(U*p)) using 1; congr 1; ring
    have hw := mul_le_mul_of_nonneg_left hepZ hB
    dsimp only [K]
    nlinarith only [h,hpdiff,hsp,hw,hA]
  have hpert := rm61omega_quotientPerturbation hK hB (mul_nonneg he0 hZ)
    he0 he1 hrb hpbK hpEb hlow hlowE
    (by simpa only [mul_assoc] using hrdiff)
    (by simpa only [mul_assoc] using hpdiff)
    (by simpa only [mul_assoc] using hddiff)
  have hhalf : |(1/2 : ℝ)| ≤ K := by norm_num; linarith only [hK]
  have hcl : |c| ≤ K := hc.trans hK
  have hbase : K⁻¹ ≤ (1/2 : ℝ) := by
    have hK2 : 2 ≤ K := by dsimp only [K]; linarith only [hA,hB]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) hK2).trans_eq (by norm_num)
  have hlead := rm61omega_quotientPerturbation hK hA0.le hZ
    (eps := 0) (by norm_num) (by norm_num) hhalf hcl hpbK hbase hlow hr
    (by simpa only [sub_zero,one_mul] using hp) hd
  simp only [sub_zero,one_mul,one_pow] at hlead
  have hid : (1/2 : ℝ)*c^2/(1/2) = c^2 := by ring
  rw [hid] at hlead
  let g := (r/U)*(U*p)^2/d
  let gE := (rE/U)*(U*pE)^2/dE
  have hfactor : gE-g+eps*(2-eps)*c^2 =
      (gE-(1-eps)^2*g)-eps*(2-eps)*(g-c^2) := by ring
  have hscale : U*(rE*pE^2/dE-r*p^2/d+eps*(2-eps)*c^2/U) =
      gE-g+eps*(2-eps)*c^2 := by
    dsimp only [g,gE]
    field_simp
  have hk : 0 ≤ eps*(2-eps) := mul_nonneg he0 (by linarith only [he1])
  have hk2 : eps*(2-eps) ≤ 2*eps := by nlinarith only [sq_nonneg eps]
  have hcoef : 0 ≤ 3*K^3+K^5 := by positivity
  apply (le_div_iff₀ hU).mpr
  have heq : |rE*pE^2/dE-r*p^2/d+eps*(2-eps)*c^2/U| *U =
      |gE-g+eps*(2-eps)*c^2| := by
    rw [← hscale,abs_mul,abs_of_pos hU]
    ring
  rw [heq,hfactor]
  calc
    _ ≤ |gE-(1-eps)^2*g|+|eps*(2-eps)*(g-c^2)| := abs_sub _ _
    _ = |gE-(1-eps)^2*g|+eps*(2-eps)*|g-c^2| := by
      rw [abs_mul,abs_of_nonneg hk]
    _ ≤ (3*K^3+K^5)*B*(eps*Z)+(2*eps)*((3*K^3+K^5)*A*Z) := by
      gcongr
    _ = _ := by dsimp only [K]; ring

/-- Use the radius, incoming-radius and scalar comparisons to bound the
Ray-u remainder by a multiple of `eps * U ^ (1 - alpha - eta)`. -/
theorem rm61omega_sourceRemainder {A B U eps c a alpha eta r rE p pE d dE : ℝ}
    (hA : 2 ≤ A) (hB : 0 ≤ B) (hU : 0 < U) (hU1 : U ≤ 1)
    (halpha : 0 ≤ alpha) (heta : 0 ≤ eta) (hrho : 0 ≤ 2-alpha-eta)
    (hmargin : 2-alpha ≤ a+1)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (hc : |c| ≤ 1)
    (hr : |r-U/2| ≤ A*U^(a+2)) (hp : |p-c/U| ≤ A*U^(1-alpha))
    (hd : |d-1/2| ≤ A*U^(a+1)) (hd0 : A⁻¹ ≤ d) (hdE0 : A⁻¹ ≤ dE)
    (hrdiff : |rE-r| ≤ B*eps*U^(3-eta))
    (hpdiff : |pE-(1-eps)*p| ≤ B*eps*U^(1-alpha-eta))
    (hddiff : |dE-d| ≤ B*eps*U^(2-eta)) :
    |rE*pE^2/dE-r*p^2/d+eps*(2-eps)*c^2/U| ≤
      (3*(2*A+B+2)^3+(2*A+B+2)^5)*(B+2*A)*eps*U^(1-alpha-eta) := by
  have hA0 : 0 ≤ A := by linarith only [hA]
  have hpw (s t : ℝ) (hst : t ≤ s) : U^s ≤ U^t :=
    Real.rpow_le_rpow_of_exponent_ge hU hU1 hst
  have hdiv (t : ℝ) : U^t/U = U^(t-1) := by
    rw [Real.rpow_sub hU,Real.rpow_one]
  have hmul (t : ℝ) : U*U^t = U^(t+1) := by
    rw [Real.rpow_add hU,Real.rpow_one]
    ring
  have hrn : |r/U-1/2| ≤ A*U^(2-alpha-eta) := by
    have heq : r/U-1/2 = (r-U/2)/U := by field_simp
    rw [heq,abs_div,abs_of_pos hU]
    calc
      _ ≤ (A*U^(a+2))/U := div_le_div_of_nonneg_right hr hU.le
      _ = A*U^(a+1) := by rw [mul_div_assoc,hdiv]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpw _ _ (by linarith only [hmargin,heta])) hA0
  have hpn : |U*p-c| ≤ A*U^(2-alpha-eta) := by
    have heq : U*p-c = U*(p-c/U) := by field_simp
    rw [heq,abs_mul,abs_of_pos hU]
    calc
      _ ≤ U*(A*U^(1-alpha)) := mul_le_mul_of_nonneg_left hp hU.le
      _ = A*U^(2-alpha) := by rw [mul_left_comm,hmul]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpw _ _ (by linarith only [heta])) hA0
  have hdn : |d-1/2| ≤ A*U^(2-alpha-eta) := hd.trans
    (mul_le_mul_of_nonneg_left (hpw _ _ (by linarith only [hmargin,heta])) hA0)
  have hrEn : |rE/U-r/U| ≤ B*eps*U^(2-alpha-eta) := by
    rw [← sub_div,abs_div,abs_of_pos hU]
    calc
      _ ≤ (B*eps*U^(3-eta))/U := div_le_div_of_nonneg_right hrdiff hU.le
      _ = B*eps*U^(2-eta) := by rw [mul_div_assoc,hdiv]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpw _ _ (by linarith only [halpha]))
        (mul_nonneg hB he0)
  have hpEn : |U*pE-(1-eps)*(U*p)| ≤ B*eps*U^(2-alpha-eta) := by
    rw [show U*pE-(1-eps)*(U*p) = U*(pE-(1-eps)*p) by ring,abs_mul,abs_of_pos hU]
    calc
      _ ≤ U*(B*eps*U^(1-alpha-eta)) := mul_le_mul_of_nonneg_left hpdiff hU.le
      _ = B*eps*U^(2-alpha-eta) := by rw [mul_left_comm,hmul]; congr 2; ring
  have hdEn : |dE-d| ≤ B*eps*U^(2-alpha-eta) := hddiff.trans
    (mul_le_mul_of_nonneg_left (hpw _ _ (by linarith only [halpha])) (mul_nonneg hB he0))
  have h := rm61omega_scaledRemainder hA hB hU (Real.rpow_nonneg hU.le _)
    (Real.rpow_le_one hU.le hU1 hrho) he0 he1 hc hrn hpn hdn hd0 hdE0 hrEn hpEn hdEn
  have hid : U^(2-alpha-eta)/U = U^(1-alpha-eta) := by
    rw [hdiv]; congr 1; ring
  simpa only [mul_div_assoc,hid] using h

/-- Choose the incoming and epsilon cutoffs from the background
asymptotic and the incoming-radius error. -/
theorem rm61omega_incomingCutoffs {A B power : ℝ}
    (hA : 4 ≤ A) (hB : 0 ≤ B) (hpower : 0 < power) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ eps0 > 0, eps0 ≤ 1 ∧
      ∀ U eps eta d dE : ℝ, 0 < U → U ≤ U0 → 0 ≤ eps → eps ≤ eps0 → eta ≤ 1 →
      |d-1/2| ≤ A*U^power → |dE-d| ≤ B*eps*U^(2-eta) →
      A⁻¹ ≤ d ∧ A⁻¹ ≤ dE ∧ d ≤ 3/4 ∧ dE ≤ 3/4 := by
  let t := 1/(8*(A+1))
  let U0 := min 1 (t^(power⁻¹))
  let eps0 := min 1 (1/(8*(B+1)))
  have hA0 : 0 < A := by linarith only [hA]
  have ht : 0 < t := by dsimp only [t]; positivity
  have hU0 : 0 < U0 := lt_min (by norm_num) (Real.rpow_pos_of_pos ht _)
  have heps0 : 0 < eps0 := lt_min (by norm_num) (by positivity)
  refine ⟨U0,hU0,min_le_left _ _,eps0,heps0,min_le_left _ _,?_⟩
  intro U eps eta d dE hU hUcut he0 hecut heta hbase hdiff
  have hU1 : U ≤ 1 := hUcut.trans (min_le_left _ _)
  have hpow : U^power ≤ t :=
    (Real.rpow_le_rpow hU.le (hUcut.trans (min_le_right _ _)) hpower.le).trans_eq
      (Real.rpow_inv_rpow ht.le hpower.ne')
  have hsmall : A*U^power ≤ (1/8 : ℝ) := by
    have H := mul_le_mul_of_nonneg_left hpow hA0.le
    have htA : A*t ≤ (1/8 : ℝ) := by
      dsimp only [t]
      rw [mul_one_div,div_le_iff₀ (by positivity : 0 < 8*(A+1))]
      linarith
    exact H.trans htA
  have heB : B*eps ≤ (1/8 : ℝ) := by
    have H := mul_le_mul_of_nonneg_left (hecut.trans (min_le_right _ _)) hB
    have hBB : B*(1/(8*(B+1))) ≤ (1/8 : ℝ) := by
      rw [mul_one_div,div_le_iff₀ (by positivity : 0 < 8*(B+1))]
      linarith
    exact H.trans hBB
  have hpw : U^(2-eta) ≤ 1 := Real.rpow_le_one hU.le hU1 (by linarith only [heta])
  have hdiffSmall : |dE-d| ≤ (1/8 : ℝ) := hdiff.trans
    ((mul_le_mul_of_nonneg_left hpw (mul_nonneg hB he0)).trans (by simpa using heB))
  have hbaseSmall := abs_le.mp (hbase.trans hsmall)
  have hdeltaSmall := abs_le.mp hdiffSmall
  have hi : A⁻¹ ≤ (1/4 : ℝ) := by
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 4) hA
  exact ⟨by linarith only [hi,hbaseSmall.1],
    by linarith only [hi,hbaseSmall.1,hdeltaSmall.1],
    by linarith only [hbaseSmall.2],by linarith only [hbaseSmall.2,hdeltaSmall.2]⟩

end CriticalCollapse.Cond
