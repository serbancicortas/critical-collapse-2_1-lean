module

public import CriticalCollapse.Proofs.RiiEps.SecondLapseKernel
public import CriticalCollapse.Proofs.RiiEps.SecondLapseSource

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set MeasureTheory DoubleNull

private theorem mixed_scalar_bound {U r ru rv pu pv puv C D P : ℝ}
    (hU : 0 < U) (hC : 0 ≤ C) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hr : U/4 ≤ r) (hru : |ru| ≤ C) (hrv : |rv| ≤ C*D)
    (hpu : |pu| ≤ C*U^(-(1 : ℝ))) (hpv : |pv| ≤ C*P)
    (hwave : 2*r*puv = -ru*pv-rv*pu) :
    |puv| ≤ 2*C^2*(P*U^(-(1 : ℝ))+D*U^(-(2 : ℝ))) := by
  have hr0 : 0 < r := (by positivity : 0 < U/4).trans_le hr
  have hden : 0 < 2*r := by positivity
  have hInv : 1/(2*r) ≤ 2*U^(-(1 : ℝ)) := by
    calc
      _ ≤ 1/(U/2) := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = _ := by rw [Real.rpow_neg_one]; field_simp
  have hprod1 := mul_le_mul hru hpv (abs_nonneg _) hC
  have hprod2 := mul_le_mul hrv hpu (abs_nonneg _) (mul_nonneg hC hD)
  have hnum : |-ru*pv-rv*pu| ≤ C^2*(P+D*U^(-(1 : ℝ))) := by
    have htri := abs_sub (-ru*pv) (rv*pu)
    simp only [neg_mul, abs_neg, abs_mul] at htri
    rw [neg_mul]
    nlinarith only [htri,hprod1,hprod2]
  have he : puv = (-ru*pv-rv*pu)/(2*r) :=
    (eq_div_iff hden.ne').mpr (by linarith only [hwave])
  rw [he,abs_div,abs_of_pos hden,div_eq_mul_one_div]
  have hsq : U^(-(1 : ℝ))*U^(-(1 : ℝ)) = U^(-(2 : ℝ)) := by
    rw [← Real.rpow_add hU]; norm_num
  calc
    _ ≤ (C^2*(P+D*U^(-(1 : ℝ))))*(2*U^(-(1 : ℝ))) :=
      mul_le_mul hnum hInv (by positivity) (by positivity)
    _ = 2*C^2*(P*U^(-(1 : ℝ))+D*(U^(-(1 : ℝ))*U^(-(1 : ℝ)))) := by ring
    _ = _ := by rw [hsq]

private theorem second_lapse_algebra {U r ru rv pu pv puv pvv O ell C L R P P2 Q E : ℝ}
    (hU : 0 < U) (hC : 0 ≤ C) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (hP2 : 0 ≤ P2) (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hO0 : 0 < O)
    (hr : U/4 ≤ r) (hru : |ru| ≤ C) (hrv : |rv| ≤ C*R)
    (hpu : |pu| ≤ C*U^(-(1 : ℝ))) (hpv : |pv| ≤ C*P)
    (hpvv : |pvv| ≤ C*P2) (hO : O ≤ C*Q) (hell : |ell| ≤ C*E)
    (hwave : 2*r*puv = -ru*pv-rv*pu) :
    |puv*pv+pu*pvv-(L/2)*O*ell| ≤
      (2*C^3+C^2+(|L|/2)*C^2)*(P^2*U^(-(1 : ℝ))+R*P*U^(-(2 : ℝ))+
        P2*U^(-(1 : ℝ))+Q*E) := by
  let G := 2*C^3
  let H := C^2
  let K := (|L|/2)*C^2
  let J1 := P^2*U^(-(1 : ℝ))+R*P*U^(-(2 : ℝ))
  let J2 := P2*U^(-(1 : ℝ))
  let J3 := Q*E
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hJ1 : 0 ≤ J1 := by dsimp [J1]; positivity
  have hJ2 : 0 ≤ J2 := by dsimp [J2]; positivity
  have hJ3 : 0 ≤ J3 := by dsimp [J3]; positivity
  have hmix := mixed_scalar_bound hU hC hR hP hr hru hrv hpu hpv hwave
  have h1 : |puv*pv| ≤ G*J1 := by
    rw [abs_mul]
    apply (mul_le_mul hmix hpv (abs_nonneg _) (by positivity)).trans_eq
    dsimp only [G,J1]
    ring
  have h2 : |pu*pvv| ≤ H*J2 := by
    rw [abs_mul]
    apply (mul_le_mul hpu hpvv (abs_nonneg _) (by positivity)).trans_eq
    dsimp only [H,J2]
    ring
  have h3 : |(L/2)*O*ell| ≤ K*J3 := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hO0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hO' := mul_le_mul_of_nonneg_left hO (show 0 ≤ |L|/2 by positivity)
    apply (mul_le_mul hO' hell (abs_nonneg _) (by positivity)).trans_eq
    dsimp only [K,J3]
    ring
  calc
    _ ≤ |puv*pv|+|pu*pvv|+|(L/2)*O*ell| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ G*J1+H*J2+K*J3 := add_le_add (add_le_add h1 h2) h3
    _ ≤ (G+H+K)*J1+(G+H+K)*J2+(G+H+K)*J3 := by gcongr <;> linarith only [hG,hH,hK]
    _ = _ := by dsimp only [G,H,K,J1,J2,J3]; ring

/-- Graph node STRIP2-G (STRIP2-CLOSE §4.4, L.2715): the second
logarithmic lapse derivative satisfies its uniform two-term bound on the
actual closed-strip solution. The mixed scalar estimate follows from
the wave equation and the transport starts at the outgoing datum. -/
theorem second_lapse_from_solution
    {T Umax W a n K C L : ℝ} {Omega2 r phi : ℝ × ℝ → ℝ}
    (hT : 0 < T) (hTU : T < Umax) (hU1 : Umax ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1)
    (ha : 1/2 ≤ a) (hn : 4 ≤ n) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hwidth : W^n ≤ K*T^((a+2)/2))
    (hsol : IsDoubleNullSolution 3 L (strip (-Umax) (-T) (-W)) Omega2 r phi)
    (hrows : ∀ p ∈ strip (-Umax) (-T) (-W),
      let D := strip (-Umax) (-T) (-W)
      let U := |p.1|
      let t := |p.2|
      U/4 ≤ r p ∧ |partialU D r p| ≤ C ∧
      |partialV D r p| ≤ C*(U^(a+2)+t^(2*n-1)) ∧
      |partialU D phi p| ≤ C*U^(-(1 : ℝ)) ∧
      |partialV D phi p| ≤ C*(U^(a+1)+t^(n-1)*U^(-(1/2) : ℝ)) ∧
      |partialV D (partialV D phi) p| ≤ C*(U^(2*a+2)+t^(n-2)*U^(-(1/2) : ℝ)) ∧
      Omega2 p ≤ C*U^a ∧
      |partialV D (fun q => Real.log (Omega2 q)) p| ≤ C*(U^(a+1)+t^(n-1-n/(a+2))))
    (hDT : ∀ t ∈ Icc 0 W,
      let D := strip (-Umax) (-T) (-W)
      |partialV D (partialV D (fun p => Real.log (Omega2 p))) (-T,-t)| ≤
        C*(T^(2*a+2)+t^(n-2-n/(a+2)))) :
    ∀ p ∈ strip (-Umax) (-T) (-W),
      let D := strip (-Umax) (-T) (-W)
      |partialV D (partialV D (fun q => Real.log (Omega2 q))) p| ≤
        (C+(2*C^3+C^2+(|L|/2)*C^2)*(5+2*K*(5+K+K^2)))*
          (|p.1|^(2*a+2)+|p.2|^(n-2-n/(a+2))) := by
  let D := strip (-Umax) (-T) (-W)
  let logO : ℝ × ℝ → ℝ := fun q => Real.log (Omega2 q)
  let F : ℝ × ℝ → ℝ := fun q =>
    partialU D (partialV D phi) q*partialV D phi q+
    partialU D phi q*partialV D (partialV D phi) q-(L/2)*Omega2 q*partialV D logO q
  let B := 2*C^3+C^2+(|L|/2)*C^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hφu := contDiffOn_partialU (n := 2) hsol.2.2.2.2.1 hsol.2.1
  have hφv := contDiffOn_partialV (n := 2) hsol.2.2.2.2.1 hsol.2.1
  have hφuv := (contDiffOn_partialU (n := 1) hφv hsol.2.1).continuousOn
  have hφvv := (contDiffOn_partialV (n := 1) hφv hsol.2.1).continuousOn
  have hlog : ContDiffOn ℝ 3 logO D :=
    hsol.2.2.1.log (fun q hq => (hsol.2.2.2.2.2.1 q hq).ne')
  have hlogv := (contDiffOn_partialV (n := 2) hlog hsol.2.1).continuousOn
  have hF : ContinuousOn F D :=
    ((hφuv.mul hφv.continuousOn).add (hφu.continuousOn.mul hφvv)).sub
      ((hsol.2.2.1.continuousOn.const_mul (L/2)).mul hlogv)
  intro p hp
  let U := |p.1|
  let t := |p.2|
  have hneg : p.1 < 0 := hp.1.2.trans_lt (neg_neg_of_pos hT)
  have hUI : U ∈ Icc T Umax := by
    dsimp [U]; rw [abs_of_neg hneg]
    exact ⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩
  have ht : t ∈ Icc 0 W := by
    dsimp [t]; rw [abs_of_nonpos hp.2.2]
    exact ⟨neg_nonneg.mpr hp.2.2,by linarith [hp.2.1]⟩
  have hflip : (-U,-t) = p := by
    dsimp [U,t]; rw [abs_of_neg hneg,abs_of_nonpos hp.2.2]; simp
  have hmap : ∀ s ∈ Icc T U, (-s,-t) ∈ D := by
    intro s hs
    exact ⟨⟨by linarith [hs.2,hUI.2],neg_le_neg hs.1⟩,
      ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩⟩
  obtain ⟨hu,hw⟩ := show (-U,-t) ∈ D from hflip ▸ hp
  have hform := second_lapse_source_representation (neg_lt_neg hTU) (neg_neg_of_pos hW) hsol hu hw
  change partialV D (partialV D logO) (-U,-t) =
    partialV D (partialV D logO) (-T,-t)+∫ s in (-U)..(-T), F (s,-t) at hform
  rw [show (∫ s in (-U)..(-T), F (s,-t)) = ∫ s in T..U, F (-s,-t) by
    simpa only [neg_neg] using (intervalIntegral.integral_comp_neg
      (fun s => F (s,-t)) (a := T) (b := U)).symm, hflip] at hform
  let J : ℝ → ℝ := fun s =>
    let P := s^(a+1)+t^(n-1)*s^(-(1/2) : ℝ)
    P^2*s^(-(1 : ℝ))+(s^(a+2)+t^(2*n-1))*P*s^(-(2 : ℝ))+
    (s^(2*a+2)+t^(n-2)*s^(-(1/2) : ℝ))*s^(-(1 : ℝ))+
    s^a*(s^(a+1)+t^(n-1-n/(a+2)))
  have hpow (b : ℝ) : ContinuousOn (fun s : ℝ => s^b) (Icc T U) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (hT.trans_le hs.1).ne')
  have hJ : ContinuousOn J (Icc T U) := by
    dsimp only [J]
    fun_prop (disch := first | apply hpow)
  have hFc : ContinuousOn (fun s => F (-s,-t)) (Icc T U) :=
    hF.comp (continuous_id.neg.prodMk continuous_const).continuousOn hmap
  have hpoint : ∀ s ∈ Icc T U, |F (-s,-t)| ≤ B*J s := by
    intro s hs
    have hs0 := hT.trans_le hs.1
    have hq := hmap s hs
    have h := hrows (-s,-t) hq
    simp only [abs_neg, abs_of_pos hs0, abs_of_nonneg ht.1] at h
    obtain ⟨hr,hru,hrv,hpu,hpv,hpvv,hO,hlv⟩ := h
    exact second_lapse_algebra hs0 hC (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (hsol.2.2.2.2.2.1 _ hq)
      hr hru hrv hpu hpv hpvv hO hlv
      (by simpa only [neg_mul] using (hsol.2.2.2.2.2.2 _ hq).1)
  have hI := intervalIntegral.integral_mono_on (μ := volume) hUI.1
    (hFc.abs.intervalIntegrable_of_Icc hUI.1)
    ((hJ.const_mul B).intervalIntegrable_of_Icc hUI.1) hpoint
  rw [intervalIntegral.integral_const_mul] at hI
  have htwidth := (Real.rpow_le_rpow ht.1 ht.2 (by linarith : 0 ≤ n)).trans hwidth
  have hkernel := second_lapse_transport_kernel hT hUI.1 (hUI.2.trans hU1)
    ht.1 (ht.2.trans hW1) ha hn hK htwidth
  change (∫ s in T..U, J s) ≤ _ at hkernel
  have hrest := hI.trans (mul_le_mul_of_nonneg_left hkernel hB)
  have habs := intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (f := fun s => F (-s,-t)) hUI.1
  have hdatum := (hDT t ht).trans (mul_le_mul_of_nonneg_left (add_le_add
    (Real.rpow_le_rpow hT.le hUI.1 (by linarith : 0 ≤ 2*a+2))
    le_rfl) hC)
  have htri := abs_add_le (partialV D (partialV D logO) (-T,-t))
    (∫ s in T..U, F (-s,-t))
  rw [← hform] at htri
  change |partialV D (partialV D logO) p| ≤
    (C+B*(5+2*K*(5+K+K^2)))*(U^(2*a+2)+t^(n-2-n/(a+2)))
  linarith only [htri,hdatum,habs,hrest]

end CriticalCollapse.RiiEps
