module

public import CriticalCollapse.Proofs.RiEps.CentreGeometry

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §§3.5–3.8): differentiating
a prescribed centre trace gives the sum of its two within-domain
partials, including one-sided centre endpoints. -/
theorem partials_sum_of_diagonal_trace
    {D : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {t dg : ℝ}
    (hF : DifferentiableWithinAt ℝ F D (t,t))
    (htrace : ∀ s, (s,s) ∈ D → F (s,s) = g s)
    (hg : HasDerivAt g dg t)
    (hdiag : UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ D} t)
    (hD : UniqueDiffWithinAt ℝ D (t,t)) (hp : (t,t) ∈ D) :
    partialU D F (t,t)+partialV D F (t,t) = dg := by
  let S : Set ℝ := {s | (s,s) ∈ D}
  let L := fderivWithin ℝ F D (t,t)
  have hd : HasDerivWithinAt (fun s : ℝ => ((s,s) : ℝ × ℝ)) (1,1) S t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have hc := hF.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => ((s,s) : ℝ × ℝ)) t hd (fun _ hs => hs)
  have he : HasDerivWithinAt (fun s => F (s,s)) dg S t :=
    hg.hasDerivWithinAt.congr (fun s hs => htrace s hs) (htrace t hp)
  have H : L (1,1) = dg := hdiag.eq_deriv _ hc he
  rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt hF.hasFDerivWithinAt hD,
    DoubleNull.partialV_eq_of_hasFDerivWithinAt hF.hasFDerivWithinAt hD]
  rw [CentreExt.clm_apply_pair] at H
  simpa only [one_mul,L] using H

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.6, U6): the third-u
radius centre jet is exactly Lambda/4, from frozen centre data,
the zero second-u centre trace, and the primitive radius equation. -/
theorem radius_thirdU_centre
    {D : Set (ℝ × ℝ)} {Lambda : ℝ} {O r phi : ℝ × ℝ → ℝ}
    {phiG : ℝ → ℝ} (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hd : HasCenterData D phiG O r phi)
    (hdiag : ∀ t, (t,t) ∈ D → UniqueDiffWithinAt ℝ {s : ℝ | (s,s) ∈ D} t)
    (hclosure : D ⊆ closure (interior D)) {t : ℝ} (hp : (t,t) ∈ D) :
    partialU D (partialU D (partialU D r)) (t,t) = Lambda/4 := by
  have hs2 : IsDoubleNullSolution 2 Lambda D O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have hz (s : ℝ) (hsp : (s,s) ∈ D) : partialU D (partialU D r) (s,s) = 0 :=
    radius_secondU_centre hs2 hd hdiag hclosure hsp
  have htan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
    ((contDiffOn_partialU (n := 1) (contDiffOn_partialU (n := 2) hr3 hs.2.1) hs.2.1).differentiableOn (by norm_num) _ hp)
    hz (hdiag t hp) (hs.2.1 _ hp) hp
  have hru : partialU D r (t,t) = -(1/2:ℝ) := by
    have htR := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
      (hr3.differentiableOn (by norm_num) _ hp)
      (fun s hsp => (hd.1 (s,s) hsp).2.mpr rfl) (hdiag t hp) (hs.2.1 _ hp) hp
    linarith only [htR,(hd.2 (t,t) hp rfl).1]
  have hw := (radius_secondU_transport_equation hs hclosure hp).2
  rw [(hd.1 (t,t) hp).2.mpr rfl,(hd.2 (t,t) hp rfl).2.2.2.2.1,hru] at hw
  linarith only [htan,hw]

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.8, U8): full frozen
logarithmic centre data determine the exact third-u log-lapse jet.
Only finite C3 solution regularity is used; neither a fourth lapse
derivative nor an independent third-u centre value is assumed. -/
theorem logLapse_thirdU_centre_logData
    {D : Set (ℝ × ℝ)} {Lambda c : ℝ} {O r phi : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hd : HasCenterData D (phiCenterLog c) O r phi)
    (hnegative : ∀ s, (s,s) ∈ D → s < 0)
    (hdiag : ∀ s, (s,s) ∈ D → UniqueDiffWithinAt ℝ {w : ℝ | (w,w) ∈ D} s)
    (hclosure : D ⊆ closure (interior D)) {t : ℝ} (hp : (t,t) ∈ D) :
    partialU D (partialU D (partialU D (fun q => Real.log (O q)))) (t,t) =
      -3*c^2/(4*t^3) := by
  let L := fun q => Real.log (O q)
  have ht : t < 0 := hnegative t hp
  have hL : ContDiffOn ℝ 3 L D := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hs2 : IsDoubleNullSolution 2 Lambda D O r phi :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  have htrace (s : ℝ) (hsp : (s,s) ∈ D) : partialU D (partialU D L) (s,s) = c^2/(4*s^2)-Lambda/2 :=
    logLapse_secondU_centre_logData hs2 hd hsp (hnegative s hsp) (hdiag s hsp) (hclosure hsp)
  have hg : HasDerivAt (fun s : ℝ => c^2/(4*s^2)-Lambda/2) (-c^2/(2*t^3)) t := by
    have H := ((((hasDerivAt_id t).inv ht.ne).pow 2).const_mul (c^2/4)).sub_const (Lambda/2)
    simp only [Pi.pow_apply,Pi.inv_apply,id_eq] at H
    convert H using 1
    · funext s
      simp only [div_eq_mul_inv,inv_pow]
      ring
    · norm_num
      field_simp
      ring
  have htanL := partials_sum_of_diagonal_trace
    ((contDiffOn_partialU (n := 1) (contDiffOn_partialU (n := 2) hL hs.2.1) hs.2.1).differentiableOn (by norm_num) _ hp)
    htrace hg (hdiag t hp) (hs.2.1 _ hp) hp
  have hphiTrace (s : ℝ) (hsp : (s,s) ∈ D) : partialU D phi (s,s) = -c/s/2 := by
    rw [(hd.2 (s,s) hsp rfl).2.2.1,GarfProv.phiCenterLog_deriv c (hnegative s hsp)]
  have hdphi : HasDerivAt (fun s : ℝ => -c/s/2) (c/(2*t^2)) t := by
    have H := ((hasDerivAt_id t).inv ht.ne).const_mul (-c/2)
    simp only [Pi.inv_apply,id_eq] at H
    convert H using 1
    · funext s
      ring
    · field_simp
  have htanP := partials_sum_of_diagonal_trace
    ((contDiffOn_partialU (n := 2) hs.2.2.2.2.1 hs.2.1).differentiableOn (by norm_num) _ hp)
    hphiTrace hdphi (hdiag t hp) (hs.2.1 _ hp) hp
  have hc := partialU_partialV_comm (hs.2.2.2.2.1.of_le (by norm_num)) hs.2.1 hp (hclosure hp)
  rw [← hc] at htanP
  have hw := lapse_secondU_transport_equation hs hclosure hp
  rw [(hd.2 (t,t) hp rfl).2.2.1,(hd.2 (t,t) hp rfl).2.2.2.1,
    GarfProv.phiCenterLog_deriv c ht,(hd.2 (t,t) hp rfl).2.2.2.2.2.1] at hw
  have hprod := congrArg (fun x : ℝ => (-c/t/2)*x) htanP
  change partialU D (partialU D (partialU D L)) (t,t) = _
  have hsum : partialU D (partialU D (partialU D L)) (t,t) =
      -c^2/(2*t^3)+(-c/t/2)*(c/(2*t^2)) := by
    dsimp only [L] at htanL ⊢
    nlinarith only [htanL,hw,hprod]
  rw [hsum]
  ring

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.8, U8): the prescribed
centre jet has the required U^-3 bound with coefficient one. -/
theorem logLapse_thirdU_centre_bound
    {D : Set (ℝ × ℝ)} {Lambda c : ℝ} {O r phi : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Lambda D O r phi)
    (hd : HasCenterData D (phiCenterLog c) O r phi)
    (hnegative : ∀ s, (s,s) ∈ D → s < 0)
    (hdiag : ∀ s, (s,s) ∈ D → UniqueDiffWithinAt ℝ {w : ℝ | (w,w) ∈ D} s)
    (hclosure : D ⊆ closure (interior D)) (hc : c^2 ≤ 1)
    {t : ℝ} (hp : (t,t) ∈ D) :
    |partialU D (partialU D (partialU D (fun q => Real.log (O q)))) (t,t)| ≤
      1/|t|^3 := by
  rw [logLapse_thirdU_centre_logData hs hd hnegative hdiag hclosure hp]
  have H : 3*c^2/(4*|t|^3) ≤ 1/|t|^3 := by
    calc
      _ = ((3/4:ℝ)*c^2)/|t|^3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [hc]) (by positivity)
  simpa only [abs_div,abs_mul,abs_pow,abs_neg,sq_abs,show |(3:ℝ)| = 3 by norm_num,show |(4:ℝ)| = 4 by norm_num] using H

end CriticalCollapse.RiEps
