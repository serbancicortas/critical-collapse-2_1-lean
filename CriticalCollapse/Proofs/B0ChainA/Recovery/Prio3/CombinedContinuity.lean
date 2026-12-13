module

public import CriticalCollapse.Proofs.RiiOwnerC.LapseSecondContinuity

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set MeasureTheory RiiOwnerC

/-- Integrable corner domination for the cancelled lapse source at paper
L.1813. The same exponent -7/8 works at n=4 and all higher orders. -/
theorem combinedThird_kernel_majorant (N : ℝ) (hN : 4 ≤ N)
    {X Y m K : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hY : 0 < Y)
    (hm : 0 < m) (hmX : m ≤ X) (hK : 0 < K)
    (hcurve : Y ≤ K*m^((6*N-1)/(4*N^2))) :
    let q := (2*N-1)/(2*N); let beta := (6*N-1)/(4*N^2);
    X^(3*q+2)+Y^(N-2)*m^(-1/2:ℝ)+X^(-3/2:ℝ)*Y^(N-2)+X^(beta-3/2)*Y^(N-3) ≤
      4*(1+K)^(2*N)*X^(-7/8:ℝ) := by
  intro q beta
  have hq : 0 ≤ q := by dsimp [q]; exact div_nonneg (by linarith) (by positivity)
  have hbeta : 0 < beta := by dsimp [beta]; exact div_pos (by linarith) (by positivity)
  have hmargin : 5/8 ≤ beta*(N-2) := by
    have he : beta*(N-2)-5/8=(7*(N-4)^2+30*(N-4)+12)/(8*N^2) := by
      dsimp [beta]
      field_simp
      ring
    have hz : 0 ≤ N-4 := by linarith
    have H : 0 ≤ (7*(N-4)^2+30*(N-4)+12)/(8*N^2) := by positivity
    linarith only [he,H]
  have e0 := monomial_le_common (a:=3*q+2) (b:=0) (d:=0)
    (A:=(-7/8:ℝ)) (B:=0) (D:=0) (L:=2*N)
    hX hX1 hY hm hmX hK hcurve (by norm_num) (by norm_num)
    (by linarith only [hq]) (by linarith)
  have e1 := monomial_le_common (a:=0) (b:=N-2) (d:=(-1/2:ℝ))
    (A:=(-7/8:ℝ)) (B:=0) (D:=0) (L:=2*N)
    hX hX1 hY hm hmX hK hcurve (by linarith)
    (by linarith only [hmargin]) (by linarith only [hmargin]) (by linarith)
  have e2 := monomial_le_common (a:=(-3/2:ℝ)) (b:=N-2) (d:=0)
    (A:=(-7/8:ℝ)) (B:=0) (D:=0) (L:=2*N)
    hX hX1 hY hm hmX hK hcurve (by linarith)
    (by linarith only [hmargin]) (by linarith only [hmargin]) (by linarith)
  have e3 := monomial_le_common (a:=beta-3/2) (b:=N-3) (d:=0)
    (A:=(-7/8:ℝ)) (B:=0) (D:=0) (L:=2*N)
    hX hX1 hY hm hmX hK hcurve (by linarith)
    (by nlinarith only [hbeta,mul_nonneg hbeta.le (by linarith : 0 ≤ N-3)])
    (by nlinarith only [hmargin]) (by linarith)
  simp only [Real.rpow_zero,mul_one,one_mul] at e0 e1 e2 e3
  linarith only [e0,e1,e2,e3]

/-- Joint extension of the literal cancelled-source integral at paper
L.1813. Actual-field producers must supply the four-kernel bound and a
continuous source extension; these are explicit analytic inputs here. -/
theorem combinedThird_integral_extension {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn K C : ℝ} (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0)
    (huIn : uIn ∈ Ico (-1:ℝ) 0) (hK : 0 < K) (hC : 0 ≤ C)
    {g G : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (he : EqOn G g (regionIIV n c Λ uIn))
    (hbound : ∀ p ∈ regionIIV n c Λ uIn,
      let X := |p.1|; let Y := |p.2|; let m := |uCurve c Λ (-|p.2|^(2*n))|;
      let beta := (6*(n:ℝ)-1)/(4*(n:ℝ)^2);
      |g p| ≤ C*(X^(3*c^2+2)+Y^((n:ℝ)-2)*m^(-1/2:ℝ)+
        X^(-3/2:ℝ)*Y^((n:ℝ)-2)+X^(beta-3/2)*Y^((n:ℝ)-3)))
    (hcurve : ∀ p ∈ regionIIV n c Λ uIn,
      |p.2| ≤ K*|uCurve c Λ (-|p.2|^(2*n))|^((6*(n:ℝ)-1)/(4*(n:ℝ)^2))) :
    ∃ I : ℝ × ℝ → ℝ, ContinuousOn I (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn I (fun p => ∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1, g (t,p.2)) (regionIIV n c Λ uIn) := by
  let M := C*4*(1+K)^(2*(n:ℝ))
  have hgeom := Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)
  have hbd : ∀ p ∈ regionIIV n c Λ uIn, ‖G p‖ ≤ M*|p.1|^(-7/8:ℝ) := by
    intro p hp
    obtain ⟨hX,hX1,hY,hm,hmX,_⟩ := hgeom.2 c hc uIn huIn p hp
    have H := hbound p hp
    dsimp only at H
    have HW := combinedThird_kernel_majorant (n:ℝ) (by exact_mod_cast hn)
      hX hX1 hY hm hmX hK (hcurve p hp)
    simp only [← hc] at HW
    rw [he hp,Real.norm_eq_abs]
    simpa only [M,mul_assoc] using H.trans (mul_le_mul_of_nonneg_left HW hC)
  have hneg : ∀ p ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn, p.1 < 0 := by
    intro p hp
    rcases hp with hp | hp
    · exact ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).2.1
    · exact hp.2.1
  have hpow : ContinuousOn (fun p : ℝ × ℝ => M*|p.1|^(-7/8:ℝ))
      (regionIIV n c Λ uIn ∪ coneC0Minus uIn) :=
    (continuous_fst.abs.continuousOn.rpow_const
      (fun p hp => Or.inl (abs_pos.mpr (hneg p hp).ne).ne')).const_mul M
  have hbdQ := RiiOwnerB.regionII_boundary_le hn hc hΛ hG.norm hpow hbd
  have hi : IntervalIntegrable (fun t : ℝ => (-t)^(-7/8:ℝ)) volume uIn 0 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simpa only [neg_zero,neg_neg] using
      (intervalIntegral.intervalIntegrable_rpow' (a := -uIn) (b := 0) (by norm_num : (-1:ℝ)< -7/8))
  have hbi : IntegrableOn (fun t : ℝ => M*|t|^(-7/8:ℝ)) (Ioo uIn 0) := by
    have H : IntegrableOn (fun t : ℝ => M*(-t)^(-7/8:ℝ)) (Ioo uIn 0) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le huIn.2.le).mp hi).const_mul M
    apply H.congr_fun _ measurableSet_Ioo
    intro t ht
    dsimp only
    rw [abs_of_neg ht.2]
  refine ⟨fun p => -(∫ t in p.1..uCurve c Λ (-|p.2|^(2*n)), G (t,p.2)),
    (RiiOwnerB.regionII_moving_integral_continuous hn hc hΛ hG hbdQ hbi).neg,?_⟩
  intro p hp
  dsimp only
  rw [← intervalIntegral.integral_symm]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_ge (RiiOwnerB.regionIIV_horizontal hn hc hΛ hp).1] at ht
  exact he ((RiiOwnerB.regionIIV_horizontal hn hc hΛ hp).2 t ht)

end CriticalCollapse.B0ChainARecovery.Prio3
