module

public import CriticalCollapse.Proofs.RiiOwnerC.LapseSecondMajorant
public import CriticalCollapse.Proofs.RiiOwnerB.BoundaryBounds

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory

/-- Dominated-continuity assembly for #lapse-second-derivatives, arXiv v1 L.1813:
the integrable corner majorant extends the moving integral jointly through V=0.
The integrand itself may be unbounded at the excluded vertex. -/
theorem lapseSecond_integral_continuous_extension {n : ℕ} (hn : 4 ≤ n)
    {c Λ uIn K C : ℝ} (hc : c^2 = (2*(n:ℝ)-1)/(2*n)) (hΛ : Λ < 0)
    (huIn : uIn ∈ Ico (-1:ℝ) 0) (hK : 0 < K) (hC : 0 ≤ C)
    {g G : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (he : EqOn G g (regionIIV n c Λ uIn))
    (hbound : ∀ p ∈ regionIIV n c Λ uIn,
      let X := |p.1|; let Y := |p.2|;
      let m := |uCurve c Λ (-|p.2|^(2*n))|;
      |g p| ≤ C*(X^(2*c^2+1)+X^(c^2)*Y^((n:ℝ)-1)*m^(-1/2:ℝ)+
        X^(-2:ℝ)*Y^(2*(n:ℝ)-2)+2*X^(c^2-1/2)*Y^((n:ℝ)-1)+X^(-3/2:ℝ)*Y^((n:ℝ)-2)))
    (hcurve : ∀ p ∈ regionIIV n c Λ uIn,
      |p.2| ≤ K*|uCurve c Λ (-|p.2|^(2*n))|^((6*(n:ℝ)-1)/(4*(n:ℝ)^2))) :
    ∃ I : ℝ × ℝ → ℝ,
      ContinuousOn I (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn I (fun p => ∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1, g (t,p.2))
        (regionIIV n c Λ uIn) := by
  let M := C*6*(1+K)^(2*(n:ℝ))
  have hgeom := Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)
  have hbd : ∀ p ∈ regionIIV n c Λ uIn, ‖G p‖ ≤ M*|p.1|^(-7/8:ℝ) := by
    intro p hp
    obtain ⟨hX,hX1,hY,hm,hmX,_⟩ := hgeom.2 c hc uIn huIn p hp
    have H := hbound p hp
    dsimp only at H
    rw [hc] at H
    have hki := lapseSecond_kernel_majorant (n:ℝ) (by exact_mod_cast hn)
      hX hX1 hY hm hmX hK (hcurve p hp)
    rw [he hp,Real.norm_eq_abs]
    have HH := H.trans (mul_le_mul_of_nonneg_left hki hC)
    simpa only [M,mul_assoc] using HH
  have hneg : ∀ p ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn, p.1 < 0 := by
    intro p hp
    rcases hp with hp | hp
    · exact ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).2.1
    · exact hp.2.1
  have hpow : ContinuousOn (fun p : ℝ × ℝ => M*|p.1|^(-7/8:ℝ))
      (regionIIV n c Λ uIn ∪ coneC0Minus uIn) :=
    ((continuous_abs.comp continuous_fst).continuousOn.rpow_const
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

end CriticalCollapse.RiiOwnerC
