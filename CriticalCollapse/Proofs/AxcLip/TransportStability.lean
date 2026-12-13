module

public import CriticalCollapse.Proofs.AxcLip.GeometryEstimates
public import CriticalCollapse.Proofs.AxcLip.TransportHelpers

@[expose] public section

namespace CriticalCollapse.AxcLip

open Set MeasureTheory Real AxcK3Verified

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 2, L.305):
all horizontal coefficient ratios on the ball are at most twice gamma. -/
theorem radius_Qratio_le {η a b γ : ℝ} (R : Radius η a b (1 / 50))
    (hγ : 0 ≤ γ) (hab : a / b ≤ γ) {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    radiusA η R.r z / radiusB η R.r z ≤ 2 * γ := by
  have hρ0 : 0 ≤ AxcK.axcRho (1 / 50) := by norm_num [AxcK.axcRho]
  have hρ2 : AxcK.axcRho (1 / 50) ≤ 2 := by norm_num [AxcK.axcRho]
  calc
    radiusA η R.r z / radiusB η R.r z ≤ AxcK.axcRho (1 / 50) * a / b :=
      (R.ratios_le hz).1
    _ = AxcK.axcRho (1 / 50) * (a / b) := by ring
    _ ≤ AxcK.axcRho (1 / 50) * γ := mul_le_mul_of_nonneg_left hab hρ0
    _ ≤ 2 * γ := mul_le_mul_of_nonneg_right hρ2 hγ

/-- Graph node GT-AXC#lipschitz (CTMAIN-ORDER §B.4 step 4, L.313-L.316):
the transport integral is Lipschitz in its radius and A coefficient.
The area and coefficient difference assumptions are the two reconstruction
estimates on L.309, not additional premises of the graph-node theorem.
This proof uses a sharper 6/5 comparability bound in the T1 and T2 terms. -/
theorem gtAxcLipschitz_transportQ_radius {η a b m γ M d : ℝ}
    (R S : Radius η a b (1 / 50)) (hm : 0 < m) (hmb : m ≤ b)
    (hγ : 1 ≤ γ) (hab : a / b ≤ γ) (hM : 0 ≤ M) (hd : 0 ≤ d)
    {p : ℝ × ℝ → ℝ} (hp : IsTransportField η p)
    (hpb : ∀ z ∈ quadrant η, |p z| ≤ M)
    (hΔr : ∀ z ∈ quadrant η, |R.r z - S.r z| ≤ z.1 * z.2 * d)
    (hΔA : ∀ z ∈ quadrant η, |radiusA η R.r z - radiusA η S.r z| ≤ z.1 * d)
    (z : Punctured η) :
    |transportQ η R.r p z - transportQ η S.r p z| ≤ 6 * γ * M * η * d / m := by
  let x := z.1.1
  let y := z.1.2
  let δ := η * d / m
  let C := M * d / b * Real.sqrt (R.r z.1)
  let K := (6 / 5) * δ
  let F := fun t : ℝ => radiusA η R.r (t, y) * p (t, y) /
    (2 * Real.sqrt (R.r (t, y)))
  let G := fun t : ℝ => radiusA η S.r (t, y) * p (t, y) /
    (2 * Real.sqrt (S.r (t, y)))
  let H := fun t : ℝ => radiusA η S.r (t, y) * M /
    (2 * Real.sqrt (S.r (t, y)))
  have hx : x ∈ Icc 0 η := z.2.1.1
  have hy : y ∈ Icc 0 η := z.2.1.2
  have hη : 0 ≤ η := R.eta_pos.le
  have hδ : 0 ≤ δ := div_nonneg (mul_nonneg R.eta_pos.le hd) hm.le
  have hK : 0 ≤ K := mul_nonneg (by norm_num) hδ
  have hγ0 : 0 ≤ γ := by linarith
  have hr := Real.sqrt_pos.mpr (R.pos z.2.1 z.2.2)
  have hs := Real.sqrt_pos.mpr (S.pos z.2.1 z.2.2)
  have hratioR := fun w hw => radius_Qratio_le R hγ0 hab (z := w) hw
  have hratioS := fun w hw => radius_Qratio_le S hγ0 hab (z := w) hw
  have hconst : IsTransportField η (fun _ : ℝ × ℝ => M) :=
    ⟨measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc),
      |M|, fun _ _ => le_rfl⟩
  have hF : IntervalIntegrable F volume 0 x :=
    (gtAxc_K1Q_of_bounds R hx hy z.2.2 hp
      (fun t ht => hpb (t, y) ⟨⟨ht.1, ht.2.trans hx.2⟩, hy⟩)
      (fun t ht => hratioR (t, y) ⟨⟨ht.1, ht.2.trans hx.2⟩, hy⟩)).1
  have hG : IntervalIntegrable G volume 0 x :=
    (gtAxc_K1Q_of_bounds S hx hy z.2.2 hp
      (fun t ht => hpb (t, y) ⟨⟨ht.1, ht.2.trans hx.2⟩, hy⟩)
      (fun t ht => hratioS (t, y) ⟨⟨ht.1, ht.2.trans hx.2⟩, hy⟩)).1
  have hH : IntervalIntegrable H volume 0 x :=
    (gtAxc_K1Q_of_bounds S hx hy z.2.2 hconst
      (fun _ _ => (abs_of_nonneg hM).le)
      (fun t ht => hratioS (t, y) ⟨⟨ht.1, ht.2.trans hx.2⟩, hy⟩)).1
  have hb : ∀ t ∈ Ioo 0 x, |F t - G t| ≤ C + K * H t := by
    intro t ht
    have htη : t ∈ Icc 0 η := ⟨ht.1.le, ht.2.le.trans hx.2⟩
    have hw : (t, y) ∈ quadrant η := ⟨htη, hy⟩
    have hn : (t, y) ≠ (0, 0) := fun he => ht.1.ne' (congrArg Prod.fst he)
    have hmono : R.r (t, y) ≤ R.r z.1 := by
      have hi := (R.increment_x htη hx ht.2.le hy).1
      have hpos : 0 ≤ (1 - (1 / 50 : ℝ)) * b * (x - t) := by
        exact mul_nonneg (mul_nonneg (by norm_num) R.b_pos.le) (sub_nonneg.mpr ht.2.le)
      linarith
    have hbt : b * t / 2 ≤ R.r (t, y) := by
      have hl := radius_half_linear R hw
      nlinarith [mul_nonneg R.a_pos.le hy.1]
    have h1 := coefficient_kernel_difference_le R.b_pos ht.1.le hd hM
      (R.pos hw hn) hbt hmono (hΔA _ hw) (hpb _ hw)
    have hrel := radius_difference_relative R S hm hmb hd hw (hΔr _ hw)
    have hinv := radius_inverse_sqrt_relative S R hw hn hδ
      (by simpa only [abs_sub_comm, min_comm] using hrel)
    have hinv' : Real.sqrt (S.r (t, y)) *
        |(Real.sqrt (R.r (t, y)))⁻¹ - (Real.sqrt (S.r (t, y)))⁻¹| ≤ K := by
      simpa only [abs_sub_comm] using hinv
    have h2 := inverse_kernel_difference_le (S.coefficients_pos hw).1.le hM hK
      (S.pos hw hn) (hpb _ hw) hinv'
    change |radiusA η R.r (t, y) * p (t, y) / (2 * Real.sqrt (R.r (t, y))) -
      radiusA η S.r (t, y) * p (t, y) / (2 * Real.sqrt (S.r (t, y)))| ≤ _
    rw [transport_kernel_sub]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hInt := intervalIntegral_difference_bound hx.1 hF hG hH hb
  have hHbound : (∫ t in (0 : ℝ)..x, H t) ≤ 2 * γ * M * Real.sqrt (S.r z.1) := by
    exact (le_abs_self _).trans
      (transportQ_integral_abs_le S hconst (by positivity) hM
        (fun _ _ => (abs_of_nonneg hM).le) hratioS z)
  have hInt' : |(∫ t in (0 : ℝ)..x, F t) - ∫ t in (0 : ℝ)..x, G t| ≤
      C * x + K * (2 * γ * M * Real.sqrt (S.r z.1)) :=
    hInt.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hHbound hK))
  have hFbound := transportQ_integral_abs_le R hp (by positivity) hM hpb hratioR z
  have hrelz := radius_difference_relative R S hm hmb hd z.2.1 (hΔr _ z.2.1)
  have hinvz := radius_inverse_sqrt_relative R S z.2.1 z.2.2 hδ hrelz
  have hrootratio : Real.sqrt (R.r z.1) ≤ (6 / 5) * Real.sqrt (S.r z.1) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hcomp := radius_comparable R S z.2.1
    have hsq := Real.sq_sqrt (S.nonneg z.2.1)
    nlinarith
  have hCbound : C * x / Real.sqrt (S.r z.1) ≤ (6 / 5) * M * δ := by
    have hxdiv : x / b ≤ η / m := by
      apply (div_le_div_iff₀ R.b_pos hm).2
      simpa only [mul_comm] using (mul_le_mul_of_nonneg_right hmb hx.1).trans
        (mul_le_mul_of_nonneg_left hx.2 R.b_pos.le)
    have hratio : Real.sqrt (R.r z.1) / Real.sqrt (S.r z.1) ≤ 6 / 5 :=
      (div_le_iff₀ hs).2 (by simpa [mul_comm] using hrootratio)
    calc
      C * x / Real.sqrt (S.r z.1) =
          (M * d) * (x / b) * (Real.sqrt (R.r z.1) / Real.sqrt (S.r z.1)) := by dsimp [C]; ring
      _ ≤ (M * d) * (η / m) * (6 / 5) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hxdiv (mul_nonneg hM hd)) hratio
          (div_nonneg (Real.sqrt_nonneg _) hs.le) (by positivity)
      _ = (6 / 5) * M * δ := by dsimp [δ]; ring
  have hT1 : |((Real.sqrt (R.r z.1))⁻¹ - (Real.sqrt (S.r z.1))⁻¹) *
      ∫ t in (0 : ℝ)..x, F t| ≤ (12 / 5) * γ * M * δ := by
    rw [abs_mul]
    calc
      _ ≤ |(Real.sqrt (R.r z.1))⁻¹ - (Real.sqrt (S.r z.1))⁻¹| *
          (2 * γ * M * Real.sqrt (R.r z.1)) :=
        mul_le_mul_of_nonneg_left hFbound (abs_nonneg _)
      _ = (2 * γ * M) * (Real.sqrt (R.r z.1) *
          |(Real.sqrt (R.r z.1))⁻¹ - (Real.sqrt (S.r z.1))⁻¹|) := by ring
      _ ≤ (2 * γ * M) * ((6 / 5) * δ) :=
        mul_le_mul_of_nonneg_left hinvz (by positivity)
      _ = _ := by ring
  have hT2 : |(Real.sqrt (S.r z.1))⁻¹ *
      ((∫ t in (0 : ℝ)..x, F t) - ∫ t in (0 : ℝ)..x, G t)| ≤
        (6 / 5) * M * δ + (12 / 5) * γ * M * δ := by
    rw [abs_mul, abs_inv, abs_of_pos hs, ← div_eq_inv_mul]
    calc
      _ ≤ (C * x + K * (2 * γ * M * Real.sqrt (S.r z.1))) /
          Real.sqrt (S.r z.1) := div_le_div_of_nonneg_right hInt' hs.le
      _ = C * x / Real.sqrt (S.r z.1) + (12 / 5) * γ * M * δ := by
        dsimp [K]
        field_simp
        ring
      _ ≤ _ := add_le_add hCbound le_rfl
  have he : transportQ η R.r p z - transportQ η S.r p z =
      ((Real.sqrt (R.r z.1))⁻¹ - (Real.sqrt (S.r z.1))⁻¹) *
        (∫ t in (0 : ℝ)..x, F t) +
      (Real.sqrt (S.r z.1))⁻¹ *
        ((∫ t in (0 : ℝ)..x, F t) - ∫ t in (0 : ℝ)..x, G t) := by
    dsimp [transportQ, F, G, x, y]
    ring
  rw [he]
  have h0 : 0 ≤ M * δ := mul_nonneg hM hδ
  have h1 := mul_le_mul_of_nonneg_right hγ h0
  calc
    _ ≤ |((Real.sqrt (R.r z.1))⁻¹ - (Real.sqrt (S.r z.1))⁻¹) *
        (∫ t in (0 : ℝ)..x, F t)| +
      |(Real.sqrt (S.r z.1))⁻¹ *
        ((∫ t in (0 : ℝ)..x, F t) - ∫ t in (0 : ℝ)..x, G t)| := abs_add_le _ _
    _ ≤ (12 / 5) * γ * M * δ + ((6 / 5) * M * δ + (12 / 5) * γ * M * δ) :=
      add_le_add hT1 hT2
    _ ≤ 6 * γ * M * δ := by nlinarith [h1]
    _ = 6 * γ * M * η * d / m := by dsimp [δ]; ring

end CriticalCollapse.AxcLip
