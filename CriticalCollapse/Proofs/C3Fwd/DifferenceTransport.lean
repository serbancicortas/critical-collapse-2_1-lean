module

public import CriticalCollapse.Proofs.P51x289.TopTransport
public import CriticalCollapse.Proofs.Pa236.Radius

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set

/-- Graph node P53G-DPRE, analytic helper for D1 and D3
: a vanishing edge and a linearly vanishing
within-interval derivative give a quadratic V gain. This is a helper,
not a claim that the full D-PRE node has been instantiated. -/
theorem p53gDpre_quadratic_increment {T A V : ℝ} {f df : ℝ → ℝ}
    (hA : 0 ≤ A) (hV : V ∈ Icc 0 T)
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (df t) (Icc 0 T) t)
    (hzero : f 0 = 0) (hbound : ∀ t ∈ Icc 0 T, |df t| ≤ A*t) :
    |f V| ≤ A*V^2 := by
  have hsub : Icc 0 V ⊆ Icc 0 T := Icc_subset_Icc le_rfl hV.2
  have hd : ∀ t ∈ Icc 0 V, HasDerivWithinAt f (df t) (Icc 0 V) t :=
    fun t ht => (hf t (hsub ht)).mono hsub
  have hb : ∀ t ∈ Icc 0 V, ‖df t‖ ≤ A*V := by
    intro t ht
    exact (hbound t (hsub ht)).trans (mul_le_mul_of_nonneg_left ht.2 hA)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (convex_Icc 0 V) (show V ∈ Icc 0 V from ⟨hV.1,le_rfl⟩)
    (show 0 ∈ Icc 0 V from ⟨le_rfl,hV.1⟩)
  simpa only [hzero,sub_zero,zero_sub,abs_neg,Real.norm_eq_abs,abs_of_nonneg hV.1,
    mul_assoc,pow_two] using h

/-- Graph node P53G-PSI, analytic transport helper
: the source radius integrating factor and zero
outgoing datum preserve the full power, including the factor V. All
derivatives are within the closed u interval. The source-family
coefficient and residual instantiation is a separate obligation. -/
theorem p53gPsi_zero_edge_transport {u b A V q : ℝ}
    {r dr g dg f : ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (hA : 0 ≤ A) (hV : 0 ≤ V) (hq : 1 ≤ q)
    (hr : ∀ s ∈ Icc u b, HasDerivWithinAt r (dr s) (Icc u b) s)
    (hg : ∀ s ∈ Icc u b, HasDerivWithinAt g (dg s) (Icc u b) s)
    (hrlo : ∀ s ∈ Icc u b, |s|/4 ≤ r s)
    (hrhi : ∀ s ∈ Icc u b, r s ≤ |s|)
    (hforce : ∀ s ∈ Icc u b, |f s| ≤ A*V*|s|^(q-1))
    (heq : ∀ s ∈ Icc u b, 2*dg s+(dr s/r s)*g s = f s)
    (hzero : g b = 0) :
    |g u| ≤ A*V*|u|^q := by
  simpa only [hzero,abs_zero,mul_zero,zero_add] using
    P51x289.radius_transport_bound hub hb (mul_nonneg hA hV) hq
      hr hg hrlo hrhi hforce heq

/-- Graph node P53G-DTOP, edge comparison helper
: PSI-prime at u=-epsilon has exactly the
epsilon^chi factor required by D-TOP when chi+q <= beta. The constant
is fixed before epsilon, V and the observation point. -/
theorem p53gDtop_edge_power {ε x χ q β B V : ℝ}
    (hε : 0 < ε) (hεx : ε ≤ x) (hx1 : x ≤ 1)
    (hq : 0 ≤ q) (hβ : χ+q ≤ β) (hB : 0 ≤ B) (hV : 0 ≤ V) :
    B*V*ε^β ≤ B*ε^χ*V*x^q := by
  have hx : 0 < x := hε.trans_le hεx
  have hb0 : 0 ≤ β-χ := by linarith only [hq,hβ]
  have he : ε^β = ε^χ*ε^(β-χ) := by
    rw [← Real.rpow_add hε]
    congr 1
    ring
  have hp : ε^(β-χ) ≤ x^q :=
    (Real.rpow_le_rpow hε.le hεx hb0).trans
      (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith only [hβ]))
  rw [he]
  have h := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ B*V*ε^χ by positivity)
  convert h using 1 <;> ring

/-- Graph node P53G-DTOP, top transport helper
: PSI-prime's outgoing estimate plus the source
commuted transport residual give the exact top difference rate. The
coefficient is 2B+A, independent of epsilon and delta. This helper does
not assume that the source commutator bounds have already been proved. -/
theorem p53gDtop_transport {u ε A B V χ q β : ℝ}
    {r dr g dg f : ℝ → ℝ}
    (hε : 0 < ε) (huε : u ≤ -ε) (hu1 : |u| ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hq : 1 ≤ q) (hβ : χ+q ≤ β)
    (hr : ∀ s ∈ Icc u (-ε), HasDerivWithinAt r (dr s) (Icc u (-ε)) s)
    (hg : ∀ s ∈ Icc u (-ε), HasDerivWithinAt g (dg s) (Icc u (-ε)) s)
    (hrlo : ∀ s ∈ Icc u (-ε), |s|/4 ≤ r s)
    (hrhi : ∀ s ∈ Icc u (-ε), r s ≤ |s|)
    (hforce : ∀ s ∈ Icc u (-ε), |f s| ≤ A*ε^χ*V*|s|^(q-1))
    (heq : ∀ s ∈ Icc u (-ε), 2*dg s+(dr s/r s)*g s = f s)
    (hedge : |g (-ε)| ≤ B*V*ε^β) :
    |g u| ≤ (2*B+A)*ε^χ*V*|u|^q := by
  have hu : u < 0 := huε.trans_lt (neg_neg_of_pos hε)
  have hεu : ε ≤ |u| := by rw [abs_of_neg hu]; linarith only [huε]
  have hpower := p53gDtop_edge_power hε hεu hu1 (by linarith only [hq]) hβ hB hV
  have ht := P51x289.radius_transport_bound huε (neg_neg_of_pos hε)
    (by positivity : 0 ≤ A*ε^χ*V) hq hr hg hrlo hrhi hforce heq
  nlinarith

/-- Graph node P53G-DHO, analytic helper for its top log-lapse
: the outgoing top-order edge has no V factor.
The residual integration and power comparison give the required bound,
with a constant independent of epsilon and the observation point. -/
theorem p53gDho_lapse_transport {u ε A B V χ q η : ℝ}
    {g dg : ℝ → ℝ}
    (hε : 0 < ε) (huε : u ≤ -ε) (hu1 : |u| ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hV : V ∈ Icc 0 1)
    (hq : 0 ≤ q-χ) (hp : 1 ≤ q+η) (hη : 0 ≤ η+χ)
    (hg : ∀ s ∈ Icc u (-ε), HasDerivWithinAt g (dg s) (Icc u (-ε)) s)
    (hforce : ∀ s ∈ Icc u (-ε), |dg s| ≤ A*ε^χ*V*|s|^(q+η-1))
    (hedge : |g (-ε)| ≤ B*ε^q) :
    |g u| ≤ (A+B)*ε^χ*|u|^(q-χ) := by
  have hu : u < 0 := huε.trans_lt (neg_neg_of_pos hε)
  have hx : 0 < |u| := abs_pos.mpr hu.ne
  have hV0 : 0 ≤ V := hV.1
  have hεu : ε ≤ |u| := by rw [abs_of_neg hu]; linarith only [huε]
  have hpower := p53gDtop_edge_power hε hεu hu1 hq
    (show χ+(q-χ) ≤ q by linarith) hB (show 0 ≤ (1:ℝ) by norm_num)
  simp only [mul_one] at hpower
  have hb : ∀ s ∈ Icc u (-ε), ‖dg s‖ ≤ A*ε^χ*V*|u|^(q+η-1) := by
    intro s hs
    have hs0 : s < 0 := hs.2.trans_lt (neg_neg_of_pos hε)
    have hsu : |s| ≤ |u| := by
      rw [abs_of_neg hs0,abs_of_neg hu]
      linarith only [hs.1]
    exact (hforce s hs).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg s) hsu (by linarith only [hp])) (by positivity))
  have hvariation := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hb
    (convex_Icc u (-ε)) (show u ∈ Icc u (-ε) from ⟨le_rfl,huε⟩)
    (show -ε ∈ Icc u (-ε) from ⟨huε,le_rfl⟩)
  have hlen : |(-ε)-u| ≤ |u| := by
    rw [abs_of_nonneg (by linarith only [huε]),abs_of_neg hu]
    linarith only [hε]
  have hpow : |u|^(q+η-1)*|u| = |u|^(q+η) := by
    rw [← Real.rpow_add_one hx.ne']
    congr 1
    ring
  have hint : |g u-g (-ε)| ≤ A*ε^χ*V*|u|^(q+η) := by
    have hv := hvariation.trans (mul_le_mul_of_nonneg_left hlen
      (by positivity : 0 ≤ A*ε^χ*V*|u|^(q+η-1)))
    rw [Real.norm_eq_abs,abs_sub_comm] at hv
    calc
      _ ≤ A*ε^χ*V*|u|^(q+η-1)*|u| := hv
      _ = _ := by
        rw [show A*ε^χ*V*|u|^(q+η-1)*|u| =
          (A*ε^χ*V)*(|u|^(q+η-1)*|u|) by ring,hpow]
  have hreduce : |u|^(q+η) ≤ |u|^(q-χ) :=
    Real.rpow_le_rpow_of_exponent_ge hx hu1 (by linarith only [hη])
  have hint' : |g u-g (-ε)| ≤ A*ε^χ*|u|^(q-χ) := by
    calc
      _ ≤ A*ε^χ*V*|u|^(q+η) := hint
      _ ≤ A*ε^χ*1*|u|^(q+η) := by gcongr; exact hV.2
      _ ≤ A*ε^χ*|u|^(q-χ) := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hreduce (show 0 ≤ A*ε^χ by positivity)
  have htri : |g u| ≤ |g u-g (-ε)|+|g (-ε)| := by
    simpa only [sub_add_cancel] using abs_add_le (g u-g (-ε)) (g (-ε))
  nlinarith

end CriticalCollapse.C3Fwd
