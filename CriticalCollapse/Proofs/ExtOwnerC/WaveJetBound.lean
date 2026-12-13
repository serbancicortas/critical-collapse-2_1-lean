module

public import CriticalCollapse.Proofs.ExtOwnerC.WeightedJets

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P51E3-H4, analytic intermediate: all Leibniz sums up to order k have coefficient at most 2^k. -/
theorem weighted_product_jets {k n : ℕ} (hn : n ≤ k) {J : Set ℝ} {v : ℝ}
    {f g : ℝ → ℝ} {A B S R t : ℝ} (hJ : UniqueDiffOn ℝ J) (hv : v ∈ J)
    (hf : ContDiffOn ℝ n f J) (hg : ContDiffOn ℝ n g J)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hS : 0 ≤ S) (hR : 0 ≤ R) (ht : 0 ≤ t)
    (hfb : ∀ j ≤ n, |iteratedDerivWithin j f J v| ≤ A*S*t^j)
    (hgb : ∀ j ≤ n, |iteratedDerivWithin j g J v| ≤ B*R*t^j) :
    ∀ j ≤ n, |iteratedDerivWithin j (f*g) J v| ≤ (2^k*A*B)*(S*R)*t^j := by
  intro j hj
  have hp := Pa236.p52gPa_product_bound hJ hv
    (hf.of_le (by exact_mod_cast hj)) (hg.of_le (by exact_mod_cast hj)) ht
    (fun a ha => hfb a (ha.trans hj)) (fun a ha => hgb a (ha.trans hj))
  have hsum : (∑ a ∈ Finset.range (j+1), (j.choose a:ℝ)) = 2^j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [hsum] at hp
  have hpow : (2:ℝ)^j ≤ 2^k := pow_le_pow_right₀ (by norm_num) (hj.trans hn)
  calc
    _ ≤ 2^j*A*B*S*R*t^j := hp
    _ ≤ (2^k*A*B)*(S*R)*t^j := by nlinarith [mul_le_mul_of_nonneg_right hpow (show 0 ≤ A*B*S*R*t^j by positivity)]

/-- Graph node P51E3-H4, analytic intermediate: the actual five-factor wave source has the required weighted
jet bound. These factor estimates will be derived from BASE and the
lower mixed scalar orders in the node proof. -/
theorem wave_source_jet_bound {k n : ℕ} (hn : n ≤ k) {J : Set ℝ} {v : ℝ}
    {a b c d e : ℝ → ℝ} {C A R H x t : ℝ}
    (hJ : UniqueDiffOn ℝ J) (hv : v ∈ J)
    (ha : ContDiffOn ℝ n a J) (hb : ContDiffOn ℝ n b J)
    (hc : ContDiffOn ℝ n c J) (hd : ContDiffOn ℝ n d J) (he : ContDiffOn ℝ n e J)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hx : 0 < x) (ht : 0 ≤ t)
    (hab : ∀ j ≤ n, |iteratedDerivWithin j a J v| ≤ R*t^j)
    (hbb : ∀ j ≤ n, |iteratedDerivWithin j b J v| ≤ C*t*t^j)
    (hcb : ∀ j ≤ n, |iteratedDerivWithin j c J v| ≤ C*x*t*t^j)
    (hdb : ∀ j ≤ n, |iteratedDerivWithin j d J v| ≤ (H/x)*t^j)
    (heb : ∀ j ≤ n, |iteratedDerivWithin j e J v| ≤ (A/x)*t^j) :
    |iteratedDerivWithin n (fun y => (-1/2:ℝ)*((a*b+c*d)*e) y) J v| ≤
      (2^(2*k)*C*A*(R+H)/x)*t^(n+1) := by
  have hAB := weighted_product_jets hn hJ hv ha hb hR hC
    (by norm_num : (0:ℝ) ≤ 1) ht ht
    (by simpa only [mul_one] using hab) hbb
  have hCD := weighted_product_jets hn hJ hv hc hd hC hH
    (by positivity : 0 ≤ x*t) (by positivity : 0 ≤ x⁻¹) ht
    (by simpa only [mul_assoc] using hcb)
    (by simpa only [div_eq_mul_inv] using hdb)
  have hinner : ∀ j ≤ n, |iteratedDerivWithin j (a*b+c*d) J v| ≤
      (2^k*C*(R+H))*t*t^j := by
    intro j hj
    rw [iteratedDerivWithin_add (f := a*b) (g := c*d) hv hJ
      (((ha.mul hb).of_le (by exact_mod_cast hj)) v hv)
      (((hc.mul hd).of_le (by exact_mod_cast hj)) v hv)]
    calc
      _ ≤ |iteratedDerivWithin j (a*b) J v|+|iteratedDerivWithin j (c*d) J v| := abs_add_le _ _
      _ ≤ (2^k*R*C)*(1*t)*t^j+(2^k*C*H)*((x*t)*x⁻¹)*t^j := add_le_add (hAB j hj) (hCD j hj)
      _ = _ := by field_simp
  have hp := Pa236.p52gPa_product_bound hJ hv ((ha.mul hb).add (hc.mul hd)) he ht
    hinner (by simpa only [div_eq_mul_inv] using heb)
  have hsum : (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)) = 2^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hsum] at hp
  have hpow : (2:ℝ)^n ≤ 2^k := pow_le_pow_right₀ (by norm_num) hn
  have hfinal : |iteratedDerivWithin n ((a*b+c*d)*e) J v| ≤
      (2^(2*k)*C*A*(R+H)/x)*t^(n+1) := by
    calc
      _ ≤ 2^n*(2^k*C*(R+H))*A*t*x⁻¹*t^n := hp
      _ ≤ 2^k*(2^k*C*(R+H))*A*t*x⁻¹*t^n := by gcongr
      _ = _ := by rw [show 2*k = k+k by omega,pow_add,pow_succ]; ring
  rw [iteratedDerivWithin_const_mul_field,abs_mul]
  norm_num only [abs_div,abs_neg,abs_one,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hnonneg : 0 ≤ (2^(2*k)*C*A*(R+H)/x)*t^(n+1) := by positivity
  nlinarith [abs_nonneg (iteratedDerivWithin n ((a*b+c*d)*e) J v)]

/-- Graph nodes P51E3-MIX and P51E3-H4: below the regularity order the vertical derivative of partialU
is the same classical u-slice mixed jet, on the closed product domain. -/
theorem vertical_partialU_eq_mixed {I J : Set ℝ} {k b : ℕ}
    {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hb : b+1 ≤ k)
    (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (hD : UniqueDiffOn ℝ (I ×ˢ J))
    (hcl : I ×ˢ J ⊆ closure (interior (I ×ˢ J)))
    (hf : ContDiffOn ℝ k f (I ×ˢ J)) (hp : p ∈ I ×ˢ J) :
    iteratedDerivWithin b (fun V => partialU (I ×ˢ J) f (p.1,V)) J p.2 =
      Cm232.mixedV I (I ×ˢ J) b f p := by
  have htrace : ∀ V ∈ J, (p.1,V) ∈ I ×ˢ J := fun V hV => ⟨hp.1,hV⟩
  rw [← Bt233.iterate_partialV_trace (f := partialU (I ×ˢ J) f) hJ hD htrace b
    (Calc.contDiffOn_partialU hD (hf.of_le (by exact_mod_cast hb))) p.2 hp.2,
    Calc.iterate_partialV_partialU_comm hD hcl b (hf.of_le (by exact_mod_cast hb)) hp]
  exact (Cm232.mixedV_eq_partialU hI hD (hf.of_le (by exact_mod_cast hb)) hp).symm

end CriticalCollapse.ExtOwnerC
