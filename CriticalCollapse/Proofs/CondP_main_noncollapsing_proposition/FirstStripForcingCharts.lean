module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FirstStripForcingWeights
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.DifferenceReadings
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.RegionIRadiusForcing

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Elem EpsChainB Geom LocRi191 NCData RrChainC Rrx294

set_option autoImplicit false

private theorem perturbPowerUpper {a ε x : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (he : ε ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioc (0:ℝ) 1) (ht : |uEps ε| ≤ x) :
    x^((1-ε)^2*a) ≤ 4*x^a := by
  have H := RiEps.epsilon_logWidth he.1 ht hx.2
  have hlog := Real.log_nonpos hx.1.le hx.2
  rw [abs_of_nonpos hlog] at H
  have h : a*(2-ε) ≤ 2 := by
    have := mul_le_mul_of_nonneg_right ha.2 (by linarith only [he.2] : 0 ≤ 2-ε)
    linarith only [this,he.1]
  have hs := mul_le_mul_of_nonneg_right h (mul_nonneg he.1.le (neg_nonneg.mpr hlog))
  have hc : Real.log x*((1-ε)^2*a) ≤ (Real.log 2 + Real.log 2) + Real.log x*a := by nlinarith only [H,hs]
  rw [Real.rpow_def_of_pos hx.1,Real.rpow_def_of_pos hx.1]
  have h := Real.exp_le_exp.mpr hc
  rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)] at h
  linarith only [h]

private theorem labelPowers {n : ℕ} (hn : 4 ≤ n) {v η : ℝ} (hv : v < 0) (hz : |v| ≤ 1) (hη : 0 ≤ η) :
    let a := (b0c n)^2
    let W := |b0Vchart n v|
    W^(2*(n:ℝ)-1) = |v|^a ∧ W^(2*(n:ℝ)-1-η) ≤ |v|^(a-η) := by
  intro a W
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 < 2*(n:ℝ) := by linarith
  have hv0 := abs_pos.mpr hv.ne
  have hW : W = |v|^(1/(2*(n:ℝ))) := by dsimp [W,b0Vchart]; rw [abs_neg,abs_of_pos (Real.rpow_pos_of_pos hv0 _)]
  have ha : a = (2*(n:ℝ)-1)/(2*(n:ℝ)) := b0c_sq_eq n hn
  rw [hW,← Real.rpow_mul hv0.le,← Real.rpow_mul hv0.le,ha]
  constructor
  · congr 1
    ring
  · apply Real.rpow_le_rpow_of_exponent_ge hv0 hz
    rw [one_div_mul_eq_div,(show (2*(n:ℝ)-1-η)/(2*(n:ℝ)) = (2*(n:ℝ)-1)/(2*(n:ℝ))-η/(2*(n:ℝ)) by ring)]
    linarith only [div_le_self hη (by linarith only [hnR] : 1 ≤ 2*(n:ℝ))]

private theorem jacobianRatio {n : ℕ} (hn : 4 ≤ n) {ε z : ℝ}
    (he : ε ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) :
    let a := (b0c n)^2
    let ae := (1-ε)^2*a
    let Je := ((1-ae)*z^(-ae))⁻¹
    let Jb := (2*(n:ℝ))*z^a
    Jb/Je ≤ 1+(4*(n:ℝ))*ε := by
  intro a ae Je Jb
  have ha := (b0Par_c_sq_mem n hn).1.2
  have ha0 : 0 ≤ a := sq_nonneg _
  have hsq : (1-ε)^2 ≤ 1 := by nlinarith only [mul_nonneg he.1.le (sub_nonneg.mpr he.2.le),he.1]
  have hdiff : ae ≤ a := mul_le_of_le_one_left ha0 hsq
  have hJ : Jb/Je = (2*(n:ℝ)*(1-ae))*z^(a-ae) := by
    dsimp only [Je,Jb]
    rw [div_inv_eq_mul,Real.rpow_sub hz.1, Real.rpow_neg hz.1.le]
    ring
  rw [hJ]
  have hbound := Real.rpow_le_one hz.1.le hz.2 (sub_nonneg.mpr hdiff)
  have hN : 0 < 2*(n:ℝ) := by
    have : (4:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnId : 2*(n:ℝ)*(1-a) = 1 := by
    dsimp only [a]; rw [b0Par_c_sq n hn]; field_simp
    ring
  have hd : a-ae ≤ 2*ε := by
    have hD : 2*ε-ε^2 ≤ 2*ε := by nlinarith only [sq_nonneg ε]
    have h1 := mul_le_mul_of_nonneg_left hD ha0
    have h2 := mul_le_mul_of_nonneg_right (show a ≤ 1 from ha.le) (by linarith only [he.1] : 0 ≤ 2*ε)
    dsimp only [ae]
    nlinarith only [h1,h2]
  have h := mul_le_of_le_one_right (mul_nonneg hN.le (sub_nonneg.mpr (hdiff.trans ha.le))) hbound
  nlinarith only [h,hnId,mul_le_mul_of_nonneg_left hd hN.le]

/-- Pointwise conversion of the audited difference rows into a signed bound
in the original paper coordinate. Both exact inverse Jacobians are retained
at the evaluation point, including the closed edges (L.2605–09). -/
theorem mainNoncollapsing_firstStripPhysicalForcing {n : ℕ} (hn : 4 ≤ n) {ε η u v C B : ℝ}
    (he : ε ∈ Ioo (0:ℝ) 1) (hu : u < 0) (hv : v < 0) (hx : |u| ≤ 1) (hz : |v| ≤ 1)
    (ht : |uEps ε| ≤ |u|) (hη : η ∈ Icc (0:ℝ) ((b0c n)^2))
    (hC : 0 ≤ C) (hB : 1 ≤ B) {Ob O Rb R vb ve : ℝ}
    (hOb : 0 < Ob) (hO : 0 < O) (hR : 0 ≤ R) (hvb : 0 < vb) (hve : 0 < ve) :
    let a := (b0c n)^2
    let ae := ((1-ε)*b0c n)^2
    let x := |u|
    let z := |v|
    let V := |b0Vchart n v|
    let J := 2*(n:ℝ)*V^(2*(n:ℝ)-1)
    let Je := ((1-ae)*z^(-ae))⁻¹
    let g := Ob / vb
    let ge := O / ve
    J*Ob ≤ B*x^a → Je*O ≤ (B/4)*x^ae → R ≤ B*x →
    g ≤ B*x^a/(x^(a+2)+V^(2*(n:ℝ)-1)) →
    |Je*ve-J*vb| ≤ C*ε*(V^(2*(n:ℝ)-1-η)+x^(a+2-η)) →
    |ge⁻¹-g⁻¹| ≤ C*ε*(|v/u|^(a-η)+x^(2-η)) →
    |R-Rb| ≤ C*ε*x^(a+2-η) →
    O*R-Ob*Rb ≤ ((4*(n:ℝ)*B^2+4*C*B^3+C*B)*ε*x^(a+1-4*η))*z^(-a) := by
  intro a ae x z V J Je g ge hO₀ hO₁ hr hG hD hI hRdiff
  have hx0 : 0 < x := abs_pos.mpr hu.ne
  have hz0 : 0 < z := abs_pos.mpr hv.ne
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have ha := (b0Par_c_sq_mem n hn).1
  have ha' : ae = (1-ε)^2*a := mul_pow _ _ _
  have hae : ae < 1 := by
    rw [ha']
    exact (mul_le_of_le_one_left (sq_nonneg _) (show (1-ε)^2 ≤ 1 by nlinarith only [he.1,mul_nonneg he.1.le (sub_nonneg.mpr he.2.le)])).trans_lt ha.2
  have hJe : 0 < Je := inv_pos.mpr (mul_pos (sub_pos.mpr hae) (Real.rpow_pos_of_pos hz0 _))
  have ⟨hV,hV'⟩ := labelPowers hn hv hz hη.1
  change V^(2*(n:ℝ)-1) = z^a at hV
  have hJ : J = (2*(n:ℝ))*z^a := by dsimp only [J]; rw [hV]
  have hJpos : 0 < J := by rw [hJ]; exact mul_pos (by linarith) (Real.rpow_pos_of_pos hz0 _)
  have rat : J/Je ≤ 1+(4*(n:ℝ))*ε := by rw [hJ]; dsimp only [Je]; rw [ha']; exact jacobianRatio hn he ⟨hz0,hz⟩
  have hupper := perturbPowerUpper (a := a) ⟨sq_nonneg _,ha.2.le⟩ he ⟨hx0,hx⟩ ht
  rw [ha'] at hO₁
  have hE : Je*O ≤ B*x^a := by
    have h := mul_le_mul_of_nonneg_left hupper (by linarith only [hB] : 0 ≤ B/4)
    linarith only [hO₁,h]
  rw [hV] at hG
  rw [abs_div] at hI
  have H := mainNoncollapsing_firstStripPairedForcing ⟨hx0,hx⟩ ⟨hz0,hz⟩
    (by linarith only [ha.1] : 2/3 ≤ a) hη he.1.le (by linarith : 0 ≤ 4*(n:ℝ))
    hC hB (mul_pos hJpos hOb).le (mul_pos hJe hO).le hR (div_pos hOb hvb) (div_pos hO hve)
    (show J*vb = (J*Ob)/g by dsimp [g]; field_simp)
    (show Je*ve = (Je*O)/ge by dsimp [ge]; field_simp)
    rat hO₀ hE hr hG (hD.trans (mul_le_mul_of_nonneg_left (add_le_add hV' le_rfl) (mul_nonneg hC he.1.le))) hI hRdiff
  let Q := (4*(n:ℝ)*B^2+4*C*B^3+C*B)*ε*x^(a+1-4*η)
  have H' : J*(O*R-Ob*Rb) ≤ Q := by
    convert H using 1
    field_simp
  have hpos : 0 ≤ Q := by
    have he0 := he.1
    dsimp [Q]
    positivity
  have hsmall : z^a ≤ J := by rw [hJ]; exact le_mul_of_one_le_left (Real.rpow_nonneg hz0.le _) (by linarith)
  rw [Real.rpow_neg hz0.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hz0 _)]
  by_cases h : O*R-Ob*Rb ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg h (Real.rpow_nonneg hz0.le _)).trans hpos
  · simpa only [mul_comm (O*R-Ob*Rb) _] using (mul_le_mul_of_nonneg_left hsmall (le_of_not_ge h)).trans (by simpa only [mul_comm J _] using H')

end CriticalCollapse.Cond
