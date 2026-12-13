module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.BackgroundSeam
public import CriticalCollapse.Proofs.Prio10.StandingFirstStripBackground
public import CriticalCollapse.Proofs.RrChainE.FirstStripTriangle
public import CriticalCollapse.Proofs.BdFam.SourceRegularity
public import CriticalCollapse.Proofs.BdFam.NphiCalculus
public import CriticalCollapse.Proofs.BdFam.Gammabar
import CriticalCollapse.Proofs.RiEps.EpsilonOrder
import CriticalCollapse.Proofs.MiscBGB.SourceSeam

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem B0 B0x287 NCData Rrx294 Gt36 BdFam MiscBGB

private theorem curveWidthMoments {n : ℕ} (hn : 4 ≤ n) {c x y K : ℝ}
    (hc : c^2 = 1-1/(2*(n:ℝ))) (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 ≤ y)
    (hK : 0 ≤ K) (hw : y ≤ K*x^((c^2+2)/(2*(n:ℝ)))) :
    y*x^(c^2+1) ≤ K*x^2 ∧
    y*x^(c^2) + y^n*x^(-3/2:ℝ) + y^(2*n)*x^(-2:ℝ) ≤
      (K + K^n + K^(2*n))*x^(1-alphaC c) := by
  let a := c^2
  let b := (a+2)/(2*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have ha : 7/8 ≤ a := by
    dsimp only [a]
    rw [hc]
    have hi : 1/(2*(n:ℝ)) ≤ 1/8 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    linarith
  have ha1 : a ≤ 1 := by dsimp [a]; rw [hc]; linarith only [show (0:ℝ) ≤ 1/(2*(n:ℝ)) by positivity]
  have hb : 0 ≤ b := by dsimp [b,a]; positivity
  have hα : 1-alphaC c ≤ -(1/2:ℝ) := by
    change 1-a*(a+1) ≤ _
    nlinarith only [ha, mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a+7/8 by dsimp [a]; positivity)]
  have hpow (j : ℕ) (d z : ℝ) (h : z ≤ b*(j:ℝ)+d) :
      y^j*x^d ≤ K^j*x^z := by
    calc
      _ ≤ (K*x^b)^j*x^d := by gcongr
      _ = K^j * x^(b*(j:ℝ)+d) := by
        rw [mul_pow,mul_assoc,← Real.rpow_natCast (x^b),← Real.rpow_mul hx.le,← Real.rpow_add hx]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 h) (pow_nonneg hK _)
  have hba : 2 ≤ b+a+1 := by
    have hi : 1/(2*(n:ℝ)) ≤ b := by
      dsimp [b]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    change a = 1-1/(2*(n:ℝ)) at hc
    linarith
  have hbn : b*(n:ℝ) = (a+2)/2 := by dsimp [b]; field_simp
  constructor
  · simpa only [pow_one,Nat.cast_one,mul_one,Real.rpow_two] using
      hpow 1 (a+1) 2 (by simpa only [Nat.cast_one,mul_one] using (show 2 ≤ b+(a+1) by linarith))
  · rw [add_mul,add_mul]
    apply add_le_add (add_le_add _ _) _
    · simpa only [pow_one] using hpow 1 a (1-alphaC c) (by rw [Nat.cast_one,mul_one]; linarith)
    · apply hpow; rw [hbn]; linarith
    · apply hpow
      rw [Nat.cast_mul,Nat.cast_ofNat,show b*(2*(n:ℝ)) = 2*(b*(n:ℝ)) by ring,hbn]
      linarith

/-- Between the moving matching curve and the physical seam, the variation
of the standing background's two incoming derivatives has the powers of
L.2617 and L.2620 before the epsilon loss. Both derivatives are read on
the complete negative paper carrier. -/
theorem regionIIEpsilonPart2_backgroundIncomingVariation {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ob rb φb,
    let P := b0P n uIn V₀
    let D := b0D uIn
    let r := rb ∘ toUV n
    let φ := φb ∘ toUV n
    let c := b0c n
    IsDoubleNullSolution 3 Λ P Ob rb φb →
    (∀ p ∈ P, 0 < partialV P rb p) →
    HasCenterData D (phiCenterLog c) (paperLapse n Ob) r φ →
    ∀ ε ∈ Ioo 0 (min e (eps1 uIn)), ∀ u ∈ Icc uIn (uEps ε),
      let a := vCurveEps c Λ ε u
      let s := epsilonSeam c Λ ε
      |bondiGammabar D r (u,s)-bondiGammabar D r (u,a)| ≤ C*|u|^2 ∧
      |partialU D φ (u,s)-partialU D φ (u,a)| ≤ C*|u|^(1-alphaC c) := by
  obtain ⟨UB,hUB,_,e,he,he16,B,hB,bg⟩ := Prio10.bd_firstStrip_standing_background hn hΛ
  obtain ⟨UG,hUG,geo⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  obtain ⟨_,_,K,hK,width⟩ := RrChainE.rr64c1_prescribedCurveWidth hn hΛ
  let A := max B 1
  have hA : 0 < A := hB.trans_le (le_max_left _ _)
  let C₁ := |Λ| *A*K
  let C₂ := (A^2*3)*(K+K^n+K^(2*n))
  refine ⟨min UB UG,lt_min hUB hUG.1,e,he,max C₁ C₂,
    (show 0 < C₂ by dsimp [C₂]; positivity).trans_le (le_max_right _ _),?_⟩
  intro uIn hu V₀ hV Ob rb φb P D r φ c hs hpos hCen ε hε u hi a s
  have huG : uIn ∈ Ico (-UG) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  have h16 := (hε.2.trans_le (min_le_left _ _)).trans_le he16
  have heIn := hε.2.trans_le (min_le_right _ _)
  obtain ⟨hut,wider,_⟩ := geo c (b0c_sq_eq n hn) uIn huG ε ⟨hε.1,lt_min h16 heIn⟩
  have hc : cEps c ε ≠ 0 := mul_ne_zero (by linarith only [h16]) (b0Par_c_pos n hn).ne'
  have ht := uEps_neg hε.1
  have hu0 := hi.2.trans_lt ht
  have hua := wider u hi
  have has : a ≤ s := epsilon_curve_monotone hΛ hc hu0 ht hi.2
  have hs0 : s < 0 := vCurveEps_neg c Λ ε _ hΛ hc ht
  let l := b0Vchart n a
  let b := b0Vchart n s
  let x := |u|
  have hx : 0 < x := abs_pos.mpr hu0.ne
  have hu1 : -1 ≤ u := by linarith only [huG.1,hUG.2,hi.1]
  have hx1 : x ≤ 1 := by dsimp only [x]; rw [abs_of_neg hu0]; linarith
  have hn1 : 1 ≤ n := by omega
  have hb : b < 0 := b0Vchart_neg hs0
  have hlb : l ≤ b := (b0Vchart_le_iff hn1 (has.trans_lt hs0) hs0).2 has
  let S := firstStripCommonDomain n c Λ ε uIn
  obtain ⟨hUD,hcl⟩ := firstStripCommonDomain_geometry hn (b0Par_c_sq n hn) hΛ hε.1 h16.le hut
  have hSP : S ⊆ P := by
    rintro _ ⟨q,hq,rfl⟩
    have hd : q ∈ D := ⟨hq.1.1,(wider q.1 hq.1).le.trans hq.2.1,hq.2.2.trans_lt hs0⟩
    have him : toUV n q ∈ toUV n '' b0D uIn := ⟨q,hd,rfl⟩
    rw [toUV_image_b0D hn1] at him
    exact ⟨him.1,him.2.1,him.2.2.1,him.2.2.2.le.trans hV.le⟩
  have sol := Model2.isDoubleNullSolution_mono hs hSP hUD
  have seg z (hz : z ∈ Icc l b) : (u,z) ∈ S :=
    (firstStripCommonDomain_iff hn1 hΛ hε.1 hc _).2 ⟨hi,hz⟩
  have rows := (bg uIn ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩ V₀ hV hs hCen
    ε hε.1 (hε.2.le.trans (min_le_left _ _)) heIn).1
  have regG : ContDiffOn ℝ 1 (bondiGammabar S rb) S :=
    contDiffOn_const.mul ((Calc.contDiffOn_partialU sol.2.1 sol.2.2.2.1).of_le (by norm_num))
  have regN : ContDiffOn ℝ 1 (partialU S φb) S :=
    Calc.contDiffOn_partialU sol.2.1 (sol.2.2.2.2.1.of_le (by norm_num))
  have hG := Source.chart_slice_REG hlb hUD seg regG
  have hN := Source.chart_slice_REG hlb hUD seg regN
  have boundG z (hz : z ∈ Icc l b) :
      |partialV S (bondiGammabar S rb) (u,z)| ≤ |Λ| *A*x^(c^2+1) := by
    have hp := seg z hz
    obtain ⟨hlo,hhi,_,_,ho,_⟩ := rows (u,z) hp
    have hO : Ob (u,z) ≤ A*x^(c^2) :=
      ho.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx.le _))
    have h := gbar_slope_bound (Cr := 1) sol hp (hcl hp) hx hA.le zero_le_one
      (by rwa [abs_of_pos (sol.2.2.2.2.2.1 _ hp)]) ⟨(by positivity : 0 ≤ x/3).trans hlo,by simpa using hhi⟩
    simpa only [mul_one] using h
  have boundN z (hz : z ∈ Icc l b) :
      |partialV S (partialU S φb) (u,z)| ≤ A^2*3 *
        (x^(c^2) + |z|^(n-1)*x^(-3/2:ℝ) + |z|^(2*n-1)*x^(-2:ℝ)) := by
    have hp := seg z hz
    obtain ⟨hr,_,hru,_,_,hrv,_,hfu,hfv⟩ := rows (u,z) hp
    have hvS := Model2.partialV_subset hSP hUD hp (hs.2.2.2.1.differentiableOn (by norm_num) _ (hSP hp))
    have hv0 : 0 < partialV S rb (u,z) := hvS ▸ hpos _ (hSP hp)
    have conv (m : ℕ) (hm : 1 ≤ m) : |z|^((m:ℝ)-1) = |z|^(m-1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hm,Nat.cast_one]
    have h2 : (2*(n:ℝ)-1) = (((2*n-1:ℕ):ℝ)) := by rw [Nat.cast_sub (by omega),Nat.cast_mul]; norm_num
    change partialV S rb (u,z) ≤ B*(x^(c^2+2)+|z|^(2*(n:ℝ)-1)) at hrv
    change |partialV S φb (u,z)| ≤ B*(|z|^((n:ℝ)-1)*x^(-1/2:ℝ)+x^(c^2+1)) at hfv
    rw [h2,Real.rpow_natCast] at hrv
    rw [conv n hn1,add_comm] at hfv
    have grow {w value : ℝ} (hw : 0 ≤ w) (h : value ≤ B*w) :=
      h.trans (mul_le_mul_of_nonneg_right (show B ≤ A from le_max_left _ _) hw)
    exact nphi_wave_bound hx (abs_nonneg _) hA.le (by norm_num : (0:ℝ) < 3) hr
      (hru.trans (le_max_right _ _)) (by rw [abs_of_pos hv0]; exact grow (by positivity) hrv)
      (grow (by positivity) hfu) (grow (by positivity) hfv)
      (BdBondi.bdBondi_nullPhi_w sol hp (hcl hp) ((div_pos hx (by norm_num)).trans_le hr).ne')
  have hw := (width (b0c_sq_eq n hn) hε.1 h16.le ⟨hu1,hi.2⟩).2
  have hw' : |l| ≤ K*x^((c^2+2)/(2*(n:ℝ))) := by
    simpa only [l,b0Vchart,abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)] using hw
  obtain ⟨wG,wN⟩ := curveWidthMoments hn (b0Par_c_sq n hn) hx hx1 (abs_nonneg l) hK.le hw'
  have Hg := (variation_le_integral hlb hG.1 hG.2.1 hG.2.2).trans
    (integral_abs_le_length hlb hG.2.2 boundG)
  have Hn := (variation_le_integral hlb hN.1 hN.2.1 hN.2.2).trans
    (weighted_slope_integral hn1 hlb hb.le hx (by positivity) boundN)
  have ids z (hz : z ∈ Icc a s) (hcZ : (u,b0Vchart n z) ∈ S) := by
    have hp : (u,z) ∈ D := ⟨hi.1,hua.le.trans hz.1,hz.2.trans_lt hs0⟩
    have jf := regionIIEpsilonPart2_backgroundSeam hn hu.2 hV hs hpos hp
    have R := Model2.partialU_subset hSP hUD hcZ (hs.2.2.2.1.differentiableOn (by norm_num) _ (hSP hcZ))
    have F := Model2.partialU_subset hSP hUD hcZ (hs.2.2.2.2.1.differentiableOn (by norm_num) _ (hSP hcZ))
    exact And.intro (show bondiGammabar S rb (u,b0Vchart n z) = bondiGammabar D r (u,z) by
      rw [← jf.2.1]; unfold bondiGammabar; rw [R]; rfl)
      (show partialU S φb (u,b0Vchart n z) = partialU D φ (u,z) from F.trans jf.2.2)
  have L := ids a ⟨le_rfl,has⟩ (seg l ⟨le_rfl,hlb⟩)
  have R := ids s ⟨has,le_rfl⟩ (seg b ⟨hlb,le_rfl⟩)
  have hl : b-l ≤ |l| := by rw [abs_of_nonpos (hlb.trans hb.le)]; linarith
  constructor
  · rw [← R.1,← L.1]
    calc
      _ ≤ (b-l)*(|Λ| *A*x^(c^2+1)) := Hg
      _ ≤ |l| *(|Λ| *A*x^(c^2+1)) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = (|Λ| *A)*(|l| *x^(c^2+1)) := by ring
      _ ≤ (|Λ| *A)*(K*x^2) := mul_le_mul_of_nonneg_left wG (by positivity)
      _ = C₁*x^2 := by dsimp [C₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · rw [← R.2,← L.2]
    calc
      _ ≤ (A^2*3)*_ := Hn
      _ ≤ (A^2*3)*((K+K^n+K^(2*n))*x^(1-alphaC c)) := mul_le_mul_of_nonneg_left wN (by positivity)
      _ = C₂*x^(1-alphaC c) := by dsimp [C₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx.le _)

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_backgroundIncomingVariation
