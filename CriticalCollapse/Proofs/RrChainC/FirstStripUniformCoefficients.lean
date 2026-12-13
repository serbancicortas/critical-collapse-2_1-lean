module

public import CriticalCollapse.Proofs.RrChainC.FirstStripUniformGammaModel
public import CriticalCollapse.Proofs.RrChainC.FirstStripRadiusImprovement

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Rii283 Rrx294 RrChainA NCData Elem DoubleNull

/-- Graph node RR-64-B1 (RR64B-CLOSE §3, preliminary coefficients).
The two weak bootstrap errors give the gamma, outgoing radius slope and
lapse comparisons in the physical chart with a common cutoff and
coefficients independent of the perturbation. -/
theorem rr64b1_uniformWeakCoefficients {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ gl > 0, ∃ gh > 0, ∃ dl > 0, ∃ dh > 0,
      ∀ {c eps uIn : ℝ},
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) → eps ∈ Icc (0:ℝ) (1/16) → uIn ∈ Ico (-U) 0 →
      let d := cEps c eps
      ∀ p ∈ regionII d Λ uIn, ∀ Ω vSlope : ℝ,
      let S := |p.2|^(d^2)*|p.1|^(-d^2)
      let Z := |p.1|^2
      let z := |p.1|^(d^2+2)*|p.2|^(-d^2)
      let W := (S+Z)⁻¹
      let P := |p.1|^(d^2)*|p.2|^(-d^2)
      let s := |p.1|^((2-alphaC d)/2)
      |Ω/vSlope-gammaA d Λ p| ≤ s*W →
      |vSlope-dvRA d Λ p| ≤ s*(1+z) →
      (gl*W ≤ Ω/vSlope ∧ Ω/vSlope ≤ gh*W) ∧
      (dl*(1+z) ≤ vSlope ∧ vSlope ≤ dh*(1+z)) ∧
      gl*dl*P ≤ Ω ∧ Ω ≤ gh*dh*P := by
  obtain ⟨UG,hUG,_,_,HG⟩ := rr64b1_uniformGammaModel hn hΛ
  have hN : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hΛ₀ := abs_pos.mpr hΛ.ne
  let M := max 8 |Λ|
  let m := min 1 (|Λ|/12)
  let k₀ := min (1/2:ℝ) (|Λ|/192)
  let k₁ := max (1/2:ℝ) |Λ|
  have hM : 0 < M := (by norm_num : (0:ℝ)<8).trans_le (le_max_left _ _)
  have hm : 0 < m := lt_min one_pos (by positivity)
  have hk₀ : 0 < k₀ := lt_min (by norm_num) (by positivity)
  have hk₁ : 0 < k₁ := (by norm_num : (0:ℝ)<1/2).trans_le (le_max_left _ _)
  let δ := min 1 (min (1/(4*M)) (k₀/2))
  have hδ : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  let V := δ^(2*(n:ℝ))
  have hV : 0 < V := Real.rpow_pos_of_pos hδ _
  let U := min UG V
  refine ⟨U,lt_min hUG hV,1/(4*M),by positivity,3/(2*m)+1,by positivity,
    k₀/2,by positivity,k₁+1,by positivity,?_⟩
  intro c eps uIn hc he hu d p hp Ω vSlope S Z z W P s hA3 hA4
  let q := d^2
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he.1 he.2
  have hq₀ : (3/4:ℝ) < q := hShift.2.2.2.1
  have hq₁ : q < 1 := hShift.2.2.2.2.1.trans_lt hc₁
  have hgap : (2*(n:ℝ))⁻¹ ≤ 1-q := by
    have hEq : 1-c^2 = (2*(n:ℝ))⁻¹ := by rw [hc]; field_simp; ring
    linarith only [hEq,hShift.2.2.2.2.1]
  have hbeta : (2*(n:ℝ))⁻¹ ≤ (2-alphaC d)/2 := by
    have heq : 2-alphaC d = (1-q)*(q+2) := by dsimp [q,alphaC]; ring
    rw [heq]
    nlinarith only [hgap,mul_nonneg (sub_nonneg.mpr hq₁.le) (show 0 ≤ q by linarith)]
  have hX : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hY : 0 < |p.2| := abs_pos.mpr hp.2.2.2.ne
  have hXU : |p.1| ≤ U := by rw [abs_of_neg hp.2.1]; linarith only [hp.1,hu.1]
  have hXV := hXU.trans (min_le_right UG V)
  have hV₁ : V ≤ 1 := Real.rpow_le_one hδ.le (min_le_left _ _) (by positivity)
  have hs : s ≤ δ := calc
    _ ≤ |p.1|^((2*(n:ℝ))⁻¹) := Real.rpow_le_rpow_of_exponent_ge hX (hXV.trans hV₁) hbeta
    _ ≤ V^((2*(n:ℝ))⁻¹) := Real.rpow_le_rpow hX.le hXV (by positivity)
    _ = δ := by dsimp [V]; rw [← Real.rpow_mul hδ.le,mul_inv_cancel₀ (by positivity),Real.rpow_one]
  have hs₁ := hs.trans (min_le_left _ _)
  obtain ⟨e,_,hehalf,hGamma⟩ := HG hc he
    ⟨(neg_le_neg (min_le_left UG V)).trans hu.1,hu.2⟩ p hp
  let a := (4:ℝ)^(2*q-1/2)
  let b := |Λ|/(4*(q+2))
  let k := (1/2:ℝ)*(4:ℝ)^(-2*q-1/2)*(|Λ|/(q+2))
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have ha₀ : 1 ≤ a := Real.one_le_rpow (by norm_num) (by linarith)
  have ha₁ : a ≤ 8 := by
    calc
      a ≤ (4:ℝ)^(3/2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 8 := by
        rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add (by norm_num),Real.rpow_one,← Real.sqrt_eq_rpow]
        norm_num
  have hb₀ : |Λ|/12 ≤ b := div_le_div_of_nonneg_left hΛ₀.le (by positivity) (by linarith)
  have hb₁ : b ≤ |Λ| := div_le_self hΛ₀.le (by linarith)
  have hAM : max a b ≤ M := max_le (ha₁.trans (le_max_left _ _)) (hb₁.trans (le_max_right _ _))
  have hAm : m ≤ min a b := le_min ((min_le_left _ _).trans ha₀) ((min_le_right _ _).trans hb₀)
  have hFactorLo : (1/32:ℝ) ≤ (4:ℝ)^(-2*q-1/2) := calc
    _ = (4:ℝ)^(-(5/2):ℝ) := by
      rw [Real.rpow_neg (by norm_num),show (5/2:ℝ) = 1/2+2 by norm_num,
        Real.rpow_add (by norm_num),Real.rpow_two,← Real.sqrt_eq_rpow]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hFactorHi : (4:ℝ)^(-2*q-1/2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by norm_num) (by linarith)
  have hkLo : |Λ|/192 ≤ k := calc
    _ = (1/2:ℝ)*(1/32)*(|Λ|/3) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hFactorLo (by norm_num))
      (div_le_div_of_nonneg_left hΛ₀.le (by positivity) (by linarith)) (by positivity) (by positivity)
  have hkHi : k ≤ |Λ| := calc
    _ ≤ 1*(|Λ|/(q+2)) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hFactorHi]) (by positivity)
    _ ≤ _ := by rw [one_mul]; exact div_le_self hΛ₀.le (by linarith)
  have hkm : k₀ ≤ min (1/2) k := le_min (min_le_left _ _) ((min_le_right _ _).trans hkLo)
  have hkM : max (1/2) k ≤ k₁ := max_le (le_max_left _ _) (hkHi.trans (le_max_right _ _))
  have hsG : s ≤ 1/(4*max a b) := (hs.trans ((min_le_right _ _).trans (min_le_left _ _))).trans
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hAM (by norm_num)))
  have hsD : s ≤ min (1/2) k/2 := (hs.trans ((min_le_right _ _).trans (min_le_right _ _))).trans
    (by linarith only [hkm])
  have hga : gammaA d Λ p = (a*S+b*Z)⁻¹*(1+e) := by
    simpa only [a,b,q,S,Z,mul_assoc] using hGamma
  have hdr : dvRA d Λ p = 1/2+k*z := by simp only [dvRA,k,q,z]; ring
  have hh := preliminaryBoundsII_perturbation (show 0 < S by dsimp [S]; positivity)
    (show 0 ≤ Z by dsimp [Z]; positivity) (show 0 ≤ z by dsimp [z]; positivity)
    ha hb hk hehalf hga hsG hsD hA3 (by rwa [hdr] at hA4)
  have hgLo : 1/(4*M)*W ≤ Ω/vSlope := (mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hAM (by norm_num)))
    (by dsimp [W,S,Z]; positivity)).trans hh.1.1
  have hgHi : Ω/vSlope ≤ (3/(2*m)+1)*W := hh.1.2.trans (mul_le_mul_of_nonneg_right
    (add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hAm (by norm_num))) hs₁) (by dsimp [W,S,Z]; positivity))
  have hdLo : k₀/2*(1+z) ≤ vSlope :=
    (mul_le_mul_of_nonneg_right (by linarith only [hkm]) (by dsimp [z]; positivity)).trans hh.2.1.1
  have hdHi : vSlope ≤ (k₁+1)*(1+z) := hh.2.1.2.trans
    (mul_le_mul_of_nonneg_right (add_le_add hkM hs₁) (by dsimp [z]; positivity))
  have hprod : W*(1+z) = P := by
    simpa only [W,S,Z,z,P,Real.rpow_two] using preliminary_weight_product (q := d^2) hX hY
  exact ⟨⟨hgLo,hgHi⟩,⟨hdLo,hdHi⟩,preliminaryBoundsII_lapse_comparison
    (by dsimp [W,S,Z]; positivity) (by dsimp [z]; positivity) (by positivity) (by positivity)
    hprod hh.2.2.2 ⟨hgLo,hgHi⟩ ⟨hdLo,hdHi⟩⟩

/-- Graph node RR-64-B1 (RR64B-CLOSE §3, preliminary radius).
On the physical first strip, the two coefficient errors of the weak
bootstrap imply both radius estimates with a common cutoff. The
curve constant A is fixed before the cutoff and radius constant. -/
theorem rr64b1_uniformRadiusFromWeakBootstrap {n : ℕ} {c Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)))
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioc (0:ℝ) (1/16),
      let d := cEps c eps
      let S := firstStrip c Λ uIn eps
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      S ⊆ D → IsDoubleNullSolution 2 Λ D Ω r φ → HasCurveCData d Λ uIn D A Ω r φ →
      (∀ p ∈ S, |Ω p/partialV D r p-gammaA d Λ p| ≤
        |p.1|^((2-alphaC d)/2)*(|p.2|^(d^2)*|p.1|^(-d^2)+|p.1|^2)⁻¹ ∧
        |partialV D r p-dvRA d Λ p| ≤ |p.1|^((2-alphaC d)/2)*(1+|p.1|^(d^2+2)*|p.2|^(-d^2))) →
      ∀ p ∈ S, |r p-|p.1|/2| ≤ C*|p.1|^(d^2+2) ∧
        |partialU D r p+1/2| ≤ C*|p.1|^2 := by
  obtain ⟨U,hU,_,_,gh,hgh,dl,hdl,dh,hdh,H⟩ := rr64b1_uniformWeakCoefficients hn hΛ
  obtain ⟨C,hC,HR⟩ := rr64b1_firstStripRadiusRows hn hc hΛ hA hdh.le (mul_pos hgh hdh).le
  refine ⟨min U 1,lt_min hU one_pos,C,hC,?_⟩
  intro uIn hu eps he d S D Ω r φ hsub hSol hCurve hBoot
  have huU : uIn ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg (min_le_left U 1)).trans hu.1,hu.2⟩
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 :=
    ⟨(neg_le_neg (min_le_right U 1)).trans hu.1,hu.2⟩
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hd := (rrP_parameterShifts hc₀ hc₁ he.1.le he.2).2.2.2.1
  have hdn : d ≠ 0 := sq_pos_iff.mp (by linarith only [hd])
  have hEnd := uEps_neg he.1
  have hSeam : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps _ hΛ hdn hEnd
  have hRows (p : ℝ × ℝ) (hp : p ∈ S) :=
    H hc ⟨he.1.le,he.2⟩ huU p (Eps290.regionIIEps_mem_regionII hEnd hp.1 (hp.2.trans_lt hSeam))
      (Ω p) (partialV D r p)
      (hBoot p hp).1 (hBoot p hp).2
  apply HR uIn hu1 eps he hd.le D Ω r φ hsub hSol hCurve
  · intro p hp
    have hpos := (mul_pos hdl (show 0 < 1+|p.1|^(d^2+2)*|p.2|^(-d^2)
      by positivity)).trans_le (hRows p hp).2.1.1
    rw [abs_of_pos hpos]
    exact (hRows p hp).2.1.2
  · intro p hp
    simpa only [mul_assoc] using (hRows p hp).2.2.2

end CriticalCollapse.RrChainC
