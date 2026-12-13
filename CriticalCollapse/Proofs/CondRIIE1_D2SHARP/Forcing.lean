module

public import CriticalCollapse.Proofs.RiiEps.RetainedSourceForcingWeights
public import CriticalCollapse.Proofs.O2Chain.BondiTransport
public import CriticalCollapse.Proofs.RiiEps.RetainedRadiusLapseSetup

@[expose] public section

namespace CriticalCollapse.Cond

open RiiEps

/-- The scaling of the linear and cubic terms recovers the same forcing moment with
three additional incoming losses. The outgoing loss stays on its original two terms. -/
theorem d2sharp_scaled_forcing
    {n s W h loss outLoss τ B ε L r re ru rue p pe N Ne γ γe : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hW : 0 < W) (hW1 : W ≤ 1)
    (hloss : 0 ≤ loss) (hout : 0 ≤ outLoss) (hτ : 0 ≤ τ) (hB : 1 ≤ B)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    let Y := W^(2*n-1)
    let a := s^(-(1 : ℝ))
    let b := W^(-n)*s^(-(1/2 : ℝ))*min 1 (Y/s^h)
    let l := s^(-loss)
    let m := l*W^(-outLoss)
    let g := min 1 (s^h/Y)
    let ρ := s^τ
    |ru| ≤ B → |rue| ≤ B →
    |ρ*p| ≤ B*(a+b) → |ρ*pe| ≤ B*(a+b) → |ρ*N| ≤ B*a →
    |rue-ru| ≤ B*ε*l →
    |ρ*pe-(1-ε)*(ρ*p)| ≤ B*ε*(l*a+(l+m)*b) →
    |ρ*Ne-(1-ε)*(ρ*N)| ≤ B*ε*l*a →
    |(re^2)⁻¹| ≤ B*a^2 → |(re^2)⁻¹-(r^2)⁻¹| ≤ B*ε*l*a^2 →
    |γe| ≤ B*a^2 → |γe-γ| ≤ B*ε*l*a^2 →
    |γ*r^2| ≤ B*g → |γe*re^2| ≤ B*g → |γe*re^2-γ*r^2| ≤ B*ε*l*g →
    let F := fun (r du γ p q : ℝ) =>
      -(3*L/4)*γ*p-(L/2)*γ*r^2*p^3+3*(du*p+q)/(4*r^2)
    let d := loss+3*τ
    |F re rue γe pe Ne-(1-ε)*F r ru γ p N| ≤
      48*(1+|L|)*B^4*ε*(s^(-3-d)+W^(-outLoss)*(W^(-n)*
        (s^(-5/2-d)*min 1 (Y/s^h)))+
        W^(-outLoss)*(W^(-3*n)*s^(-3/2-d)*g*(min 1 (Y/s^h))^3)) := by
  intro Y a b l m g ρ hru hrue hp hpe hN hdu hdp hdN hi hdi hg hdg hgr hgre hdgre F d
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hs _
  have hρ1 : ρ^2 ≤ 1 := by
    simpa only [one_pow] using
      pow_le_pow_left₀ hρ.le (Real.rpow_le_one hs.le hs1 hτ) 2
  have hfac (x : ℝ) : ((x/ρ)^2)⁻¹ = ρ^2*(x^2)⁻¹ := by
    rw [div_pow,inv_div,div_eq_mul_inv]
  have hbound {x P : ℝ} (hp : |x| ≤ P) : |ρ^2*x| ≤ P := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg ρ)]
    exact ((mul_le_mul_of_nonneg_right hρ1 (abs_nonneg x)).trans_eq (one_mul _)).trans hp
  have hi' : |((re/ρ)^2)⁻¹| ≤ B*a^2 := by rw [hfac]; exact hbound hi
  have hdi' : |((re/ρ)^2)⁻¹-((r/ρ)^2)⁻¹| ≤ B*ε*l*a^2 := by
    rw [hfac,hfac,← mul_sub]
    exact hbound hdi
  have hg' : |ρ^2*γe| ≤ B*a^2 := hbound hg
  have hdg' : |ρ^2*γe-ρ^2*γ| ≤ B*ε*l*a^2 := by rw [← mul_sub]; exact hbound hdg
  have hprod (G R : ℝ) : (ρ^2*G)*(R/ρ)^2 = G*R^2 := by
    rw [div_pow]
    field_simp [hρ.ne']
  have h' := retained_source_forcing_weights (L := L) (h := h)
    hs hs1 hW hW1 hloss hout hB hε.1 hε.2
    hru hrue hp hpe hN hdu hdp hdN hi' hdi' hg' hdg'
    (by rwa [hprod]) (by rwa [hprod]) (by rwa [hprod,hprod])
  change |F (re/ρ) rue (ρ^2*γe) (ρ*pe) (ρ*Ne) -
    (1-ε)*F (r/ρ) ru (ρ^2*γ) (ρ*p) (ρ*N)| ≤ _ at h'
  have hF (R U G P Q : ℝ) : F (R/ρ) U (ρ^2*G) (ρ*P) (ρ*Q) = ρ^3*F R U G P Q := by
    dsimp [F]
    by_cases hR : R = 0
    · simp [hR]
      ring
    · field_simp [hR,hρ.ne']
  rw [hF,hF,show ρ^3*F re rue γe pe Ne-(1-ε)*(ρ^3*F r ru γ p N) =
    ρ^3*(F re rue γe pe Ne-(1-ε)*F r ru γ p N) by ring,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ ρ^3)] at h'
  have hShift (q : ℝ) : ρ^3*s^(q-d) = s^(q-loss) := by
    dsimp [ρ,d]
    rw [← Real.rpow_mul_natCast hs.le,← Real.rpow_add hs]
    congr 1
    norm_num
    ring
  apply (mul_le_mul_iff_right₀ (pow_pos hρ 3)).mp
  refine h'.trans_eq ?_
  dsimp only [g,Y]
  rw [show s ^ (-3 - loss) = ρ^3*s^(-3-d) from (hShift (-3)).symm,
    show s ^ (-5/2-loss) = ρ^3*s^(-5/2-d) from (hShift (-5/2)).symm,
    show s ^ (-3/2-loss) = ρ^3*s^(-3/2-d) from (hShift (-3/2)).symm]
  ring

/-- The polynomial form used in the retained moment estimates is the physical
second radial Bondi source. -/
theorem d2sharp_source_formula
    (L : ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    let γ := Model2.renormLapse D Ω r z
    let p := O2Chain.bondiRadial D r φ z
    let N := partialU D φ z
    let du := partialU D r z
    O2Chain.bondiSecondSource L D Ω r φ z =
      -(3*L/4)*γ*p-(L/2)*γ*(r z)^2*p^3+3*(du*p+N)/(4*(r z)^2) := by
  intro γ p N du
  change -p*((3*L/4)*γ+(L/2)*γ*(r z)^2*p^2-du/(2*(r z)^2))+
    (du*p+N)/(4*(r z)^2)+N/(2*(r z)^2) = _
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- The first-strip relative radius and lapse estimates give the two linear
coefficients and the capped cubic coefficient of the forcing in review C-AQ. -/
theorem d2sharp_primary_forcing {n U W a loss outLoss τ B eps L r re ru rue p pe N Ne g ge : ℝ}
    (hU : 0 < U) (hU₁ : U ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hloss : 0 ≤ loss) (hout : 0 ≤ outLoss) (ha : -1 ≤ a) (hτ : 0 ≤ τ)
    (hB : 1 ≤ B) (he₀ : 0 ≤ eps) (he₁ : eps ≤ 1) :
    let h := a+2
    let X := U^h
    let Y := W^(2*n-1)
    let l := U^(-loss)
    let m := l*W^(-outLoss)
    let cap := min 1 (X/Y)
    let A := U^(-(1 : ℝ))
    let Z := W^(-n)*U^(-(1/2 : ℝ))*min 1 (Y/X)
    let ρ := U^τ
    U/B ≤ r → U/B ≤ re → |r| ≤ B*U → |re| ≤ B*U →
    |re-r| ≤ B*eps*U^(a+2-loss) →
    |ru| ≤ B → |rue| ≤ B →
    |rue-ru| ≤ B*eps*U^(2-loss) →
    |g| * U^2 ≤ B*cap → |ge| ≤ B*|g| →
    |ge-g| ≤ B*eps*l*|g| →
    |ρ*p| ≤ B*(A+Z) → |ρ*pe| ≤ B*(A+Z) → |ρ*N| ≤ B*A →
    |ρ*pe-(1-eps)*(ρ*p)| ≤ B*eps*(l*A+(l+m)*Z) →
    |ρ*Ne-(1-eps)*(ρ*N)| ≤ B*eps*l*A →
    let F := fun (r ru gamma p N : ℝ) =>
      -(3*L/4)*gamma*p-(L/2)*gamma*r^2*p^3+3*(ru*p+N)/(4*r^2)
    let C := 3*B^6
    let d := loss+3*τ
    |F re rue ge pe Ne-(1-eps)*F r ru g p N| ≤
      48*(1+|L|)*C^4*eps*(U^(-3-d)+W^(-outLoss)*(W^(-n)*
        (U^(-5/2-d)*min 1 (Y/X)))+
        W^(-outLoss)*(W^(-3*n)*U^(-3/2-d)*cap*(min 1 (Y/X))^3)) := by
  intro h X Y l m cap A Z ρ hr hre hrMax hreMax hRadius hru hrue hdu hCap hg hGamma
    hp hpe hN hdp hdN F C d
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hC₀ : 1 ≤ C := calc
    _ ≤ B := hB
    _ ≤ B^6 := le_self_pow₀ hB (by norm_num)
    _ ≤ C := by dsimp only [C]; linarith only [show 0 ≤ B^6 by positivity]
  have hpower (k : ℕ) (hk : k ≤ 6) : B^k ≤ B^6 := pow_le_pow_right₀ hB hk
  have hC₅ : 3*B^5 ≤ C := mul_le_mul_of_nonneg_left (hpower 5 (by norm_num)) (by norm_num)
  have hC₂ : B^2 ≤ C := (hpower 2 (by norm_num)).trans (by
    dsimp only [C]; linarith only [show 0 ≤ B^6 by positivity])
  have hBC : B ≤ C := (le_self_pow₀ hB (by norm_num : 2 ≠ 0)).trans hC₂
  have hc : 0 ≤ cap := le_min zero_le_one (by dsimp only [X,Y]; positivity)
  have hc₁ : cap ≤ 1 := min_le_left _ _
  have hgU : |g| ≤ B*U^(-(2 : ℝ)) := by
    have hh := hCap.trans (mul_le_mul_of_nonneg_left hc₁ hB₀)
    rw [mul_one] at hh
    rw [Real.rpow_neg hU.le,Real.rpow_two,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity : 0 < U^2)).mpr hh
  have hAEq : A^2 = U^(-(2 : ℝ)) := by
    dsimp only [A]
    rw [← Real.rpow_mul_natCast hU.le]
    congr 1
    norm_num
  have hgE : |ge| ≤ C*A^2 := by
    rw [hAEq]
    exact (hg.trans (mul_le_mul_of_nonneg_left hgU hB₀)).trans
      (by rw [← mul_assoc,← pow_two]; gcongr)
  have hdg : |ge-g| ≤ C*eps*l*A^2 := by
    rw [hAEq]
    refine hGamma.trans ((mul_le_mul_of_nonneg_left hgU (by dsimp only [l]; positivity)).trans ?_)
    calc
      _ = B^2*eps*l*U^(-(2 : ℝ)) := by ring
      _ ≤ _ := by dsimp only [l]; gcongr
  obtain ⟨hinv,hdi⟩ := retained_inverse_radius_squared hU hB he₀ hr hre
    ((le_abs_self r).trans hrMax) ((le_abs_self re).trans hreMax) hRadius
  have hi : |(re^2)⁻¹| ≤ C*A^2 := hinv.trans (by rw [hAEq]; gcongr)
  have hdi' : |(re^2)⁻¹-(r^2)⁻¹| ≤ C*eps*l*A^2 := by
    have hs : U^(a-1-loss) ≤ l*A^2 := by
      rw [hAEq]
      dsimp only [l]
      rw [← Real.rpow_add hU]
      exact Real.rpow_le_rpow_of_exponent_ge hU hU₁ (by linarith)
    have hCoeff : 2*B^6 ≤ C := by
      dsimp only [C]
      linarith only [show 0 ≤ B^6 by positivity]
    calc
      _ ≤ (C*eps)*(l*A^2) := hdi.trans
        (mul_le_mul (mul_le_mul_of_nonneg_right hCoeff he₀) hs (by positivity) (by positivity))
      _ = _ := by ring
  obtain ⟨hgr,hgre,hdgre⟩ := retained_capped_radius_lapse hU hU₁ hB ha he₀ hc
    hrMax hreMax hCap hRadius hGamma hg
  have hdu' : |rue-ru| ≤ C*eps*l :=
    hdu.trans (mul_le_mul (mul_le_mul_of_nonneg_right hBC he₀)
      (Real.rpow_le_rpow_of_exponent_ge hU hU₁ (by linarith)) (by positivity) (by positivity))
  have hC₅' : B^5 ≤ C := (hpower 5 (by norm_num)).trans
    (by dsimp only [C]; linarith only [show 0 ≤ B^6 by positivity])
  exact d2sharp_scaled_forcing (h := h) hU hU₁ hW hW₁ hloss hout hτ hC₀ ⟨he₀,he₁⟩
    (hru.trans hBC) (hrue.trans hBC) (hp.trans (by dsimp only [A,Z]; gcongr))
    (hpe.trans (by dsimp only [A,Z]; gcongr)) (hN.trans (by dsimp only [A]; gcongr))
    hdu' (hdp.trans (by dsimp only [A,Z,l,m]; gcongr)) (hdN.trans (by dsimp only [l,A]; gcongr))
    hi hdi' hgE hdg (hgr.trans (mul_le_mul_of_nonneg_right hC₅' hc))
    (hgre.trans (mul_le_mul_of_nonneg_right hC₅' hc))
    (hdgre.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC₅
        (show 0 ≤ eps*l*cap by dsimp only [l]; positivity)))

end CriticalCollapse.Cond
