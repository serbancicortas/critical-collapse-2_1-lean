module

public import CriticalCollapse.Proofs.MiscBGB.GammaBracket
public import CriticalCollapse.Proofs.MiscBGB.GammaLosses
public import CriticalCollapse.Proofs.MiscBGB.GammaProfileWeights

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Gt36

/-- IIF-GAM analytic assembly (II-F-CLOSE section 5): the exact
own-chart bracket, refined scalar row and true multiplier bound imply
the two printed powers, with distinct u and V losses. The coefficient
precedes all fields, exponents a/n, points and epsilon. Primitive source
rows here are analytic inputs, not named graph predecessor fragments. -/
theorem iifGam_quantitative_bracket {A B K L theta eta beta Z : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (ht : 0 < theta) (ht1 : 4*theta ≤ 1) (he : 0 < eta) (he4 : eta ≤ 4)
    (hZ : 0 ≤ Z) (hte : 4*theta ≤ eta) (hwidthExp : 4*theta ≤ beta*(eta/2)) :
    ∃ C > 0, ∀ U V a n eps W s P k d : ℝ,
      0 < U → U ≤ 1 → 0 < V → V ≤ 1 → V ≤ Z*U^beta →
      0 ≤ eps → eps ≤ 1 → eps*(1+Real.log (1/U)) ≤ L →
      0 ≤ W → W ≤ A*U^(a+1)/(U^(a+2)+V^(2*n-1))^2 →
      |s| ≤ A*(V^(n-1)*U^(-1/2:ℝ)+U^(a+1)) →
      |P| ≤ B*eps*(U^(a+1-2*theta)+(1+Real.log (1/V))*V^(n-1)*U^(-1/2:ℝ)) →
      |k| ≤ K*eps*(1+Real.log (1/U)) →
      d = W*(((1+k)*(1-eps)^2-1)*s^2+(1+k)*(2*(1-eps)*P*s+P^2)) →
      |d| ≤ C*eps*(U^(a-1-eta)+V^(2*n-2-eta)*U^(-a-4)) := by
  obtain ⟨Cb,hCb,HB⟩ := iifGam_bracket_bound hA hB hK hL
  obtain ⟨Cu,hCu,Cv,hCv,HL⟩ := iifGam_separate_losses ht ht1 he he4 hZ hte hwidthExp
  let C := 1+Cb*A*(Cu+Cv)
  have hC : 0 < C := by dsimp [C]; positivity
  have hCuC : Cb*A*Cu ≤ C := by
    dsimp [C]
    nlinarith only [mul_nonneg (mul_nonneg hCb.le hA) hCv.le]
  have hCvC : Cb*A*Cv ≤ C := by
    dsimp [C]
    nlinarith only [mul_nonneg (mul_nonneg hCb.le hA) hCu.le]
  refine ⟨C,hC,?_⟩
  intro U V a n eps W s P k d hU hU1 hV hV1 hWidth heps heps1 hScale hW0 hW hs hP hk hd
  let ell := 1+Real.log (1/U)
  let l := 1+Real.log (1/V)
  let t := U^(-2*theta)
  let f1 := V^(n-1)*U^(-1/2:ℝ)
  let f2 := U^(a+1)
  have hell : 1 ≤ ell := by
    have hh := Real.log_nonneg ((one_le_div hU).2 hU1)
    dsimp [ell]; linarith only [hh]
  have hl : 1 ≤ l := by
    have hh := Real.log_nonneg ((one_le_div hV).2 hV1)
    dsimp [l]; linarith only [hh]
  have ht0 : 1 ≤ t := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hU hU1 (by linarith)
  have hf1 : 0 ≤ f1 := by dsimp [f1]; positivity
  have hf2 : 0 ≤ f2 := by dsimp [f2]; positivity
  have hP' : |P| ≤ B*eps*(t*f2+l*f1) := by
    convert hP using 1
    dsimp [t,f1,f2,l]
    rw [← Real.rpow_add hU]
    congr 2 <;> ring
  have hbr := HB eps ell f1 f2 t l s P k heps heps1 hell hScale hf1 hf2 ht0 hl hs hP' hk
  have hweight := iifGam_W_profiles hU hV hA hW
  have ht2 : t^2 = U^(-4*theta) := by
    dsimp [t]
    rw [← Real.rpow_natCast,← Real.rpow_mul hU.le]
    congr 1 <;> ring
  have hLoss := HL U V hU hU1 hV hV1 hWidth
  have hWF2 : W*f2^2 ≤ A*U^(a-1) := hweight.1
  have hWF1 : W*f1^2 ≤ A*V^(2*n-2)*U^(-a-4) := hweight.2
  have hdabs : |d| ≤ Cb*eps*((ell+U^(-4*theta))*(W*f2^2)+
      (ell+U^(-4*theta)+l^2)*(W*f1^2)) := by
    rw [hd,abs_mul,abs_of_nonneg hW0]
    have hh := mul_le_mul_of_nonneg_left hbr hW0
    rw [ht2] at hh
    convert hh using 1 <;> ring
  have h0 : 0 ≤ ell+U^(-4*theta) := by positivity
  have h1 : 0 ≤ ell+U^(-4*theta)+l^2 := by positivity
  have htermU : (ell+U^(-4*theta))*(W*f2^2) ≤ Cu*A*U^(a-1-eta) := by
    have hh := mul_le_mul hLoss.1 hWF2 (by positivity : 0 ≤ W*f2^2) (by positivity : 0 ≤ Cu*U^(-eta))
    have heq : (Cu*U^(-eta))*(A*U^(a-1)) = Cu*A*U^(a-1-eta) := by
      calc
        _ = Cu*A*(U^(-eta)*U^(a-1)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hU,show -eta+(a-1) = a-1-eta by ring]
    exact hh.trans_eq heq
  have htermV : (ell+U^(-4*theta)+l^2)*(W*f1^2) ≤ Cv*A*V^(2*n-2-eta)*U^(-a-4) := by
    have hh := mul_le_mul hLoss.2 hWF1 (by positivity : 0 ≤ W*f1^2) (by positivity : 0 ≤ Cv*V^(-eta))
    have heq : (Cv*V^(-eta))*(A*V^(2*n-2)*U^(-a-4)) =
        Cv*A*V^(2*n-2-eta)*U^(-a-4) := by
      calc
        _ = Cv*A*(V^(-eta)*V^(2*n-2))*U^(-a-4) := by ring
        _ = _ := by
          rw [← Real.rpow_add hV,show -eta+(2*n-2) = 2*n-2-eta by ring]
    exact hh.trans_eq heq
  have hsum := mul_le_mul_of_nonneg_left (add_le_add htermU htermV) (by positivity : 0 ≤ Cb*eps)
  have hu := mul_le_mul_of_nonneg_right hCuC (by positivity : 0 ≤ eps*U^(a-1-eta))
  have hv := mul_le_mul_of_nonneg_right hCvC (by positivity : 0 ≤ eps*V^(2*n-2-eta)*U^(-a-4))
  nlinarith only [hdabs,hsum,hu,hv]

/-- IIF-GAM quantitative own-chart theorem (II-F-CLOSE section 5):
the two frozen solution systems, logarithmic bootstrap rows, relative
radius row and refined P row supply the actual derivative estimate.
The coefficient is fixed before domains, fields and point selection.
A graph export must still instantiate these primitive rows on the
selected epsilon solution with the complete predecessor conclusions. -/
theorem iifGam_pointwise_from_source_rows {Lambda a n theta eta beta A B M R L Z : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (ht : 0 < theta) (ht1 : 4*theta ≤ 1) (he : 0 < eta) (he4 : eta ≤ 4)
    (hZ : 0 ≤ Z) (hte : 4*theta ≤ eta) (hwidthExp : 4*theta ≤ beta*(eta/2)) :
    ∃ C > 0, ∀ (D De : Set (ℝ × ℝ)) (O r phi Oe re phie : ℝ × ℝ → ℝ)
      (p pe : ℝ × ℝ) (U V eps : ℝ),
      IsDoubleNullSolution 2 Lambda D O r phi →
      IsDoubleNullSolution 2 Lambda De Oe re phie → p ∈ D → pe ∈ De →
      0 < r p → 0 < partialV D r p → 0 < partialV De re pe →
      0 < U → U ≤ 1 → 0 < V → V ≤ 1 → V ≤ Z*U^beta →
      0 ≤ eps → eps ≤ 1 → eps*(1+Real.log (1/U)) ≤ L →
      bondiGamma D O r p*r p/partialV D r p ≤
        A*U^(a+1)/(U^(a+2)+V^(2*n-1))^2 →
      |Real.log (bondiGamma De Oe re pe/bondiGamma D O r p)| ≤ M*eps*(1+Real.log (1/U)) →
      |Real.log (partialV De re pe)-Real.log (partialV D r p)| ≤ M*eps*(1+Real.log (1/U)) →
      |(re pe-r p)/r p| ≤ R*eps*(1+Real.log (1/U)) →
      |partialV D phi p| ≤ A*(V^(n-1)*U^(-1/2:ℝ)+U^(a+1)) →
      |partialV De phie pe-(1-eps)*partialV D phi p| ≤
        B*eps*(U^(a+1-2*theta)+(1+Real.log (1/V))*V^(n-1)*U^(-1/2:ℝ)) →
      |partialV De (bondiGamma De Oe re) pe-partialV D (bondiGamma D O r) p| ≤
        C*eps*(U^(a-1-eta)+V^(2*n-2-eta)*U^(-a-4)) := by
  let K := Real.exp (2*M*L)*(2*M+R)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨C,hC,H⟩ := iifGam_quantitative_bracket hA hB hK hL ht ht1 he he4 hZ hte hwidthExp
  refine ⟨C,hC,?_⟩
  intro D De O r phi Oe re phie p pe U V eps hs hse hp hpe hr hv hve hU hU1 hV hV1 hWidth heps heps1 hScale hW hG hRad hRadius hPhi hP
  have hg : 0 < bondiGamma D O r p := div_pos (hs.2.2.2.2.2.1 p hp) hv
  have hge : 0 < bondiGamma De Oe re pe := div_pos (hse.2.2.2.2.2.1 pe hpe) hve
  have hk := iifGam_kappa_from_logs hg hge hr hv hve hM hScale hG hRad hRadius
  exact H U V a n eps _ _ _ _ _ hU hU1 hV hV1 hWidth heps heps1 hScale
    (by positivity) hW hPhi hP hk (iifGam_waveIdentity hs hse hp hpe hr.ne' hv hve)

end CriticalCollapse.MiscBGB
