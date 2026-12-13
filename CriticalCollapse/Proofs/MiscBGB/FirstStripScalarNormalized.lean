module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarHorizontal
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarPropagation

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set MeasureTheory intervalIntegral

/-- IIF-PHI integrating factor (II-F-CLOSE section 4.2).
The actual radius comparison bounds every normalized square-root
factor on a horizontal characteristic segment by sqrt 5. -/
theorem firstStrip_sqrt_radius_ratio {U r₀ r : ℝ}
    (hU : 0 < U) (hr₀ : U/4 ≤ r₀)
    (hrUpper : r ≤ 5*U/4) :
    0 < Real.sqrt r₀ ∧ 0 ≤ Real.sqrt r / Real.sqrt r₀ ∧
      Real.sqrt r / Real.sqrt r₀ ≤ Real.sqrt 5 := by
  have hr₀0 : 0 < r₀ := (by positivity : 0 < U/4).trans_le hr₀
  have hroot := Real.sqrt_pos.mpr hr₀0
  refine ⟨hroot,by positivity,?_⟩
  apply (div_le_iff₀ hroot).2
  have hR : r ≤ 5*r₀ := by linarith only [hrUpper,hr₀]
  simpa only [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5)] using Real.sqrt_le_sqrt hR

/-- IIF-PHI normalized transport (II-F-CLOSE section 4.2, (4.2.1)).
The scalar wave transport gives the derivative of its normalized
radius-weighted unknown; the denominator is the observation radius. -/
theorem firstStrip_normalized_sqrt_transport
    {D : Set ℝ} {r f : ℝ → ℝ} {x dr df H r₀ : ℝ}
    (hr : 0 < r x) (hR : HasDerivWithinAt r dr D x)
    (hf : HasDerivWithinAt f df D x)
    (hEq : 2*df+dr/r x*f x = H) :
    HasDerivWithinAt (fun t => (Real.sqrt (r t)/Real.sqrt r₀)*f t)
      ((Real.sqrt (r x)/Real.sqrt r₀)/2*H) D x := by
  have h := (firstStrip_sqrt_transport hr hR hf hEq).div_const (Real.sqrt r₀)
  convert h using 1 <;> simp only [div_mul_eq_mul_div] <;> ring

/-- IIF-PHI horizontal transport (II-F-CLOSE section 4.4).
The normalized integrating factor, its derivative, and its continuity
are derived from the radius and scalar slice. The raw transport forcing
is split into its flux part and its logarithmic coefficient profiles.
The conclusion is the Q estimate with an explicit uniform coefficient. -/
theorem iifPhi_Q_from_sqrt_transport {n : ℕ} (hn : 4 ≤ n)
    {w b U a theta eps Z H M D K L : ℝ}
    {r Q dQ dr F P : ℝ → ℝ}
    (ha : a = 1-1/(2*(n:ℝ)))
    (hw : 0 < w) (hwb : w ≤ b) (hb : b ≤ 1)
    (hU : 0 < U) (hU1 : U ≤ 1) (ht : 0 ≤ theta) (he : 0 ≤ eps)
    (hZ : 0 ≤ Z) (hM : 0 ≤ M) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hWidth : b ≤ Z*U^((a+2)/(2*(n:ℝ))))
    (hLog : (1+Real.log (1/U))+1-Real.log b ≤ H*U^(-theta))
    (hRadius : ∀ t ∈ Icc w b, U/4 ≤ r t ∧ r t ≤ 5*U/4)
    (hR : ContinuousOn r (Icc w b)) (hQ : ContinuousOn Q (Icc w b))
    (hP : ContinuousOn P (Icc w b)) (hF : ContinuousOn F (Icc w b))
    (hDR : ∀ t ∈ Ioo w b, HasDerivWithinAt r (dr t) (Ioi t) t)
    (hDQ : ∀ t ∈ Ioo w b, HasDerivWithinAt Q (dQ t) (Ioi t) t)
    (hTransport : ∀ t ∈ Ioo w b, 2*dQ t+dr t/r t*Q t = F t)
    (hFlux : (∫ t in w..b, (P t)^2) ≤ M*eps^2*U^(a*(a+1)+a-1-4*theta))
    (hData : |Q b| ≤ D*eps*U^((a-1)/2-2*theta))
    (hForce : ∀ t ∈ Icc w b,
      |F t| ≤ (L*U⁻¹)*|P t|+K*eps*
        (U^(-(3:ℝ)/2)*t^(n-1)+2*U^a+U^(-2:ℝ)*t^(2*n-1))*
          (1+Real.log (1/U)-Real.log t)) :
    |Q w| ≤ (Real.sqrt 5*D+(Real.sqrt 5/2*L)*(Real.sqrt Z*Real.sqrt M)+
      (Real.sqrt 5/2*K)*(Z^n*H+2*(Z*H)+Z^(2*n)*H))*
        eps*U^((a-1)/2-2*theta) := by
  let f := fun t => (Real.sqrt (r t)/Real.sqrt (r w))*Q t
  let df := fun t => (Real.sqrt (r t)/Real.sqrt (r w))/2*F t
  have hwI : w ∈ Icc w b := ⟨le_rfl,hwb⟩
  have hbI : b ∈ Icc w b := ⟨hwb,le_rfl⟩
  have hrw : 0 < r w := (by positivity : 0 < U/4).trans_le (hRadius w hwI).1
  have hrootw : Real.sqrt (r w) ≠ 0 := (Real.sqrt_pos.mpr hrw).ne'
  have hRatio (t : ℝ) (htI : t ∈ Icc w b) :=
    firstStrip_sqrt_radius_ratio hU (hRadius w hwI).1 (hRadius t htI).2
  have hRatioCont : ContinuousOn (fun t => Real.sqrt (r t)/Real.sqrt (r w)) (Icc w b) :=
    hR.sqrt.div_const _
  have hfc : ContinuousOn f (Icc w b) := hRatioCont.mul hQ
  have hdfc : ContinuousOn df (Icc w b) := (hRatioCont.div_const 2).mul hF
  have hdf : ∀ t ∈ Ioo w b, HasDerivWithinAt f (df t) (Ioi t) t := by
    intro t htI
    exact firstStrip_normalized_sqrt_transport
      ((by positivity : 0 < U/4).trans_le (hRadius t ⟨htI.1.le,htI.2.le⟩).1)
      (hDR t htI) (hDQ t htI) (hTransport t htI)
  have hD : |f b| ≤ (Real.sqrt 5*D)*eps*U^((a-1)/2-2*theta) := by
    change |(Real.sqrt (r b)/Real.sqrt (r w))*Q b| ≤ _
    rw [abs_mul,abs_of_nonneg (hRatio b hbI).2.1]
    convert mul_le_mul (hRatio b hbI).2.2 hData (abs_nonneg _) (Real.sqrt_nonneg 5) using 1 <;> ring
  have hFor : ∀ t ∈ Icc w b,
      |df t| ≤ ((Real.sqrt 5/2*L)*U⁻¹)*|P t|+(Real.sqrt 5/2*K)*eps*
        (U^(-(3:ℝ)/2)*t^(n-1)+2*U^a+U^(-2:ℝ)*t^(2*n-1))*
          (1+Real.log (1/U)-Real.log t) := by
    intro t htI
    change |((Real.sqrt (r t)/Real.sqrt (r w))/2)*F t| ≤ _
    rw [abs_mul,abs_of_nonneg (div_nonneg (hRatio t htI).2.1 (by norm_num))]
    convert mul_le_mul (div_le_div_of_nonneg_right (hRatio t htI).2.2 (by norm_num : (0:ℝ) ≤ 2))
      (hForce t htI) (abs_nonneg _) (by positivity : 0 ≤ Real.sqrt 5/2) using 1 <;> ring
  have hResult := iifPhi_Q_horizontal_variation hn ha hw hwb hb hU hU1 ht he hZ hM
    (by positivity : 0 ≤ Real.sqrt 5/2*K) (by positivity : 0 ≤ Real.sqrt 5/2*L)
    hWidth hLog hfc hdf (hdfc.intervalIntegrable_of_Icc hwb) hP hFlux hD hFor
  simpa only [f,div_self hrootw,one_mul] using hResult

end CriticalCollapse.MiscBGB
