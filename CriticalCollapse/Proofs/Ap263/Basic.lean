module

public import CriticalCollapse.Proofs.Geom2.Gronwall2DBPast
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.GT03.Triangle
public import CriticalCollapse.Proofs.LocRi191.Backward

@[expose] public section
namespace CriticalCollapse.Ap263
open Set Filter Topology DoubleNull Geom Geom2

/--: the source first-order sum norm of the three fields
X=(r,log Omega^2,phi), evaluated at a point with within-domain partials. -/
noncomputable def firstOrderSize (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  |r p| + |Real.log (Ω p)| + |φ p| +
    |partialU D r p| + |partialU D (fun q => Real.log (Ω q)) p| + |partialU D φ p| +
    |partialV D r p| + |partialV D (fun q => Real.log (Ω q)) p| + |partialV D φ p|

/--: the radius bound C_r, with kappa_1=1+|Lambda|M/2. -/
noncomputable def radiusBound (Λ M CZ Δ : ℝ) : ℝ :=
  6 * CZ * Real.exp (4 * (1 + |Λ| * M / 2) * Δ)

/--: the scalar first-derivative bound C_phi. -/
noncomputable def scalarBound (Λ r₀ M CZ Δ : ℝ) : ℝ :=
  4 * CZ * Real.exp (4 * (radiusBound Λ M CZ Δ / (2 * r₀)) * Δ)

/--: the bound kappa_3 for the mixed lapse derivative. -/
noncomputable def lapseMixedBound (Λ r₀ M CZ Δ : ℝ) : ℝ :=
  (scalarBound Λ r₀ M CZ Δ)^2 + |Λ| * M / 2

/--: C_1 is the sum of the radius, scalar and lapse bounds. -/
noncomputable def firstOrderBound (Λ r₀ M CZ Δ : ℝ) : ℝ :=
  radiusBound Λ M CZ Δ + (CZ + Δ * scalarBound Λ r₀ M CZ Δ) +
    scalarBound Λ r₀ M CZ Δ +
    (CZ + Δ * (CZ + lapseMixedBound Λ r₀ M CZ Δ * Δ)) +
    2 * (CZ + lapseMixedBound Λ r₀ M CZ Δ * Δ)

/-- Graph node GT-CONT-AP: a slice of a function differentiable
within the source domain has the frozen u partial as its within-interval derivative. -/
theorem sliceU {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {I : Set ℝ} {x v : ℝ}
    (hf : DifferentiableWithinAt ℝ f D (x,v))
    (hI : ∀ t ∈ I, (t,v) ∈ D) :
    HasDerivWithinAt (fun t => f (t,v)) (partialU D f (x,v)) I x := by
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt x
    ((hasDerivWithinAt_id x I).prodMk (hasDerivWithinAt_const x I v)) hI

/-- Graph node GT-CONT-AP: the corresponding xi slice rule. -/
theorem sliceV {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {I : Set ℝ} {u y : ℝ}
    (hf : DifferentiableWithinAt ℝ f D (u,y))
    (hI : ∀ t ∈ I, (u,t) ∈ D) :
    HasDerivWithinAt (fun t => f (u,t)) (partialV D f (u,y)) I y := by
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt y
    ((hasDerivWithinAt_const y I u).prodMk (hasDerivWithinAt_id y I)) hI

/-- Graph node GT-CONT-AP: FTC on an ordered ray,
with a majorant required only between the endpoints. -/
theorem abs_sub_le_integral {f f' g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hc : ContinuousOn f' (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hle : ∀ x ∈ Ioo a b, |f' x| ≤ g x) :
    |f b - f a| ≤ ∫ x in a..b, g x := by
  have hnorm := Goursat.norm_sub_le_abs_integral_norm (f := f) (f' := f') (a := a) (b := b)
    (by simpa only [uIcc_of_le hab] using hd)
    (by simpa only [uIcc_of_le hab] using hc)
  simp only [Real.norm_eq_abs] at hnorm
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg hab (fun x _ => abs_nonneg (f' x)))] at hnorm
  exact hnorm.trans (intervalIntegral.integral_mono_on_of_le_Ioo hab
    (hc.abs.intervalIntegrable_of_Icc hab) (hg.intervalIntegrable_of_Icc hab) hle)

/-- Graph node GT-CONT-AP: the radius wave equation
has the claimed linear majorant, with no lower bound on the radius needed. -/
theorem radiusMixed_le {k : ℕ} {Λ M : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hM : Ω p ≤ M) :
    |partialU D (partialV D r) p| ≤ |Λ| * M / 2 * |r p| := by
  have he := (hs.2.2.2.2.2.2 p hp).2.1
  have hΩ := hs.2.2.2.2.2.1 p hp
  have e : partialU D (partialV D r) p = Λ * Ω p * r p / 2 := by linarith
  rw [e, abs_div, abs_mul, abs_mul, abs_of_pos hΩ]
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left hM (abs_nonneg Λ), abs_nonneg (r p),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (abs_nonneg Λ)) (abs_nonneg (r p))]

/-- Graph node GT-CONT-AP: the scalar wave equation
has coefficient C_r/(2r_0) once the radius first derivatives are bounded. -/
theorem scalarMixed_le {k : ℕ} {Λ r₀ Cr : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hr₀ : 0 < r₀) (hr : r₀ ≤ r p)
    (hCr : |partialU D r p| + |partialV D r p| ≤ Cr) :
    |partialU D (partialV D φ) p| ≤
      Cr / (2 * r₀) * (|partialU D φ p| + |partialV D φ p|) := by
  have he := (hs.2.2.2.2.2.2 p hp).1
  have hnum : |-(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p| ≤
      Cr * (|partialU D φ p| + |partialV D φ p|) := by
    calc _ ≤ |partialU D r p| * |partialV D φ p| +
        |partialV D r p| * |partialU D φ p| := by
          simpa only [abs_neg, abs_mul] using abs_sub
            (-(partialU D r p * partialV D φ p)) (partialV D r p * partialU D φ p)
      _ ≤ _ := by
        nlinarith [abs_nonneg (partialU D r p), abs_nonneg (partialV D r p),
          abs_nonneg (partialU D φ p), abs_nonneg (partialV D φ p),
          mul_nonneg (abs_nonneg (partialU D r p)) (abs_nonneg (partialU D φ p)),
          mul_nonneg (abs_nonneg (partialV D r p)) (abs_nonneg (partialV D φ p))]
  have habs : 2 * r p * |partialU D (partialV D φ) p| ≤
      Cr * (|partialU D φ p| + |partialV D φ p|) := by
    rw [← abs_of_pos (by linarith : 0 < 2 * r p), ← abs_mul, he]
    exact hnum
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * r₀)).mp
  calc (2 * r₀) * |partialU D (partialV D φ) p|
      ≤ 2 * r p * |partialU D (partialV D φ) p| := by
        nlinarith [abs_nonneg (partialU D (partialV D φ) p)]
    _ ≤ _ := habs
    _ = (2 * r₀) * (Cr / (2 * r₀) * (|partialU D φ p| + |partialV D φ p|)) := by
      field_simp

/-- Graph node GT-CONT-AP: the logarithmic lapse wave
has a constant majorant once the scalar first derivatives are bounded. -/
theorem lapseMixed_le {k : ℕ} {Λ M Cφ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hM : Ω p ≤ M)
    (hφ : |partialU D φ p| + |partialV D φ p| ≤ Cφ) :
    |partialU D (partialV D (fun q => Real.log (Ω q))) p| ≤ Cφ^2 + |Λ| * M / 2 := by
  have he := (hs.2.2.2.2.2.2 p hp).2.2.1
  have hΩ := hs.2.2.2.2.2.1 p hp
  have e : partialU D (partialV D (fun q => Real.log (Ω q))) p =
      -(partialU D φ p * partialV D φ p) + Λ * Ω p / 2 := by linarith
  rw [e]
  calc _ ≤ |partialU D φ p| * |partialV D φ p| + |Λ| * Ω p / 2 := by
        simpa only [abs_neg, abs_mul, abs_div, abs_of_pos hΩ, abs_of_pos (by norm_num : (0:ℝ) < 2)] using
          abs_add_le (-(partialU D φ p * partialV D φ p)) (Λ * Ω p / 2)
    _ ≤ _ := by
      have hC : 0 ≤ Cφ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hφ
      have ha : |partialU D φ p| ≤ Cφ := by linarith [abs_nonneg (partialV D φ p)]
      have hb : |partialV D φ p| ≤ Cφ := by linarith [abs_nonneg (partialU D φ p)]
      have hp' := mul_le_mul ha hb (abs_nonneg _) hC
      have hM' := mul_le_mul_of_nonneg_left hM (abs_nonneg Λ)
      nlinarith

end CriticalCollapse.Ap263
