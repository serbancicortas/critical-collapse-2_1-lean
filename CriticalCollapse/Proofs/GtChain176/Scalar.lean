module

public import CriticalCollapse.Proofs.GtCore148.HigherWords
public import CriticalCollapse.Proofs.CtxHol2.TopDerivatives
public import CriticalCollapse.Proofs.CtxHol3.Transport

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b

/--: the coefficient of the highest scalar jet, with d
specifying the pure differentiation direction and !d the transport direction. -/
noncomputable def scalarCoeff (Q : Set (ℝ × ℝ)) (d : Bool)
    (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(pd Q (!d) r p / (2*r p))

/--: the lower-order remainder after commuting the
scalar equation once in the pure direction d. -/
noncomputable def scalarRemainder2 (Q : Set (ℝ × ℝ)) (d : Bool)
    (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pd Q d (scalarCoeff Q d r) p * pd Q d φ p +
  pd Q d (scalarCoeff Q (!d) r) p * pd Q (!d) φ p +
  scalarCoeff Q (!d) r p * phiForcing Q r φ p

/--: the remainder b_phi in the pure third scalar
transport equation, obtained by one more differentiation of the previous equation. -/
noncomputable def scalarRemainder3 (Q : Set (ℝ × ℝ)) (d : Bool)
    (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pd Q d (scalarCoeff Q d r) p * pd Q d (pd Q d φ) p +
    pd Q d (scalarRemainder2 Q d r φ) p

/-- Graph node C3-HOL: the scalar forcing is the sum
of its two characteristic linear terms. -/
theorem c3Hol_scalarForcing_eq (Q : Set (ℝ × ℝ)) (d : Bool)
    (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    phiForcing Q r φ p = scalarCoeff Q d r p * pd Q d φ p +
      scalarCoeff Q (!d) r p * pd Q (!d) φ p := by
  cases d <;> simp only [scalarCoeff,phiForcing,pd,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true] <;> ring

/-- Graph node C3-HOL: scalar transport coefficients
lose only one radius derivative, on the original domain. -/
theorem c3Hol_scalarCoeff_regular {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    {n : ℕ} {r : ℝ × ℝ → ℝ} (cr : ContDiffOn ℝ (n+1 : ℕ) r Q)
    (hr : ∀ p ∈ Q, 0 < r p) (d : Bool) :
    ContDiffOn ℝ n (scalarCoeff Q d r) Q := by
  exact ((pd_contDiffOn hQ cr (!d)).div
    (contDiffOn_const.mul (cr.of_le (by norm_cast; omega)))
    (fun p hp => mul_ne_zero (by norm_num) (hr p hp).ne')).neg

/-- Graph node C3-HOL: at C³ regularity the scalar
forcing is C², both once-commuted remainders are C², and both third-jet
remainders are C¹. This uses C⁴ radius and C³ scalar, with no fourth scalar derivative. -/
theorem c3Hol_scalarRemainders_regular {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    {r φ : ℝ × ℝ → ℝ} (cr : ContDiffOn ℝ 4 r Q) (cp : ContDiffOn ℝ 3 φ Q)
    (hr : ∀ p ∈ Q, 0 < r p) :
    ContDiffOn ℝ 2 (phiForcing Q r φ) Q ∧
    ∀ d : Bool, ContDiffOn ℝ 2 (scalarRemainder2 Q d r φ) Q ∧
      ContDiffOn ℝ 1 (scalarRemainder3 Q d r φ) Q := by
  have ca (d : Bool) : ContDiffOn ℝ 3 (scalarCoeff Q d r) Q :=
    c3Hol_scalarCoeff_regular hQ cr hr d
  have cp1 (d : Bool) : ContDiffOn ℝ 2 (pd Q d φ) Q := pd_contDiffOn hQ cp d
  have cf : ContDiffOn ℝ 2 (phiForcing Q r φ) Q := by
    have hc := ((ca true).of_le (by norm_num)).mul (cp1 true) |>.add
      (((ca false).of_le (by norm_num)).mul (cp1 false))
    exact hc.congr (fun p _ => c3Hol_scalarForcing_eq Q true r φ p)
  refine ⟨cf,fun d => ?_⟩
  have c2 : ContDiffOn ℝ 2 (scalarRemainder2 Q d r φ) Q :=
    (((pd_contDiffOn hQ (ca d) d).mul (cp1 d)).add
      ((pd_contDiffOn hQ (ca (!d)) d).mul (cp1 (!d)))).add
      (((ca (!d)).of_le (by norm_num)).mul cf)
  refine ⟨c2,?_⟩
  exact (((pd_contDiffOn hQ (ca d) d).of_le (by norm_num)).mul
    (pd_contDiffOn hQ (cp1 d) d)).add (pd_contDiffOn hQ c2 d)

/-- Graph node C3-HOL: the mixed scalar equation
holds in either order on the closed rectangle. -/
theorem c3Hol_scalar_mixed {Λ u₀ u₁ v₀ v₁ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hu : u₀ < u₁) (hv : v₀ < v₁)
    (hs : IsDoubleNullSolution 3 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω r φ)
    (hr : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁, 0 < r p) (d : Bool) :
    EqOn (pd (Icc u₀ u₁ ×ˢ Icc v₀ v₁) d
      (pd (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (!d) φ))
      (phiForcing (Icc u₀ u₁ ×ˢ Icc v₀ v₁) r φ) (Icc u₀ u₁ ×ˢ Icc v₀ v₁) := by
  have hs2 : IsDoubleNullSolution 2 Λ (Icc u₀ u₁ ×ˢ Icc v₀ v₁) Ω r φ :=
    ⟨by norm_num,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2⟩
  cases d
  · intro p hp
    change partialV _ (partialU _ φ) p = _
    rw [Calc.partialV_partialU_comm hs.2.1 (ctxHol_rectangle_closure_interior hu hv)
      (hs.2.2.2.2.1.of_le (by norm_num)) hp]
    exact (ctxHol_mixed_equations hs2 hr).1 hp
  · exact (ctxHol_mixed_equations hs2 hr).1

/-- Graph node C3-HOL: commuting the scalar wave
forcing once isolates the pure second scalar derivative. -/
theorem c3Hol_scalar_commute_once {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    {r φ : ℝ × ℝ → ℝ} (cr : ContDiffOn ℝ 4 r Q) (cp : ContDiffOn ℝ 3 φ Q)
    (hr : ∀ p ∈ Q, 0 < r p) (d : Bool)
    (hm : EqOn (pd Q d (pd Q (!d) φ)) (phiForcing Q r φ) Q) :
    EqOn (pd Q d (phiForcing Q r φ))
      (fun p => scalarCoeff Q d r p * pd Q d (pd Q d φ) p + scalarRemainder2 Q d r φ p) Q := by
  have ca (b : Bool) : ContDiffOn ℝ 3 (scalarCoeff Q b r) Q := c3Hol_scalarCoeff_regular hQ cr hr b
  have cf (b : Bool) : ContDiffOn ℝ 2 (pd Q b φ) Q := pd_contDiffOn hQ cp b
  intro p hp
  rw [pd_congr d (fun q _ => c3Hol_scalarForcing_eq Q d r φ q) hp,
    pd_add hQ (f := fun q => scalarCoeff Q d r q * pd Q d φ q)
      (g := fun q => scalarCoeff Q (!d) r q * pd Q (!d) φ q) ((ca d).differentiableOn (by norm_num) |>.mul ((cf d).differentiableOn (by norm_num)))
      ((ca (!d)).differentiableOn (by norm_num) |>.mul ((cf (!d)).differentiableOn (by norm_num))) d hp]
  dsimp only
  rw [pd_mul hQ ((ca d).differentiableOn (by norm_num)) ((cf d).differentiableOn (by norm_num)) d hp]
  rw [pd_mul hQ ((ca (!d)).differentiableOn (by norm_num)) ((cf (!d)).differentiableOn (by norm_num)) d hp,
    hm hp]
  unfold scalarRemainder2
  ring

/-- Graph node C3-HOL: commuting the forcing twice
isolates the pure third scalar derivative, with a C¹ remainder. -/
theorem c3Hol_scalar_commute_twice {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    {r φ : ℝ × ℝ → ℝ} (cr : ContDiffOn ℝ 4 r Q) (cp : ContDiffOn ℝ 3 φ Q)
    (hr : ∀ p ∈ Q, 0 < r p) (d : Bool)
    (hm : EqOn (pd Q d (pd Q (!d) φ)) (phiForcing Q r φ) Q) :
    EqOn (pd Q d (pd Q d (phiForcing Q r φ)))
      (fun p => scalarCoeff Q d r p * pd Q d (pd Q d (pd Q d φ)) p + scalarRemainder3 Q d r φ p) Q := by
  have ca : ContDiffOn ℝ 3 (scalarCoeff Q d r) Q := c3Hol_scalarCoeff_regular hQ cr hr d
  have cf := pd_contDiffOn hQ (pd_contDiffOn hQ cp d) d
  have c2 := (c3Hol_scalarRemainders_regular hQ cr cp hr).2 d |>.1
  intro p hp
  rw [pd_congr d (c3Hol_scalar_commute_once hQ cr cp hr d hm) hp,
    pd_add hQ (f := fun q => scalarCoeff Q d r q * pd Q d (pd Q d φ) q)
      (g := scalarRemainder2 Q d r φ) ((ca.differentiableOn (by norm_num)).mul (cf.differentiableOn (by norm_num)))
      (c2.differentiableOn (by norm_num)) d hp]
  dsimp only
  rw [pd_mul hQ (ca.differentiableOn (by norm_num)) (cf.differentiableOn (by norm_num)) d hp]
  unfold scalarRemainder3
  ring

end CriticalCollapse.GtChain176
