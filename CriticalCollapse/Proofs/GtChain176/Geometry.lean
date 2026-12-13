module

public import CriticalCollapse.Proofs.GtChain176.Scalar

@[expose] public section
namespace CriticalCollapse.GtChain176
open Set GtCt14 GtCore148 GGGou2 CtxHol Loc4b

/--: the once-commuted log lapse remainder, with the
highest scalar derivative separated from the wave forcing. -/
noncomputable def omegaRemainder2 (Λ : ℝ) (Q : Set (ℝ × ℝ)) (d : Bool)
    (Ω r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(pd Q d φ p * phiForcing Q r φ p) + Λ/2 * pd Q d Ω p

/--: the remainder in the transport equation for the
pure third log lapse derivative. It has no pure third scalar factor. -/
noncomputable def omegaRemainder3 (Λ : ℝ) (Q : Set (ℝ × ℝ)) (d : Bool)
    (Ω r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(phiForcing Q r φ p * pd Q d (pd Q d φ) p) +
    pd Q d (omegaRemainder2 Λ Q d Ω r φ) p

/--: the twice-commuted radius remainder after
separating the pure second log lapse derivative. -/
noncomputable def radiusRemainder2 (Λ : ℝ) (Q : Set (ℝ × ℝ)) (d : Bool)
    (Ω r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pd Q d (radiusForcing Λ Ω r) p * pd Q d (fun q => Real.log (Ω q)) p +
    pd Q d (fun q => Λ/2*Ω q*pd Q d r q) p

/--: the remainder in the pure fourth radius
transport equation after separating the pure third log lapse derivative. -/
noncomputable def radiusRemainder3 (Λ : ℝ) (Q : Set (ℝ × ℝ)) (d : Bool)
    (Ω r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  pd Q d (radiusForcing Λ Ω r) p * pd Q d (pd Q d (fun q => Real.log (Ω q))) p +
    pd Q d (radiusRemainder2 Λ Q d Ω r) p

/-- Graph node C3-HOL: differentiating a linear
transport right-hand side isolates the next derivative of the unknown. -/
theorem c3Hol_pd_linear {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    {A Z R : ℝ × ℝ → ℝ} (cA : DifferentiableOn ℝ A Q)
    (cZ : DifferentiableOn ℝ Z Q) (cR : DifferentiableOn ℝ R Q) (d : Bool) :
    EqOn (pd Q d (fun p => A p*Z p+R p))
      (fun p => A p*pd Q d Z p + (pd Q d A p*Z p+pd Q d R p)) Q := by
  intro p hp
  rw [pd_add hQ (f := fun q => A q*Z q) (g := R) (cA.mul cZ) cR d hp]
  dsimp only
  rw [pd_mul hQ cA cZ d hp]
  ring

/-- Graph node C3-HOL: all geometry remainders
have the required C²/C¹ regularity at exactly the classical C³ solution order. -/
theorem c3Hol_geometry_regular {Λ : ℝ} {Q : Set (ℝ × ℝ)}
    (hQ : UniqueDiffOn ℝ Q) {Ω r φ : ℝ × ℝ → ℝ}
    (cΩ : ContDiffOn ℝ 3 Ω Q) (cr : ContDiffOn ℝ 4 r Q) (cp : ContDiffOn ℝ 3 φ Q)
    (hΩ : ∀ p ∈ Q, 0 < Ω p) (hr : ∀ p ∈ Q, 0 < r p) :
    ContDiffOn ℝ 2 (omegaForcing Λ Q Ω φ) Q ∧
    ContDiffOn ℝ 3 (radiusForcing Λ Ω r) Q ∧
    ∀ d : Bool,
      ContDiffOn ℝ 2 (omegaRemainder2 Λ Q d Ω r φ) Q ∧
      ContDiffOn ℝ 1 (omegaRemainder3 Λ Q d Ω r φ) Q ∧
      ContDiffOn ℝ 2 (radiusRemainder2 Λ Q d Ω r) Q ∧
      ContDiffOn ℝ 1 (radiusRemainder3 Λ Q d Ω r) Q := by
  have cw : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) Q := cΩ.log (fun p hp => (hΩ p hp).ne')
  have cF := (c3Hol_scalarRemainders_regular hQ cr cp hr).1
  have cR : ContDiffOn ℝ 3 (radiusForcing Λ Ω r) Q :=
    (contDiffOn_const.mul cΩ).mul (cr.of_le (by norm_num))
  have cW : ContDiffOn ℝ 2 (omegaForcing Λ Q Ω φ) Q :=
    ((pd_contDiffOn hQ cp true).mul (pd_contDiffOn hQ cp false)).neg.add
      (contDiffOn_const.mul (cΩ.of_le (by norm_num)))
  refine ⟨cW,cR,fun d => ?_⟩
  have cP := pd_contDiffOn hQ cp d
  have cPP := pd_contDiffOn hQ cP d
  have cO := pd_contDiffOn hQ cΩ d
  have cW := pd_contDiffOn hQ cw d
  have cWW := pd_contDiffOn hQ cW d
  have cRd := pd_contDiffOn hQ cR d
  have cT : ContDiffOn ℝ 3 (fun q => Λ/2*Ω q*pd Q d r q) Q :=
    (contDiffOn_const.mul cΩ).mul (pd_contDiffOn hQ cr d)
  have cW2 : ContDiffOn ℝ 2 (omegaRemainder2 Λ Q d Ω r φ) Q :=
    (cP.mul cF).neg.add (contDiffOn_const.mul cO)
  have cR2 : ContDiffOn ℝ 2 (radiusRemainder2 Λ Q d Ω r) Q :=
    (cRd.mul cW).add (pd_contDiffOn hQ cT d)
  exact ⟨cW2,((cF.of_le (by norm_num)).mul cPP).neg.add (pd_contDiffOn hQ cW2 d),
    cR2,((cRd.of_le (by norm_num)).mul cWW).add (pd_contDiffOn hQ cR2 d)⟩

/-- Graph node C3-HOL: the first commuted log lapse
forcing is linear in the pure second scalar derivative. -/
theorem c3Hol_omega_commute_once {Λ : ℝ} {Q : Set (ℝ × ℝ)}
    (hQ : UniqueDiffOn ℝ Q) {Ω r φ : ℝ × ℝ → ℝ}
    (cΩ : ContDiffOn ℝ 3 Ω Q) (cp : ContDiffOn ℝ 3 φ Q) (d : Bool)
    (hm : EqOn (pd Q d (pd Q (!d) φ)) (phiForcing Q r φ) Q) :
    EqOn (pd Q d (omegaForcing Λ Q Ω φ))
      (fun p => -(pd Q (!d) φ p)*pd Q d (pd Q d φ) p+omegaRemainder2 Λ Q d Ω r φ p) Q := by
  have cP (b : Bool) := pd_contDiffOn hQ cp b
  have eF : EqOn (omegaForcing Λ Q Ω φ)
      (fun p => (-1 : ℝ)*(pd Q (!d) φ p*pd Q d φ p)+(Λ/2)*Ω p) Q := by
    intro p _
    cases d <;> simp only [omegaForcing,pd,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true] <;> ring
  intro p hp
  rw [pd_congr d eF hp,
    pd_add hQ (f := fun p => (-1 : ℝ)*(pd Q (!d) φ p*pd Q d φ p)) (g := fun p => (Λ/2)*Ω p)
      ((differentiableOn_const (c := (-1:ℝ))).mul ((cP (!d)).differentiableOn (by norm_num) |>.mul ((cP d).differentiableOn (by norm_num))))
      ((differentiableOn_const (c := Λ/2)).mul (cΩ.differentiableOn (by norm_num))) d hp]
  dsimp only
  rw [pd_const_mul hQ (f := fun q => pd Q (!d) φ q*pd Q d φ q) ((cP (!d)).differentiableOn (by norm_num) |>.mul ((cP d).differentiableOn (by norm_num))) (-1) d hp,
    pd_const_mul hQ (cΩ.differentiableOn (by norm_num)) (Λ/2) d hp]
  dsimp only
  rw [pd_mul hQ ((cP (!d)).differentiableOn (by norm_num)) ((cP d).differentiableOn (by norm_num)) d hp,hm hp]
  unfold omegaRemainder2
  ring

/-- Graph node C3-HOL: the twice-commuted log
lapse forcing couples to the pure third scalar derivative with a C¹ remainder. -/
theorem c3Hol_omega_commute_twice {Λ : ℝ} {Q : Set (ℝ × ℝ)}
    (hQ : UniqueDiffOn ℝ Q) {Ω r φ : ℝ × ℝ → ℝ}
    (cΩ : ContDiffOn ℝ 3 Ω Q) (cr : ContDiffOn ℝ 4 r Q) (cp : ContDiffOn ℝ 3 φ Q)
    (hΩ : ∀ p ∈ Q, 0 < Ω p) (hr : ∀ p ∈ Q, 0 < r p) (d : Bool)
    (hm : EqOn (pd Q d (pd Q (!d) φ)) (phiForcing Q r φ) Q) :
    EqOn (pd Q d (pd Q d (omegaForcing Λ Q Ω φ)))
      (fun p => -(pd Q (!d) φ p)*pd Q d (pd Q d (pd Q d φ)) p+omegaRemainder3 Λ Q d Ω r φ p) Q := by
  have cP (b : Bool) := pd_contDiffOn hQ cp b
  have cPP := pd_contDiffOn hQ (cP d) d
  have cR := (c3Hol_geometry_regular (Λ := Λ) hQ cΩ cr cp hΩ hr).2.2 d |>.1
  intro p hp
  rw [pd_congr d (c3Hol_omega_commute_once hQ cΩ cp d hm) hp,
    c3Hol_pd_linear hQ ((cP (!d)).neg.differentiableOn (by norm_num))
      (cPP.differentiableOn (by norm_num)) (cR.differentiableOn (by norm_num)) d hp]
  dsimp only
  have he : pd Q d (fun q => -(pd Q (!d) φ q)) p = -phiForcing Q r φ p := by
    have h := pd_const_mul hQ (f := pd Q (!d) φ) ((cP (!d)).differentiableOn (by norm_num)) (-1) d hp
    simp only [neg_one_mul] at h
    rw [h,hm hp]
  rw [he]
  unfold omegaRemainder3
  ring

/-- Graph node C3-HOL: differentiating the squared
lapse equals the squared lapse times the log lapse derivative. -/
theorem c3Hol_lapse_log_derivative {Q : Set (ℝ × ℝ)} (hQ : UniqueDiffOn ℝ Q)
    {Ω : ℝ × ℝ → ℝ} (cΩ : ContDiffOn ℝ 3 Ω Q)
    (hΩ : ∀ p ∈ Q, 0 < Ω p) (d : Bool) :
    EqOn (pd Q d Ω) (fun p => Ω p*pd Q d (fun q => Real.log (Ω q)) p) Q := by
  have cw := cΩ.log (fun p hp => (hΩ p hp).ne')
  intro p hp
  have he : EqOn Ω (fun q => Real.exp (Real.log (Ω q))) Q :=
    fun q hq => (Real.exp_log (hΩ q hq)).symm
  rw [pd_congr d he hp,pd_exp hQ (cw.differentiableOn (by norm_num)) d hp]
  rw [Real.exp_log (hΩ p hp)]

/-- Graph node C3-HOL: first differentiation of
the radius forcing separates the log lapse derivative. -/
theorem c3Hol_radius_commute_once {Λ : ℝ} {Q : Set (ℝ × ℝ)}
    (hQ : UniqueDiffOn ℝ Q) {Ω r : ℝ × ℝ → ℝ}
    (cΩ : ContDiffOn ℝ 3 Ω Q) (cr : ContDiffOn ℝ 4 r Q)
    (hΩ : ∀ p ∈ Q, 0 < Ω p) (d : Bool) :
    EqOn (pd Q d (radiusForcing Λ Ω r))
      (fun p => radiusForcing Λ Ω r p*pd Q d (fun q => Real.log (Ω q)) p+
        Λ/2*Ω p*pd Q d r p) Q := by
  intro p hp
  have he : EqOn (radiusForcing Λ Ω r) (fun q => (Λ/2)*(Ω q*r q)) Q := by
    intro q _; unfold radiusForcing; ring
  rw [pd_congr d he hp,
    pd_const_mul hQ (f := fun q => Ω q*r q) ((cΩ.differentiableOn (by norm_num)).mul (cr.differentiableOn (by norm_num))) (Λ/2) d hp]
  dsimp only
  rw [pd_mul hQ (cΩ.differentiableOn (by norm_num)) (cr.differentiableOn (by norm_num)) d hp,
    c3Hol_lapse_log_derivative hQ cΩ hΩ d hp]
  unfold radiusForcing
  ring

/-- Graph node C3-HOL: the twice-commuted radius
forcing is linear in the pure second log lapse derivative. -/
theorem c3Hol_radius_commute_twice {Λ : ℝ} {Q : Set (ℝ × ℝ)}
    (hQ : UniqueDiffOn ℝ Q) {Ω r : ℝ × ℝ → ℝ}
    (cΩ : ContDiffOn ℝ 3 Ω Q) (cr : ContDiffOn ℝ 4 r Q)
    (hΩ : ∀ p ∈ Q, 0 < Ω p) (d : Bool) :
    EqOn (pd Q d (pd Q d (radiusForcing Λ Ω r)))
      (fun p => radiusForcing Λ Ω r p*pd Q d (pd Q d (fun q => Real.log (Ω q))) p+
        radiusRemainder2 Λ Q d Ω r p) Q := by
  have cw := cΩ.log (fun p hp => (hΩ p hp).ne')
  have cR : ContDiffOn ℝ 3 (radiusForcing Λ Ω r) Q :=
    (contDiffOn_const.mul cΩ).mul (cr.of_le (by norm_num))
  have cT : ContDiffOn ℝ 3 (fun p => Λ/2*Ω p*pd Q d r p) Q :=
    (contDiffOn_const.mul cΩ).mul (pd_contDiffOn hQ cr d)
  intro p hp
  rw [pd_congr d (c3Hol_radius_commute_once hQ cΩ cr hΩ d) hp,
    c3Hol_pd_linear hQ (cR.differentiableOn (by norm_num))
      ((pd_contDiffOn hQ cw d).differentiableOn (by norm_num)) (cT.differentiableOn (by norm_num)) d hp]
  rfl

/-- Graph node C3-HOL: the thrice-commuted radius
forcing couples to the pure third log lapse jet, with a C¹ remainder. -/
theorem c3Hol_radius_commute_thrice {Λ : ℝ} {Q : Set (ℝ × ℝ)}
    (hQ : UniqueDiffOn ℝ Q) {Ω r φ : ℝ × ℝ → ℝ}
    (cΩ : ContDiffOn ℝ 3 Ω Q) (cr : ContDiffOn ℝ 4 r Q) (cp : ContDiffOn ℝ 3 φ Q)
    (hΩ : ∀ p ∈ Q, 0 < Ω p) (hr : ∀ p ∈ Q, 0 < r p) (d : Bool) :
    EqOn (pd Q d (pd Q d (pd Q d (radiusForcing Λ Ω r))))
      (fun p => radiusForcing Λ Ω r p*pd Q d (pd Q d (pd Q d (fun q => Real.log (Ω q)))) p+
        radiusRemainder3 Λ Q d Ω r p) Q := by
  have cw := cΩ.log (fun p hp => (hΩ p hp).ne')
  have creg := c3Hol_geometry_regular (Λ := Λ) hQ cΩ cr cp hΩ hr
  intro p hp
  rw [pd_congr d (c3Hol_radius_commute_twice hQ cΩ cr hΩ d) hp,
    c3Hol_pd_linear hQ (creg.2.1.differentiableOn (by norm_num))
      ((pd_contDiffOn hQ (pd_contDiffOn hQ cw d) d).differentiableOn (by norm_num))
      ((creg.2.2 d).2.2.1.differentiableOn (by norm_num)) d hp]
  rfl

end CriticalCollapse.GtChain176
