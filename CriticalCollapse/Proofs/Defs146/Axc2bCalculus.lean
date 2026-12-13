module

public import CriticalCollapse.Proofs.Bnc04b.Commutation

@[expose] public section

namespace CriticalCollapse.Defs146

open Set Ode4

/-- GT-CENTRE-THEOREM L.786: l_1 = a_u Q - b_u P, where
 a=-r_u, b=r_v, P=phi_u and Q=phi_v. -/
noncomputable def axc2bL1 (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  -partialU D (partialU D r) p * partialV D φ p -
    partialU D (partialV D r) p * partialU D φ p

/-- GT-CENTRE-THEOREM L.786: l_2 = a_v Q - b_v P. -/
noncomputable def axc2bL2 (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  -partialV D (partialU D r) p * partialV D φ p -
    partialV D (partialV D r) p * partialU D φ p

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.788–792):
the actual mixed second derivative is C1 on the positive-radius domain,
derived from the C2 wave system by division by 2r. -/
theorem gtCtAxc2b_mixed_contDiffOn {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hrpos : ∀ p ∈ D, 0 < r p)
    (hWave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p +
      partialU D r p*partialV D φ p + partialV D r p*partialU D φ p = 0) :
    ContDiffOn ℝ 1 (partialU D (partialV D φ)) D := by
  have hru := Calc.contDiffOn_partialU hD hr
  have hrv := Calc.contDiffOn_partialV hD hr
  have hP := Calc.contDiffOn_partialU hD hφ
  have hQ := Calc.contDiffOn_partialV hD hφ
  have hquot : ContDiffOn ℝ 1 (fun p =>
      -(partialU D r p * partialV D φ p + partialV D r p * partialU D φ p) /
        (2 * r p)) D := ((hru.mul hQ).add (hrv.mul hP)).neg.div
    (contDiffOn_const.mul (hr.of_le (by norm_num)))
    (fun p hp => mul_ne_zero (by norm_num) (hrpos p hp).ne')
  apply hquot.congr
  intro p hp
  apply (eq_div_iff (mul_ne_zero (by norm_num) (hrpos p hp).ne')).mpr
  linear_combination hWave p hp

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.788–790):
the first differentiated wave equation in an arbitrary direction.
The derivative of M is justified by the preceding regularity lemma. -/
theorem gtCtAxc2b_wave_first {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hrpos : ∀ p ∈ D, 0 < r p)
    (hWave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p +
      partialU D r p*partialV D φ p + partialV D r p*partialU D φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ D) (e : ℝ × ℝ) :
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    2 * (jetPartial D e r p * M p + r p * jetPartial D e M p) +
      jetPartial D e (U r) p * V φ p + U r p * jetPartial D e (V φ) p +
      jetPartial D e (V r) p * U φ p + V r p * jetPartial D e (U φ) p = 0 := by
  have hM := gtCtAxc2b_mixed_contDiffOn hD hr hφ hrpos hWave
  have hru := Calc.contDiffOn_partialU hD hr
  have hrv := Calc.contDiffOn_partialV hD hr
  have hP := Calc.contDiffOn_partialU hD hφ
  have hQ := Calc.contDiffOn_partialV hD hφ
  have dr := hr.differentiableOn (by norm_num) p hp
  have dm := hM.differentiableOn (by norm_num) p hp
  have du := hru.differentiableOn (by norm_num) p hp
  have dv := hrv.differentiableOn (by norm_num) p hp
  have dp := hP.differentiableOn (by norm_num) p hp
  have dq := hQ.differentiableOn (by norm_num) p hp
  have heq : EqOn (fun q => 2 * (r q * partialU D (partialV D φ) q))
      (fun q => -1 * (partialU D r q * partialV D φ q +
        partialV D r q * partialU D φ q)) D := by
    intro q hq
    linear_combination hWave q hq
  have h := jetPartial_congr heq hp e
  rw [jetPartial_const_mul (f := fun q => r q * partialU D (partialV D φ) q)
      (hD p hp) (dr.mul dm) e 2,
    jetPartial_const_mul (f := fun q => partialU D r q * partialV D φ q +
      partialV D r q * partialU D φ q)
      (hD p hp) ((du.mul dq).add (dv.mul dp)) e (-1),
    jetPartial_add (f := fun q => partialU D r q * partialV D φ q)
      (g := fun q => partialV D r q * partialU D φ q)
      (hD p hp) (du.mul dq) (dv.mul dp) e,
    jetPartial_mul (hD p hp) dr dm e,
    jetPartial_mul (hD p hp) du dq e,
    jetPartial_mul (hD p hp) dv dp e] at h
  dsimp only
  linear_combination h

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.789–790):
both actual derivatives of M satisfy the differentiated wave system.
The closure-of-interior clause supplies the source one-sided commutator. -/
theorem gtCtAxc2b_commuted {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 2 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hrpos : ∀ p ∈ D, 0 < r p)
    (hWave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p +
      partialU D r p*partialV D φ p + partialV D r p*partialU D φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    (2*r p*V M p = -U r p*V (V φ) p - 3*V r p*M p + axc2bL2 D r φ p) ∧
    (2*r p*U M p = -3*U r p*M p - V r p*U (U φ) p + axc2bL1 D r φ p) := by
  have hv := gtCtAxc2b_wave_first hD hr hφ hrpos hWave hp (0,1)
  have hu := gtCtAxc2b_wave_first hD hr hφ hrpos hWave hp (1,0)
  change 2*(partialV D r p*partialU D (partialV D φ) p +
    r p*partialV D (partialU D (partialV D φ)) p) +
    partialV D (partialU D r) p*partialV D φ p +
    partialU D r p*partialV D (partialV D φ) p +
    partialV D (partialV D r) p*partialU D φ p +
    partialV D r p*partialV D (partialU D φ) p = 0 at hv
  rw [Calc.partialV_partialU_comm hD hcl hφ hp] at hv
  dsimp only at hu ⊢
  change 2*(partialU D r p*partialU D (partialV D φ) p +
    r p*partialU D (partialU D (partialV D φ)) p) +
    partialU D (partialU D r) p*partialV D φ p +
    partialU D r p*partialU D (partialV D φ) p +
    partialU D (partialV D r) p*partialU D φ p +
    partialV D r p*partialU D (partialU D φ) p = 0 at hu
  unfold axc2bL1 axc2bL2
  constructor
  · linear_combination hv
  · linear_combination hu

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.781–792):
(E-c), (E-d), (E-e) for the actual second derivatives on any positive-radius
rectangle, including one-sided edges. In u,v orientation, -partial_x is
partial_u and partial_y is partial_v. Only closed-domain C2 is assumed. -/
theorem gtCtAxc2b_equations {I J : Set ℝ} {r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hr : ContDiffOn ℝ 2 r (I ×ˢ J)) (hφ : ContDiffOn ℝ 2 φ (I ×ˢ J))
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p)
    (hWave : ∀ p ∈ I ×ˢ J, 2*r p*partialU (I ×ˢ J) (partialV (I ×ˢ J) φ) p +
      partialU (I ×ˢ J) r p*partialV (I ×ˢ J) φ p +
      partialV (I ×ˢ J) r p*partialU (I ×ˢ J) φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    let D := I ×ˢ J
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    HasDerivWithinAt (fun v => (r (p.1,v))^(3/2:ℝ)*M (p.1,v))
      ((r p)^(1/2:ℝ)*(-U r p*V (V φ) p + axc2bL2 D r φ p)/2) J p.2 ∧
    HasDerivWithinAt (fun u => (r (u,p.2))^(1/2:ℝ)*V (V φ) (u,p.2))
      ((r p)^(-(1/2):ℝ)*(-3*V r p*M p + axc2bL2 D r φ p)/2) I p.1 ∧
    HasDerivWithinAt (fun v => (r (p.1,v))^(1/2:ℝ)*U (U φ) (p.1,v))
      ((r p)^(-(1/2):ℝ)*(-3*U r p*M p + axc2bL1 D r φ p)/2) J p.2 := by
  let D := I ×ˢ J
  have ⟨hD,hcl⟩ := bn08_rectangle_calculus hI hJ hIn hJn
  have hM := gtCtAxc2b_mixed_contDiffOn hD hr hφ hrpos hWave
  have hP := Calc.contDiffOn_partialU hD hφ
  have hQ := Calc.contDiffOn_partialV hD hφ
  have baseV : ∀ q ∈ D, HasDerivWithinAt
      (fun u => partialV D φ (u,q.2)) (partialU D (partialV D φ) q) I q.1 :=
    fun q hq => Calc.hasDerivWithinAt_slice_partialU hq.2
      (hQ.differentiableOn (by norm_num) q hq)
  have baseU : ∀ q ∈ D, HasDerivWithinAt
      (fun v => partialU D φ (q.1,v)) (partialU D (partialV D φ) q) J q.2 := by
    intro q hq
    have h := Calc.hasDerivWithinAt_slice_partialV hq.1
      (hP.differentiableOn (by norm_num) q hq)
    rw [Calc.partialV_partialU_comm hD hcl hφ hq] at h
    exact h
  have hdQ := GGGou2.pureV_mixed_derivative hI hJ hJn hD 1 hφ hM baseV p hp
  have hdP := GGGou2.pureU_mixed_derivative hI hJ hIn hD 1 hφ hM baseU p hp
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hdQ hdP
  have hdM := Calc.hasDerivWithinAt_slice_partialV hp.1
    (hM.differentiableOn (by norm_num) p hp)
  have hdR := hr.differentiableOn (by norm_num) p hp
  have hdRV := Calc.hasDerivWithinAt_slice_partialV hp.1 hdR
  have hdRU := Calc.hasDerivWithinAt_slice_partialU hp.2 hdR
  obtain ⟨hv,hu⟩ := gtCtAxc2b_commuted hD hcl hr hφ hrpos hWave hp
  dsimp only at hv hu ⊢
  refine ⟨?_,?_,?_⟩
  · convert Bnc04b.bnc0904_weighted_derivative (a := (3/2:ℝ))
      (F := -partialU D r p * partialV D (partialV D φ) p + axc2bL2 D r φ p) hdRV hdM
      (hrpos p hp) (by linear_combination hv) using 1; norm_num [D]
  · convert Bnc04b.bnc0904_weighted_derivative (a := (1/2:ℝ))
      (F := -3 * partialV D r p * partialU D (partialV D φ) p + axc2bL2 D r φ p) hdRU hdQ
      (hrpos p hp) (by linear_combination hv) using 1; norm_num [D]
  · convert Bnc04b.bnc0904_weighted_derivative (a := (1/2:ℝ))
      (F := -3 * partialU D r p * partialU D (partialV D φ) p + axc2bL1 D r φ p) hdRV hdP
      (hrpos p hp) (by linear_combination hu) using 1; norm_num [D]

end CriticalCollapse.Defs146
