module

public import CriticalCollapse.Proofs.Ode4.JetCalculus
public import CriticalCollapse.Proofs.Axc3.Algebra
public import CriticalCollapse.Proofs.GGGou2.Identities
public import CriticalCollapse.Proofs.Ode4.BN08JetTransport

@[expose] public section

namespace CriticalCollapse.Bnc04b

open Set Ode4

/-- Graph node BNC09-04: on a positive-radius domain,
the wave equation improves the mixed scalar derivative to C2 from C3
regularity of r and phi. All derivatives and regularity are within-domain. -/
theorem bnc0904_mixed_contDiffOn {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hrpos : ∀ p ∈ D, 0 < r p)
    (hWave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p +
      partialU D r p*partialV D φ p + partialV D r p*partialU D φ p = 0) :
    ContDiffOn ℝ 2 (partialU D (partialV D φ)) D := by
  have hru := DoubleNull.contDiffOn_partialU (n := 2) hr hD
  have hrv := DoubleNull.contDiffOn_partialV (n := 2) hr hD
  have hP := DoubleNull.contDiffOn_partialU (n := 2) hφ hD
  have hQ := DoubleNull.contDiffOn_partialV (n := 2) hφ hD
  have hquot : ContDiffOn ℝ 2 (fun p =>
      -(partialU D r p * partialV D φ p + partialV D r p * partialU D φ p) /
        (2 * r p)) D := ((hru.mul hQ).add (hrv.mul hP)).neg.div
    (contDiffOn_const.mul (hr.of_le (by norm_num)))
    (fun p hp => mul_ne_zero (by norm_num) (hrpos p hp).ne')
  apply hquot.congr
  intro p hp
  apply (eq_div_iff (mul_ne_zero (by norm_num) (hrpos p hp).ne')).mpr
  linear_combination hWave p hp

/-- Graph node BNC09-04: the function-level twice
differentiated wave equation, in arbitrary coordinate directions, on r>0.
The fourth mixed derivatives are actual within-domain derivatives of M;
their existence follows from `bnc0904_mixed_contDiffOn`, not an extra premise. -/
theorem bnc0904_wave_second {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hrpos : ∀ p ∈ D, 0 < r p)
    (hWave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p +
      partialU D r p*partialV D φ p + partialV D r p*partialU D φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ D) (a b : ℝ × ℝ) :
    2 * (jetPartial D a (jetPartial D b r) p * partialU D (partialV D φ) p +
      jetPartial D b r p * jetPartial D a (partialU D (partialV D φ)) p +
      jetPartial D a r p * jetPartial D b (partialU D (partialV D φ)) p +
      r p * jetPartial D a (jetPartial D b (partialU D (partialV D φ))) p) =
    -(jetPartial D a (jetPartial D b (partialU D r)) p * partialV D φ p +
      jetPartial D b (partialU D r) p * jetPartial D a (partialV D φ) p +
      jetPartial D a (partialU D r) p * jetPartial D b (partialV D φ) p +
      partialU D r p * jetPartial D a (jetPartial D b (partialV D φ)) p) -
    (jetPartial D a (jetPartial D b (partialV D r)) p * partialU D φ p +
      jetPartial D b (partialV D r) p * jetPartial D a (partialU D φ) p +
      jetPartial D a (partialV D r) p * jetPartial D b (partialU D φ) p +
      partialV D r p * jetPartial D a (jetPartial D b (partialU D φ)) p) := by
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hM := bnc0904_mixed_contDiffOn hD hr hφ hrpos hWave
  have hru := DoubleNull.contDiffOn_partialU (n := 2) hr hD
  have hrv := DoubleNull.contDiffOn_partialV (n := 2) hr hD
  have hP := DoubleNull.contDiffOn_partialU (n := 2) hφ hD
  have hQ := DoubleNull.contDiffOn_partialV (n := 2) hφ hD
  have heq : EqOn (fun q => 2 * (r q * partialU D (partialV D φ) q))
      (fun q => -1 * (partialU D r q * partialV D φ q +
        partialV D r q * partialU D φ q)) D := by
    intro q hq
    linear_combination hWave q hq
  have hsecond := jetPartial_congr (fun q hq => jetPartial_congr heq hq b) hp a
  rw [jetPartial_second_const_mul ((hr2.mul hM).differentiableOn (by norm_num))
      ((contDiffOn_jetPartial (n := 1) (hr2.mul hM) hD b).differentiableOn
        (by norm_num) p hp) hD hp a 2,
    jetPartial_second_const_mul (((hru.mul hQ).add (hrv.mul hP)).differentiableOn
      (by norm_num))
      ((contDiffOn_jetPartial (n := 1) ((hru.mul hQ).add (hrv.mul hP)) hD b).differentiableOn
        (by norm_num) p hp) hD hp a (-1),
    jetPartial_second_add (hru.mul hQ) (hrv.mul hP) hD hp a b,
    jetPartial_second_mul hr2 hM hD hp a b,
    jetPartial_second_mul hru hQ hD hp a b,
    jetPartial_second_mul hrv hP hD hp a b] at hsecond
  linarith

/-- Graph node BNC09-04: cyclic reordering of
three frozen partials uses only C3 within the domain. -/
theorem bnc0904_third_reorder {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) (a b c : ℝ × ℝ) :
    jetPartial D a (jetPartial D b (jetPartial D c f)) p =
      jetPartial D c (jetPartial D a (jetPartial D b f)) p := by
  rw [jetPartial_comm_inner hf hD hp hpi a b c]
  exact jetPartial_comm (contDiffOn_jetPartial (n := 2) hf hD b) hD hp hpi a c

/-- Graph node BNC09-04: the L02 commuted
identity for actual functions, obtained by differentiating the wave equation,
with the fourth derivative represented by V(V(M)). -/
theorem bnc0904_commuted02_function {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hrpos : ∀ p ∈ D, 0 < r p)
    (hWave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p +
      partialU D r p*partialV D φ p + partialV D r p*partialU D φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    2*r p*V (V M) p = -U r p*V (V (V φ)) p - 5*V r p*V M p +
      (-2*U (V r) p*V (V φ) p - 4*V (V r) p*M p -
        U (V (V r)) p*V φ p - V (V (V r)) p*U φ p) := by
  have hsecond := bnc0904_wave_second hD hr hφ hrpos hWave hp (0,1) (0,1)
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hφ2 : ContDiffOn ℝ 2 φ D := hφ.of_le (by norm_num)
  have hrcomm := jetPartial_comm hr2 hD hp hpi (0,1) (1,0)
  have hφcomm := jetPartial_comm hφ2 hD hp hpi (0,1) (1,0)
  have hrthird := bnc0904_third_reorder hD hr hp hpi (0,1) (0,1) (1,0)
  have hφthird := jetPartial_comm_inner hφ hD hp hpi (0,1) (0,1) (1,0)
  change partialV D (partialU D r) p = partialU D (partialV D r) p at hrcomm
  change partialV D (partialU D φ) p = partialU D (partialV D φ) p at hφcomm
  change partialV D (partialV D (partialU D r)) p =
    partialU D (partialV D (partialV D r)) p at hrthird
  change partialV D (partialV D (partialU D φ)) p =
    partialV D (partialU D (partialV D φ)) p at hφthird
  change 2 * (partialV D (partialV D r) p * partialU D (partialV D φ) p +
    partialV D r p * partialV D (partialU D (partialV D φ)) p +
    partialV D r p * partialV D (partialU D (partialV D φ)) p +
    r p * partialV D (partialV D (partialU D (partialV D φ))) p) = _ at hsecond
  change _ = -(partialV D (partialV D (partialU D r)) p * partialV D φ p +
    partialV D (partialU D r) p * partialV D (partialV D φ) p +
    partialV D (partialU D r) p * partialV D (partialV D φ) p +
    partialU D r p * partialV D (partialV D (partialV D φ)) p) -
    (partialV D (partialV D (partialV D r)) p * partialU D φ p +
    partialV D (partialV D r) p * partialV D (partialU D φ) p +
    partialV D (partialV D r) p * partialV D (partialU D φ) p +
    partialV D r p * partialV D (partialV D (partialU D φ)) p) at hsecond
  rw [hrcomm, hφcomm, hrthird, hφthird] at hsecond
  dsimp only
  have h := Axc3.bnc0904_commuted02 (r p) (partialU D r p) (partialV D r p)
    (partialU D (partialV D r) p) (partialV D (partialV D r) p)
    (partialU D (partialV D (partialV D r)) p) (partialV D (partialV D (partialV D r)) p)
    (partialU D φ p) (partialV D φ p) (partialU D (partialV D φ) p)
    (partialV D (partialV D φ) p) (partialV D (partialU D (partialV D φ)) p)
    (partialV D (partialV D (partialV D φ)) p)
    (partialV D (partialV D (partialU D (partialV D φ))) p) (by linear_combination hsecond)
  convert h using 1
  ring

/-- Graph node BNC09-04: the L11 commuted
identity for actual functions and within-domain derivatives. -/
theorem bnc0904_commuted11_function {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hrpos : ∀ p ∈ D, 0 < r p)
    (hWave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p +
      partialU D r p*partialV D φ p + partialV D r p*partialU D φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    2*r p*U (V M) p = -3*U r p*V M p - 3*V r p*U M p +
      (-4*U (V r) p*M p - U (U r) p*V (V φ) p - V (V r) p*U (U φ) p -
        U (U (V r)) p*V φ p - U (V (V r)) p*U φ p) := by
  have hsecond := bnc0904_wave_second hD hr hφ hrpos hWave hp (1,0) (0,1)
  have hrcomm := jetPartial_comm (hr.of_le (by norm_num) : ContDiffOn ℝ 2 r D)
    hD hp hpi (0,1) (1,0)
  have hφcomm := jetPartial_comm (hφ.of_le (by norm_num) : ContDiffOn ℝ 2 φ D)
    hD hp hpi (0,1) (1,0)
  have hrthird := jetPartial_comm_inner hr hD hp hpi (1,0) (0,1) (1,0)
  have hφthird := jetPartial_comm_inner hφ hD hp hpi (1,0) (0,1) (1,0)
  have hQthird := jetPartial_comm (contDiffOn_jetPartial (n := 2) hφ hD (0,1))
    hD hp hpi (1,0) (0,1)
  change partialV D (partialU D r) p = partialU D (partialV D r) p at hrcomm
  change partialV D (partialU D φ) p = partialU D (partialV D φ) p at hφcomm
  change partialU D (partialV D (partialU D r)) p =
    partialU D (partialU D (partialV D r)) p at hrthird
  change partialU D (partialV D (partialU D φ)) p =
    partialU D (partialU D (partialV D φ)) p at hφthird
  change partialU D (partialV D (partialV D φ)) p =
    partialV D (partialU D (partialV D φ)) p at hQthird
  change 2 * (partialU D (partialV D r) p * partialU D (partialV D φ) p +
    partialV D r p * partialU D (partialU D (partialV D φ)) p +
    partialU D r p * partialV D (partialU D (partialV D φ)) p +
    r p * partialU D (partialV D (partialU D (partialV D φ))) p) =
    -(partialU D (partialV D (partialU D r)) p * partialV D φ p +
    partialV D (partialU D r) p * partialU D (partialV D φ) p +
    partialU D (partialU D r) p * partialV D (partialV D φ) p +
    partialU D r p * partialU D (partialV D (partialV D φ)) p) -
    (partialU D (partialV D (partialV D r)) p * partialU D φ p +
    partialV D (partialV D r) p * partialU D (partialU D φ) p +
    partialU D (partialV D r) p * partialV D (partialU D φ) p +
    partialV D r p * partialU D (partialV D (partialU D φ)) p) at hsecond
  rw [hrcomm, hφcomm, hrthird, hφthird, hQthird] at hsecond
  dsimp only
  have h := Axc3.bnc0904_commuted11 (r p) (partialU D r p) (partialV D r p)
    (partialU D (partialU D r) p) (partialU D (partialV D r) p)
    (partialV D (partialV D r) p) (partialU D (partialU D (partialV D r)) p)
    (partialU D (partialV D (partialV D r)) p) (partialU D φ p) (partialV D φ p)
    (partialU D (partialV D φ) p) (partialU D (partialU D φ) p)
    (partialV D (partialV D φ) p) (partialU D (partialU D (partialV D φ)) p)
    (partialV D (partialU D (partialV D φ)) p)
    (partialU D (partialV D (partialU D (partialV D φ))) p) (by linear_combination hsecond)
  convert h using 1
  ring

/-- Graph node BNC09-04: the L20 commuted
identity for actual functions and within-domain derivatives. -/
theorem bnc0904_commuted20_function {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hrpos : ∀ p ∈ D, 0 < r p)
    (hWave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p +
      partialU D r p*partialV D φ p + partialV D r p*partialU D φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    2*r p*U (U M) p = -5*U r p*U M p - V r p*U (U (U φ)) p +
      (-4*U (U r) p*M p - 2*U (V r) p*U (U φ) p -
        U (U (U r)) p*V φ p - U (U (V r)) p*U φ p) := by
  have hsecond := bnc0904_wave_second hD hr hφ hrpos hWave hp (1,0) (1,0)
  change 2 * (partialU D (partialU D r) p * partialU D (partialV D φ) p +
    partialU D r p * partialU D (partialU D (partialV D φ)) p +
    partialU D r p * partialU D (partialU D (partialV D φ)) p +
    r p * partialU D (partialU D (partialU D (partialV D φ))) p) =
    -(partialU D (partialU D (partialU D r)) p * partialV D φ p +
    partialU D (partialU D r) p * partialU D (partialV D φ) p +
    partialU D (partialU D r) p * partialU D (partialV D φ) p +
    partialU D r p * partialU D (partialU D (partialV D φ)) p) -
    (partialU D (partialU D (partialV D r)) p * partialU D φ p +
    partialU D (partialV D r) p * partialU D (partialU D φ) p +
    partialU D (partialV D r) p * partialU D (partialU D φ) p +
    partialV D r p * partialU D (partialU D (partialU D φ)) p) at hsecond
  dsimp only
  have h := Axc3.bnc0904_commuted20 (r p) (partialU D r p) (partialV D r p)
    (partialU D (partialU D r) p) (partialU D (partialV D r) p)
    (partialU D (partialU D (partialU D r)) p) (partialU D (partialU D (partialV D r)) p)
    (partialU D φ p) (partialV D φ p) (partialU D (partialV D φ) p)
    (partialU D (partialU D φ) p) (partialU D (partialU D (partialU D φ)) p)
    (partialU D (partialU D (partialV D φ)) p)
    (partialU D (partialU D (partialU D (partialV D φ))) p) (by linear_combination hsecond)
  convert h using 1
  ring

/-- The source L02 in the order-three transport system,. -/
noncomputable def thirdSource02 (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -2*partialU D (partialV D r) p*partialV D (partialV D φ) p -
  4*partialV D (partialV D r) p*partialU D (partialV D φ) p -
  partialU D (partialV D (partialV D r)) p*partialV D φ p -
  partialV D (partialV D (partialV D r)) p*partialU D φ p

/-- The source L11 in the order-three transport system,. -/
noncomputable def thirdSource11 (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -4*partialU D (partialV D r) p*partialU D (partialV D φ) p -
  partialU D (partialU D r) p*partialV D (partialV D φ) p -
  partialV D (partialV D r) p*partialU D (partialU D φ) p -
  partialU D (partialU D (partialV D r)) p*partialV D φ p -
  partialU D (partialV D (partialV D r)) p*partialU D φ p

/-- The source L20 in the order-three transport system,. -/
noncomputable def thirdSource20 (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -4*partialU D (partialU D r) p*partialU D (partialV D φ) p -
  2*partialU D (partialV D r) p*partialU D (partialU D φ) p -
  partialU D (partialU D (partialU D r)) p*partialV D φ p -
  partialU D (partialU D (partialV D r)) p*partialU D φ p

/-- Graph node BNC09-04: all four differential
transport equations on a positive-radius rectangle. Top pure third jets have
one-sided slice derivatives obtained by Schwarz–Peano. No C4 premise is used. -/
theorem bnc0904_transport_derivatives {I J : Set ℝ} {r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hr : ContDiffOn ℝ 3 r (I ×ˢ J)) (hφ : ContDiffOn ℝ 3 φ (I ×ˢ J))
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p)
    (hWave : ∀ p ∈ I ×ˢ J, 2*r p*partialU (I ×ˢ J) (partialV (I ×ˢ J) φ) p +
      partialU (I ×ˢ J) r p*partialV (I ×ˢ J) φ p +
      partialV (I ×ˢ J) r p*partialU (I ×ˢ J) φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    let U := partialU (I ×ˢ J)
    let V := partialV (I ×ˢ J)
    let M := U (V φ)
    let T2 := V M
    let T3 := V (V (V φ))
    let T1 := U M
    let T0 := U (U (U φ))
    HasDerivWithinAt (fun v => T2 (p.1,v))
      ((-U r p*T3 p - 5*V r p*T2 p + thirdSource02 (I ×ˢ J) r φ p)/(2*r p)) J p.2 ∧
    HasDerivWithinAt (fun u => T3 (u,p.2))
      ((-U r p*T3 p - 5*V r p*T2 p + thirdSource02 (I ×ˢ J) r φ p)/(2*r p)) I p.1 ∧
    HasDerivWithinAt (fun v => T1 (p.1,v))
      ((-3*U r p*T2 p - 3*V r p*T1 p + thirdSource11 (I ×ˢ J) r φ p)/(2*r p)) J p.2 ∧
    HasDerivWithinAt (fun v => T0 (p.1,v))
      ((-5*U r p*T1 p - V r p*T0 p + thirdSource20 (I ×ˢ J) r φ p)/(2*r p)) J p.2 := by
  let D := I ×ˢ J
  have hD := (Ode4.bn08_rectangle_calculus hI hJ hIn hJn).1
  have hcl := (Ode4.bn08_rectangle_calculus hI hJ hIn hJn).2
  have hM := bnc0904_mixed_contDiffOn hD hr hφ hrpos hWave
  have hT2 := DoubleNull.contDiffOn_partialV (n := 1) hM hD
  have hT1 := DoubleNull.contDiffOn_partialU (n := 1) hM hD
  have hP := DoubleNull.contDiffOn_partialU (n := 2) hφ hD
  have hQ := DoubleNull.contDiffOn_partialV (n := 2) hφ hD
  have hφ2 : ContDiffOn ℝ 2 φ D := hφ.of_le (by norm_num)
  have baseV : ∀ q ∈ D, HasDerivWithinAt
      (fun u => partialV D φ (u,q.2)) (partialU D (partialV D φ) q) I q.1 :=
    fun q hq => Calc.hasDerivWithinAt_slice_partialU hq.2 (hQ.differentiableOn (by norm_num) q hq)
  have baseU : ∀ q ∈ D, HasDerivWithinAt
      (fun v => partialU D φ (q.1,v)) (partialU D (partialV D φ) q) J q.2 := by
    intro q hq
    have h := Calc.hasDerivWithinAt_slice_partialV hq.1 (hP.differentiableOn (by norm_num) q hq)
    rw [Calc.partialV_partialU_comm hD hcl hφ2 hq] at h
    exact h
  have ht3 := GGGou2.pureV_mixed_derivative hI hJ hJn hD 2 hφ hM baseV p hp
  have ht0 := GGGou2.pureU_mixed_derivative hI hJ hIn hD 2 hφ hM baseU p hp
  have ht2 := Calc.hasDerivWithinAt_slice_partialV hp.1 (hT2.differentiableOn (by norm_num) p hp)
  have ht1 := Calc.hasDerivWithinAt_slice_partialV hp.1 (hT1.differentiableOn (by norm_num) p hp)
  have e02 := bnc0904_commuted02_function hD hr hφ hrpos hWave hp (hcl hp)
  have e11 := bnc0904_commuted11_function hD hr hφ hrpos hWave hp (hcl hp)
  have e20 := bnc0904_commuted20_function hD hr hφ hrpos hWave hp
  have hne : 2*r p ≠ 0 := mul_ne_zero (by norm_num) (hrpos p hp).ne'
  have e02' : partialV D (partialV D (partialU D (partialV D φ))) p =
      (-partialU D r p*partialV D (partialV D (partialV D φ)) p -
      5*partialV D r p*partialV D (partialU D (partialV D φ)) p + thirdSource02 D r φ p)/(2*r p) := by
    apply (eq_div_iff hne).mpr
    dsimp only [thirdSource02,D]
    dsimp only at e02
    linear_combination e02
  have e11' : partialV D (partialU D (partialU D (partialV D φ))) p =
      (-3*partialU D r p*partialV D (partialU D (partialV D φ)) p -
      3*partialV D r p*partialU D (partialU D (partialV D φ)) p + thirdSource11 D r φ p)/(2*r p) := by
    rw [Calc.partialV_partialU_comm hD hcl hM hp]
    apply (eq_div_iff hne).mpr
    dsimp only [thirdSource11,D]
    dsimp only at e11
    linear_combination e11
  have e20' : partialU D (partialU D (partialU D (partialV D φ))) p =
      (-5*partialU D r p*partialU D (partialU D (partialV D φ)) p -
      partialV D r p*partialU D (partialU D (partialU D φ)) p + thirdSource20 D r φ p)/(2*r p) := by
    apply (eq_div_iff hne).mpr
    dsimp only [thirdSource20,D]
    dsimp only at e20
    linear_combination e20
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← e02']; exact ht2
  · rw [← e02']; exact ht3
  · rw [← e11']; exact ht1
  · rw [← e20']; exact ht0

/-- Graph node BNC09-04: the integrating-factor
calculation for each transport row, valid with one-sided derivatives. -/
theorem bnc0904_weighted_derivative {S : Set ℝ} {r T : ℝ → ℝ}
    {x dr dT F a : ℝ} (hr : HasDerivWithinAt r dr S x)
    (hT : HasDerivWithinAt T dT S x) (hpos : 0 < r x)
    (he : 2*r x*dT = -2*a*dr*T x + F) :
    HasDerivWithinAt (fun t => (r t)^a*T t) ((r x)^(a-1)*F/2) S x := by
  have hpower : (r x)^a = (r x)^(a-1)*r x := by
    conv_lhs => rw [show a = (a-1)+1 by ring]
    rw [Real.rpow_add hpos, Real.rpow_one]
  convert (hr.rpow_const (p := a) (Or.inl hpos.ne')).mul hT using 1
  rw [hpower]
  linear_combination -(r x)^(a-1)/2 * he

/-- Graph node BNC09-04: integration of a transport
row on any positive-radius closed interval. This provides the source formula
on characteristic segments that stay away from the corner. -/
theorem bnc0904_weighted_transport {l h a : ℝ} {r T dr dT F : ℝ → ℝ}
    (hlh : l ≤ h) (hF : ContinuousOn F (Icc l h))
    (hrpos : ∀ t ∈ Icc l h, 0 < r t)
    (hr : ∀ t ∈ Icc l h, HasDerivWithinAt r (dr t) (Icc l h) t)
    (hT : ∀ t ∈ Icc l h, HasDerivWithinAt T (dT t) (Icc l h) t)
    (he : ∀ t ∈ Icc l h, 2*r t*dT t = -2*a*dr t*T t + F t) :
    (r h)^a*T h = (r l)^a*T l + ∫ t in l..h, (r t)^(a-1)*F t/2 := by
  have hrc : ContinuousOn r (Icc l h) := fun t ht => (hr t ht).continuousWithinAt
  have hTc : ContinuousOn T (Icc l h) := fun t ht => (hT t ht).continuousWithinAt
  have hweight : ContinuousOn (fun t => (r t)^a*T t) (Icc l h) :=
    (hrc.rpow_const (fun t ht => Or.inl (hrpos t ht).ne')).mul hTc
  have hsource : ContinuousOn (fun t => (r t)^(a-1)*F t/2) (Icc l h) :=
    ((hrc.rpow_const (fun t ht => Or.inl (hrpos t ht).ne')).mul hF).div_const 2
  have hder : ∀ t ∈ Ioo l h, HasDerivAt (fun t => (r t)^a*T t)
      ((r t)^(a-1)*F t/2) t := by
    intro t ht
    exact (bnc0904_weighted_derivative (hr t (Ioo_subset_Icc_self ht))
      (hT t (Ioo_subset_Icc_self ht)) (hrpos t (Ioo_subset_Icc_self ht))
      (he t (Ioo_subset_Icc_self ht))).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hint : IntervalIntegrable (fun t => (r t)^(a-1)*F t/2) MeasureTheory.volume l h :=
    hsource.intervalIntegrable_of_Icc hlh
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlh hweight hder hint
  linarith

/-- Graph node BNC09-04: the source's canonical mixed
third jets agree with V(M), U(M), and gain C1 within the positive-radius
domain. Thus the fourth derivatives in the transport identities are actual
derivatives of those jets, rather than independent formal jet variables. -/
theorem bnc0904_mixed_third_regular {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hrpos : ∀ p ∈ D, 0 < r p)
    (hWave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p +
      partialU D r p*partialV D φ p + partialV D r p*partialU D φ p = 0) :
    EqOn (partialU D (partialV D (partialV D φ)))
      (partialV D (partialU D (partialV D φ))) D ∧
    EqOn (partialV D (partialU D (partialU D φ)))
      (partialU D (partialU D (partialV D φ))) D ∧
    ContDiffOn ℝ 1 (partialU D (partialV D (partialV D φ))) D ∧
    ContDiffOn ℝ 1 (partialV D (partialU D (partialU D φ))) D := by
  have hM := bnc0904_mixed_contDiffOn hD hr hφ hrpos hWave
  have hVM := DoubleNull.contDiffOn_partialV (n := 1) hM hD
  have hUM := DoubleNull.contDiffOn_partialU (n := 1) hM hD
  have he2 : EqOn (partialU D (partialV D (partialV D φ)))
      (partialV D (partialU D (partialV D φ))) D := by
    intro p hp
    exact jetPartial_comm (contDiffOn_jetPartial (n := 2) hφ hD (0,1)) hD hp (hcl hp) (1,0) (0,1)
  have he1 : EqOn (partialV D (partialU D (partialU D φ)))
      (partialU D (partialU D (partialV D φ))) D := by
    intro p hp
    have h1 := bnc0904_third_reorder hD hφ hp (hcl hp) (0,1) (1,0) (1,0)
    have h2 := jetPartial_comm_inner hφ hD hp (hcl hp) (1,0) (0,1) (1,0)
    exact h1.trans h2
  exact ⟨he2,he1,hVM.congr he2,hUM.congr he1⟩

/-- The corner quadrant in the source double-null coordinates,: x=uEdge-u>=0 and y=v-uEdge>=0. -/
def bncQuadrant (uEdge η : ℝ) : Set (ℝ × ℝ) :=
  Icc (uEdge-η) uEdge ×ˢ Icc uEdge (uEdge+η)

/-- The exact domain Q\{c} of the order-three transport system,
, with c=(uEdge,uEdge). -/
def bncPuncturedQuadrant (uEdge η : ℝ) : Set (ℝ × ℝ) :=
  bncQuadrant uEdge η \ {(uEdge,uEdge)}

/-- Graph node BNC09-04: the punctured corner quadrant
has unique within-domain derivatives and is accumulated by its interior.
This discharges the calculus geometry used in the commuted identities. -/
theorem bnc0904_punctured_calculus (uEdge : ℝ) {η : ℝ} (hη : 0 < η) :
    UniqueDiffOn ℝ (bncPuncturedQuadrant uEdge η) ∧
      bncPuncturedQuadrant uEdge η ⊆ closure (interior (bncPuncturedQuadrant uEdge η)) := by
  have he : bncPuncturedQuadrant uEdge η =
      bncQuadrant uEdge η ∩ {p : ℝ × ℝ | p.1 < p.2} := by
    ext p
    constructor
    · intro hp
      refine ⟨hp.1,?_⟩
      have hu := hp.1.1.2
      have hv := hp.1.2.1
      by_contra h
      change ¬p.1 < p.2 at h
      have hp1 : p.1=uEdge := by linarith
      have hp2 : p.2=uEdge := by linarith
      exact hp.2 (Prod.ext hp1 hp2)
    · intro hp
      refine ⟨hp.1,?_⟩
      intro hc
      have hc' : p=(uEdge,uEdge) := hc
      rw [hc'] at hp
      exact (lt_irrefl uEdge) hp.2
  have hH : Convex ℝ {p : ℝ × ℝ | p.1 < p.2} := by
    intro x hx y hy a b ha hb hab
    change x.1 < x.2 at hx
    change y.1 < y.2 at hy
    change a*x.1+b*y.1 < a*x.2+b*y.2
    by_cases ha0 : a=0
    · subst a
      have hb1 : b=1 := by linarith
      simpa only [zero_mul,zero_add,hb1,one_mul] using hy
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hap) (mul_le_mul_of_nonneg_left hy.le hb)
  have hQ : Convex ℝ (bncQuadrant uEdge η) := (convex_Icc _ _).prod (convex_Icc _ _)
  have hconv : Convex ℝ (bncPuncturedQuadrant uEdge η) := by rw [he]; exact hQ.inter hH
  have hOpen : IsOpen {p : ℝ × ℝ | p.1 < p.2} := isOpen_lt continuous_fst continuous_snd
  have hInt : (interior (bncPuncturedQuadrant uEdge η)).Nonempty := by
    refine ⟨(uEdge-η/2,uEdge+η/2),?_⟩
    rw [he,interior_inter,hOpen.interior_eq]
    constructor
    · change (uEdge-η/2,uEdge+η/2) ∈ interior
        (Icc (uEdge-η) uEdge ×ˢ Icc uEdge (uEdge+η))
      rw [interior_prod_eq,interior_Icc,interior_Icc]
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    · change uEdge-η/2 < uEdge+η/2
      linarith
  refine ⟨uniqueDiffOn_convex hconv hInt,?_⟩
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior hInt]
  exact subset_closure

/-- Graph node BNC09-04: the three function-level
commuted identities on the exact source punctured quadrant, with its
within-domain calculus geometry derived rather than supplied as hypotheses. -/
theorem bnc0904_commuted_punctured {uEdge η : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r (bncPuncturedQuadrant uEdge η))
    (hφ : ContDiffOn ℝ 3 φ (bncPuncturedQuadrant uEdge η))
    (hrpos : ∀ p ∈ bncPuncturedQuadrant uEdge η, 0 < r p)
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p +
      partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
      partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0) :
    let D := bncPuncturedQuadrant uEdge η
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    ∀ p ∈ D,
      (2*r p*V (V M) p = -U r p*V (V (V φ)) p - 5*V r p*V M p + thirdSource02 D r φ p) ∧
      (2*r p*U (V M) p = -3*U r p*V M p - 3*V r p*U M p + thirdSource11 D r φ p) ∧
      (2*r p*U (U M) p = -5*U r p*U M p - V r p*U (U (U φ)) p + thirdSource20 D r φ p) := by
  obtain ⟨hD,hcl⟩ := bnc0904_punctured_calculus uEdge hη
  intro D U V M p hp
  exact ⟨bnc0904_commuted02_function hD hr hφ hrpos hWave hp (hcl hp),
    bnc0904_commuted11_function hD hr hφ hrpos hWave hp (hcl hp),
    bnc0904_commuted20_function hD hr hφ hrpos hWave hp⟩

end CriticalCollapse.Bnc04b
