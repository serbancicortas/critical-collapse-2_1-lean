module

public import CriticalCollapse.Proofs.Ode4.JetCalculus
public import CriticalCollapse.Proofs.Ode3.BNC0902Difference

@[expose] public section

namespace CriticalCollapse.Ode4

open Set

/-- Graph node BNC09-02 (BNC09 L177-L179): the second directional wave-phi
identity at a zero of r. The mixed scalar derivative is only C1, and its second derivative
is never used. -/
theorem bnc0902_wave_second
    {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 3 ≤ k)
    {c : ℝ × ℝ} (hc : c ∈ D) (hr0 : r c = 0) (a b : ℝ × ℝ) :
    2 * (jetPartial D a (jetPartial D b r) c * partialU D (partialV D φ) c +
      jetPartial D b r c * jetPartial D a (partialU D (partialV D φ)) c +
      jetPartial D a r c * jetPartial D b (partialU D (partialV D φ)) c) =
    -(jetPartial D a (jetPartial D b (partialU D r)) c * partialV D φ c +
      jetPartial D b (partialU D r) c * jetPartial D a (partialV D φ) c +
      jetPartial D a (partialU D r) c * jetPartial D b (partialV D φ) c +
      partialU D r c * jetPartial D a (jetPartial D b (partialV D φ)) c) -
    (jetPartial D a (jetPartial D b (partialV D r)) c * partialU D φ c +
      jetPartial D b (partialV D r) c * jetPartial D a (partialU D φ) c +
      jetPartial D a (partialV D r) c * jetPartial D b (partialU D φ) c +
      partialV D r c * jetPartial D a (jetPartial D b (partialU D φ)) c) := by
  obtain ⟨_, hD, _, hr, hφ, _, heqs⟩ := hsol
  have hr3 : ContDiffOn ℝ 3 r D := hr.of_le (by exact_mod_cast (show 3 ≤ k + 1 by omega))
  have hφ3 : ContDiffOn ℝ 3 φ D := hφ.of_le (by exact_mod_cast hk)
  have hr2 : ContDiffOn ℝ 2 r D := hr3.of_le (by norm_num)
  have hM : ContDiffOn ℝ 1 (partialU D (partialV D φ)) D :=
    DoubleNull.contDiffOn_partialU (n := 1)
      (DoubleNull.contDiffOn_partialV (n := 2) hφ3 hD) hD
  have hru : ContDiffOn ℝ 2 (partialU D r) D :=
    DoubleNull.contDiffOn_partialU (n := 2) hr3 hD
  have hrv : ContDiffOn ℝ 2 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := 2) hr3 hD
  have hP : ContDiffOn ℝ 2 (partialU D φ) D :=
    DoubleNull.contDiffOn_partialU (n := 2) hφ3 hD
  have hQ : ContDiffOn ℝ 2 (partialV D φ) D :=
    DoubleNull.contDiffOn_partialV (n := 2) hφ3 hD
  have heq : EqOn (fun q => 2 * (r q * partialU D (partialV D φ) q))
      (fun q => -1 * (partialU D r q * partialV D φ q +
        partialV D r q * partialU D φ q)) D := by
    intro q hq
    have hw := (heqs q hq).1
    linarith
  have hsecond := jetPartial_congr (fun q hq => jetPartial_congr heq hq b) hc a
  rw [jetPartial_second_const_mul
      (((hr2.of_le (by norm_num) : ContDiffOn ℝ 1 r D).mul hM).differentiableOn
        (by norm_num))
      (differentiableWithinAt_jetPartial_mul_zero hr2 hM hD hc hr0 b) hD hc a 2,
    jetPartial_second_const_mul (((hru.mul hQ).add (hrv.mul hP)).differentiableOn
      (by norm_num))
      ((contDiffOn_jetPartial (n := 1) ((hru.mul hQ).add (hrv.mul hP)) hD b).differentiableOn
        (by norm_num) c hc) hD hc a (-1),
    jetPartial_second_add (hru.mul hQ) (hrv.mul hP) hD hc a b,
    jetPartial_second_mul_zero hr2 hM hD hc hr0 a b,
    jetPartial_second_mul hru hQ hD hc a b,
    jetPartial_second_mul hrv hP hD hc a b] at hsecond
  linarith

/-- Graph node BNC09-02 (BNC09 L177-L179): differentiating wave-r once at r=0
computes all mixed third radius jets, without assumptions on lapse derivatives. -/
theorem bnc0902_radius_mixed
    {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 3 ≤ k)
    {c : ℝ × ℝ} (hc : c ∈ D) (hr0 : r c = 0) (a : ℝ × ℝ) :
    partialU D (partialV D r) c = 0 ∧
    jetPartial D a (partialU D (partialV D r)) c =
      Λ * Ω2 c * jetPartial D a r c / 2 := by
  obtain ⟨_, hD, hΩ, hr, _, _, heqs⟩ := hsol
  have hr3 : ContDiffOn ℝ 3 r D := hr.of_le (by exact_mod_cast (show 3 ≤ k + 1 by omega))
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hΩ.of_le (by exact_mod_cast (show 1 ≤ k by omega))
  have hr1 : ContDiffOn ℝ 1 r D := hr3.of_le (by norm_num)
  have hprod := (hΩ1.mul hr1).differentiableOn (by norm_num) c hc
  have heq : EqOn (partialU D (partialV D r)) (fun q => (Λ / 2) * (Ω2 q * r q)) D := by
    intro q hq
    have hw := (heqs q hq).2.1
    linarith
  have hderiv := jetPartial_congr heq hc a
  rw [jetPartial_const_mul (hD c hc) hprod a (Λ / 2),
    jetPartial_mul (hD c hc) (hΩ1.differentiableOn (by norm_num) c hc)
      (hr1.differentiableOn (by norm_num) c hc) a, hr0] at hderiv
  constructor
  · have hw := (heqs c hc).2.1
    rw [hr0] at hw
    linarith
  · calc
      _ = (Λ / 2) * (Ω2 c * jetPartial D a r c) := by
        simpa only [mul_zero, zero_add] using hderiv
      _ = _ := by ring

/-- BNC09 L169-L175: the unfrozen source conclusion at third order, expressed in
frozen within-domain partials. These are conclusions, not additional solution hypotheses. -/
def CornerRelations3 (Λ A : ℝ) (D : Set (ℝ × ℝ))
    (Ω2 r φ : ℝ × ℝ → ℝ) (c : ℝ × ℝ) : Prop :=
  let p10 := partialU D φ c
  let p01 := partialV D φ c
  let p11 := partialU D (partialV D φ) c
  let p20 := partialU D (partialU D φ) c
  let p02 := partialV D (partialV D φ) c
  let p21 := partialU D (partialU D (partialV D φ)) c
  let p12 := partialU D (partialV D (partialV D φ)) c
  let p30 := partialU D (partialU D (partialU D φ)) c
  let p03 := partialV D (partialV D (partialV D φ)) c
  let r20 := partialU D (partialU D r) c
  let r02 := partialV D (partialV D r) c
  let r30 := partialU D (partialU D (partialU D r)) c
  let r03 := partialV D (partialV D (partialV D r)) c
  5 * A * p21 = A * p30 + 4 * r20 * p11 + r30 * p01 - (Λ * Ω2 c * A / 2) * p10 ∧
  5 * A * p12 = A * p03 - 4 * r02 * p11 - r03 * p10 - (Λ * Ω2 c * A / 2) * p01 ∧
  3 * A * (p12 - p21) = r20 * p02 + r02 * p20 ∧
  A ^ 2 * (p03 - p30) = A * p10 * (r03 + r30) +
    3 * (A * p20 + p10 * r20) * (r20 + r02)

/-- Graph node BNC09-02 (BNC09 L170-L179): all open third-order
corner relations, proved from a C3 solution. No fourth scalar derivative is used. -/
theorem bnc0902_orderThree
    {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 3 ≤ k)
    {c : ℝ × ℝ} (hc : c ∈ D) (hci : c ∈ closure (interior D))
    {A : ℝ} (hA : A ≠ 0) (hr0 : r c = 0)
    (hru : -partialU D r c = A) (hrv : partialV D r c = A) :
    CornerRelations3 Λ A D Ω2 r φ c := by
  have hD := hsol.2.1
  have hr3 : ContDiffOn ℝ 3 r D := hsol.2.2.2.1.of_le
    (by exact_mod_cast (show 3 ≤ k + 1 by omega))
  have hφ3 : ContDiffOn ℝ 3 φ D := hsol.2.2.2.2.1.of_le (by exact_mod_cast hk)
  let U := jetPartial D (1, 0)
  let V := jetPartial D (0, 1)
  have hsym (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 3 f D) :
      V (U f) c = U (V f) c ∧
      V (U (U f)) c = U (U (V f)) c ∧
      V (V (U f)) c = U (V (V f)) c ∧
      V (U (V f)) c = U (V (V f)) c := by
    have hUf := contDiffOn_jetPartial (n := 2) hf hD (1, 0)
    have hVf := contDiffOn_jetPartial (n := 2) hf hD (0, 1)
    refine ⟨jetPartial_comm (hf.of_le (by norm_num)) hD hc hci _ _, ?_, ?_,
      jetPartial_comm hVf hD hc hci _ _⟩
    · calc
        V (U (U f)) c = U (V (U f)) c := jetPartial_comm hUf hD hc hci _ _
        _ = U (U (V f)) c := jetPartial_comm_inner hf hD hc hci _ _ _
    · calc
        V (V (U f)) c = V (U (V f)) c := jetPartial_comm_inner hf hD hc hci _ _ _
        _ = U (V (V f)) c := jetPartial_comm hVf hD hc hci _ _
  rcases hsym r hr3 with ⟨hrvu, hrvuu, hrvvu, hrvuv⟩
  rcases hsym φ hφ3 with ⟨hφvu, hφvuu, hφvvu, hφvuv⟩
  have hradU := bnc0902_radius_mixed hsol hk hc hr0 (1, 0)
  have hradV := bnc0902_radius_mixed hsol hk hc hr0 (0, 1)
  change U (V r) c = 0 ∧ U (U (V r)) c = Λ * Ω2 c * U r c / 2 at hradU
  change U (V r) c = 0 ∧ V (U (V r)) c = Λ * Ω2 c * V r c / 2 at hradV
  have hru' : U r c = -A := by change partialU D r c = -A; linarith
  have hrv' : V r c = A := hrv
  have hUU := bnc0902_wave_second hsol hk hc hr0 (1, 0) (1, 0)
  have hVV := bnc0902_wave_second hsol hk hc hr0 (0, 1) (0, 1)
  have hVU := bnc0902_wave_second hsol hk hc hr0 (0, 1) (1, 0)
  change 2 * (U (U r) c * U (V φ) c + U r c * U (U (V φ)) c +
    U r c * U (U (V φ)) c) =
    -(U (U (U r)) c * V φ c + U (U r) c * U (V φ) c +
      U (U r) c * U (V φ) c + U r c * U (U (V φ)) c) -
    (U (U (V r)) c * U φ c + U (V r) c * U (U φ) c +
      U (V r) c * U (U φ) c + V r c * U (U (U φ)) c) at hUU
  change 2 * (V (V r) c * U (V φ) c + V r c * V (U (V φ)) c +
    V r c * V (U (V φ)) c) =
    -(V (V (U r)) c * V φ c + V (U r) c * V (V φ) c +
      V (U r) c * V (V φ) c + U r c * V (V (V φ)) c) -
    (V (V (V r)) c * U φ c + V (V r) c * V (U φ) c +
      V (V r) c * V (U φ) c + V r c * V (V (U φ)) c) at hVV
  change 2 * (V (U r) c * U (V φ) c + U r c * V (U (V φ)) c +
    V r c * U (U (V φ)) c) =
    -(V (U (U r)) c * V φ c + U (U r) c * V (V φ) c +
      V (U r) c * U (V φ) c + U r c * V (U (V φ)) c) -
    (V (U (V r)) c * U φ c + U (V r) c * V (U φ) c +
      V (V r) c * U (U φ) c + V r c * V (U (U φ)) c) at hVU
  rw [hradU.2, hradU.1, hru', hrv'] at hUU
  rw [hrvvu, hrvu, hradU.1, hφvuv, hφvvu, hφvu, hru', hrv'] at hVV
  rw [hrvu, hrvuu, hφvuv, hφvuu, hradU.2, hradV.2, hradU.1, hru', hrv'] at hVU
  rw [hrvuv, hrv'] at hradV
  have hrad12 : U (V (V r)) c = Λ * Ω2 c * A / 2 := hradV.2
  rw [hrad12] at hVV
  rcases Ode.bnc0902_J1_J2 hsol hk hc hci hA hr0 hru hrv with ⟨hJ1, hJ2a, hJ2b⟩
  change U φ c = V φ c at hJ1
  have hJ3a : 5 * A * U (U (V φ)) c = A * U (U (U φ)) c +
      4 * U (U r) c * U (V φ) c + U (U (U r)) c * V φ c -
      (Λ * Ω2 c * A / 2) * U φ c := by linear_combination -hUU
  have hJ3b : 5 * A * U (V (V φ)) c = A * V (V (V φ)) c -
      4 * V (V r) c * U (V φ) c - V (V (V r)) c * U φ c -
      (Λ * Ω2 c * A / 2) * V φ c := by linear_combination hVV
  have hDiff : 3 * A * (U (V (V φ)) c - U (U (V φ)) c) =
      U (U r) c * V (V φ) c + V (V r) c * U (U φ) c := by
    rw [hJ1] at hVU
    linear_combination -hVU
  refine ⟨hJ3a, hJ3b, hDiff, ?_⟩
  exact Ode.bnc0902_J3_of_other_order3 hJ1 hJ2a hJ2b hJ3a hJ3b hDiff

/-- Graph node BNC09-02 (BNC09 L169-L179): the complete corner jet
relations (J1), (J2), (J3a), (J3b), the mixed difference, and (J3), under only the
amended C3 solution and nonzero centre-slope hypotheses. -/
theorem bnc0902_cornerRelations
    {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) (hk : 3 ≤ k)
    {c : ℝ × ℝ} (hc : c ∈ D) (hci : c ∈ closure (interior D))
    {A : ℝ} (hA : A ≠ 0) (hr0 : r c = 0)
    (hru : -partialU D r c = A) (hrv : partialV D r c = A) :
    partialU D φ c = partialV D φ c ∧
    3 * A * partialU D (partialV D φ) c =
      A * partialU D (partialU D φ) c + partialU D (partialU D r) c * partialU D φ c ∧
    A * partialV D (partialV D φ) c =
      A * partialU D (partialU D φ) c +
        (partialU D (partialU D r) c + partialV D (partialV D r) c) * partialU D φ c ∧
    CornerRelations3 Λ A D Ω2 r φ c := by
  rcases Ode.bnc0902_J1_J2 hsol hk hc hci hA hr0 hru hrv with ⟨h1, h2a, h2b⟩
  exact ⟨h1, h2a, h2b, bnc0902_orderThree hsol hk hc hci hA hr0 hru hrv⟩

end CriticalCollapse.Ode4
