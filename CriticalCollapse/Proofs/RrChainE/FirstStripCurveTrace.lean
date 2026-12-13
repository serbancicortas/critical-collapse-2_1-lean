module

public import CriticalCollapse.Proofs.RrChainE.FirstStripBoundaryFlux

@[expose] public section
namespace CriticalCollapse.RrChainE

/-- Graph node RR-64-C1 (P63-65-RERUNS §4.3 and RR-63D-64C1 §2.6).
On the matching curve the literal D1v row is bounded by the physical
outgoing derivative weight needed for the matched-chart flux. -/
theorem rr64c1_d1vMatchingWeight {a theta k : ℝ}
    (ha : a ∈ Set.Icc (7/8 : ℝ) 1) (hTheta : theta ∈ Set.Icc (0 : ℝ) (1/160))
    (hk : 0 < k) {U w : ℝ} (hU : U ∈ Set.Ioc (0 : ℝ) 1)
    (hw : 0 < w) (hwU : w ≤ U) (hLower : k*U^(a+2) ≤ w) :
    U^(a+1)*w^(-a)*(U/w)^theta + U^((3-a-2*a^2)/2-4*theta) ≤
      (k^(1/2-a-theta)+1)*w^(-1/2 : ℝ)*U^(-1/2-theta) := by
  have hU0 : 0 < U := hU.1
  have hNeg : 1/2-a-theta ≤ 0 := by linarith [ha.1,hTheta.1]
  have hPow := Real.rpow_le_rpow_of_nonpos (show 0 < k*U^(a+2) by positivity) hLower hNeg
  rw [Real.mul_rpow hk.le (Real.rpow_nonneg hU.1.le _), ← Real.rpow_mul hU.1.le] at hPow
  have hGap : -1/2-theta ≤ a+1+theta+(a+2)*(1/2-a-theta) := by
    nlinarith only [ha.1, ha.2, hTheta.2,
      mul_nonneg (show 0 ≤ a by linarith [ha.1]) (show 0 ≤ 1-a by linarith [ha.2]),
      mul_nonneg (show 0 ≤ 1-a by linarith [ha.2]) hTheta.1]
  have hFirst : U^(a+1)*w^(-a)*(U/w)^theta ≤
      k^(1/2-a-theta)*w^(-1/2 : ℝ)*U^(-1/2-theta) := by
    calc
      _ = w^(-1/2 : ℝ)*(U^(a+1+theta)*w^(1/2-a-theta)) := by
        rw [Real.div_rpow hU0.le hw.le, div_eq_mul_inv, ← Real.rpow_neg hw.le,
          Real.rpow_add hU0 (a+1) theta,
          show 1/2-a-theta = (1/2 : ℝ)+(-a+-theta) by ring,
          Real.rpow_add hw (1/2) (-a+-theta), Real.rpow_add hw (-a) (-theta)]
        have hCancel : w^(-1/2 : ℝ)*w^(1/2 : ℝ) = 1 := by
          rw [← Real.rpow_add hw]
          norm_num
        linear_combination -(U^(a+1)*U^theta*w^(-a)*w^(-theta))*hCancel
      _ ≤ w^(-1/2 : ℝ)*(U^(a+1+theta)*(k^(1/2-a-theta)*U^((a+2)*(1/2-a-theta)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow (by positivity)) (by positivity)
      _ = k^(1/2-a-theta)*w^(-1/2 : ℝ)*U^(a+1+theta+(a+2)*(1/2-a-theta)) := by
        rw [Real.rpow_add hU0 (a+1+theta) ((a+2)*(1/2-a-theta))]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hU.1 hU.2 hGap) (by positivity)
  have hGap2 : -1-theta ≤ (3-a-2*a^2)/2-4*theta := by
    nlinarith only [ha.2,hTheta.2,
      mul_nonneg (show 0 ≤ a by linarith [ha.1]) (show 0 ≤ 1-a by linarith [ha.2])]
  have hSecond : U^((3-a-2*a^2)/2-4*theta) ≤ w^(-1/2 : ℝ)*U^(-1/2-theta) := by
    calc
      _ ≤ U^(-1-theta) := Real.rpow_le_rpow_of_exponent_ge hU.1 hU.2 hGap2
      _ = U^(-1/2 : ℝ)*U^(-1/2-theta) := by
        rw [← Real.rpow_add hU.1]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hw hwU (by norm_num)) (by positivity)
  nlinarith only [hFirst,hSecond]

/-- Graph node RR-64-C1 (P63-65-RERUNS §4.3).
The exact physical-coordinate split of the two charted scalar
derivatives has the outgoing power used in the curve flux. -/
theorem rr64c1_matchedCurveTrace {n : ℕ} (hn : 4 ≤ n)
    {a theta U w V eps C1 C2 C3 mu p q : ℝ}
    (ha : a = 1-1/(2*(n : ℝ))) (hU : 0 < U) (hw : 0 < w)
    (hV : w = |V|^(2*(n : ℝ))) (hEps : 0 ≤ eps)
    (hC2 : 0 ≤ C2)
    (hD : |p-(1-eps)*q| ≤ C1*eps*w^(-1/2 : ℝ)*U^(-1/2-theta))
    (hMu : |mu-1| ≤ C2*eps*U^(-theta))
    (hP : |p| ≤ C3*w^(-1/2 : ℝ)*U^(-1/2 : ℝ)) :
    |2*(n : ℝ)*w^a*(mu*p-(1-eps)*q)| ≤
      2*(n : ℝ)*(C1+C2*C3)*eps*|V|^((n : ℝ)-1)*U^(-1/2-theta) := by
  have hExp : 2*(n : ℝ)*(a-1/2) = (n : ℝ)-1 := by
    rw [ha]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
    ring
  have hPower : w^a*w^(-1/2 : ℝ) = |V|^((n : ℝ)-1) := by
    rw [← Real.rpow_add hw, show a + (-1/2 : ℝ) = a-1/2 by ring,
      hV, ← Real.rpow_mul (abs_nonneg V), hExp]
  have hLoss : U^(-theta)*U^(-1/2 : ℝ) = U^(-1/2-theta) := by
    rw [← Real.rpow_add hU]
    congr 1
    ring
  have hCross := mul_le_mul hMu hP (abs_nonneg _) (by positivity)
  have hSum : |mu*p-(1-eps)*q| ≤
      (C1+C2*C3)*eps*w^(-1/2 : ℝ)*U^(-1/2-theta) := by
    rw [show mu*p-(1-eps)*q = (p-(1-eps)*q)+(mu-1)*p by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    calc
      _ ≤ _ := add_le_add hD hCross
      _ = _ := by
        linear_combination (C2*eps*C3*w^(-1/2 : ℝ))*hLoss
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 2*(n : ℝ)*w^a by positivity)]
  refine (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq ?_
  calc
    _ = 2*(n : ℝ)*(C1+C2*C3)*eps*(w^a*w^(-1/2 : ℝ))*U^(-1/2-theta) := by ring
    _ = _ := by rw [hPower]

/-- Graph node RR-64-C1 (P63-65-RERUNS §4.3, matching-curve term).
The first-strip outgoing boundary flux follows from the physical D1v
row, the chart-factor difference, and the perturbed scalar slope.
The same coefficient works for every truncation of the matching curve. -/
theorem rr64c1_matchingFluxFromPhysicalTrace {n : ℕ} (hn : 4 ≤ n)
    {c eta K k kV CD Cmu Cp : ℝ} (hc : c^2 = 1-1/(2*(n : ℝ)))
    (hEta : 0 < eta) (hEta1 : eta ≤ 1) (hK : 0 < K) (hk : 0 < k) (hkV : 0 < kV)
    (hCD : 0 ≤ CD) (hCmu : 0 ≤ Cmu) :
    let a := c^2
    let theta := eta/(40*(n : ℝ))
    let beta := (a+2)*(1-a)
    ∃ B ≥ 0, ∀ {A Z U eps : ℝ} {s mu p q : ℝ → ℝ},
      A ≤ Z → Z < 0 → 0 < U → U ≤ 1 → 0 ≤ eps → |A| ≤ K*U^beta →
      ContinuousOn s (Set.Icc A Z) →
      ContinuousOn (fun y => 2*(n : ℝ)*|y|^(2*(n : ℝ)*a)*(mu y*p y-(1-eps)*q y))
        (Set.Icc A Z) →
      (∀ y ∈ Set.Icc A Z, k*|y|^(1/beta) ≤ s y ∧ s y ≤ U ∧
        kV*(s y)^(a+2) ≤ |y|^(2*(n : ℝ)) ∧ |y|^(2*(n : ℝ)) ≤ s y) →
      (∀ y ∈ Set.Icc A Z,
        let w := |y|^(2*(n : ℝ))
        |p y-(1-eps)*q y| ≤ CD*eps*((s y)^(a+1)*w^(-a)*((s y)/w)^theta+
          (s y)^((3-a-2*a^2)/2-4*theta)) ∧
        |mu y-1| ≤ Cmu*eps*(s y)^(-theta) ∧
        |p y| ≤ Cp*w^(-1/2 : ℝ)*(s y)^(-1/2 : ℝ)) →
      (∫ y in A..Z, (2*(n : ℝ)*|y|^(2*(n : ℝ)*a)*(mu y*p y-(1-eps)*q y))^2) ≤
        B*eps^2*U^(a^2+2*a-1-4*theta) := by
  intro a theta beta
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : a ∈ Set.Icc (7/8 : ℝ) 1 := by
    change (7/8 : ℝ) ≤ c^2 ∧ c^2 ≤ 1
    rw [hc]
    constructor
    · have h := (div_le_iff₀ (by positivity : 0 < 2*(n : ℝ))).2
        (show (1 : ℝ) ≤ (1/8)*(2*(n : ℝ)) by linarith)
      linarith
    · have h : 0 ≤ 1/(2*(n : ℝ)) := by positivity
      linarith
  have hTheta : theta ∈ Set.Icc (0 : ℝ) (1/160) := by
    change 0 ≤ eta/(40*(n : ℝ)) ∧ eta/(40*(n : ℝ)) ≤ 1/160
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).2 (by linarith)⟩
  let C1 := CD*(kV^(1/2-a-theta)+1)
  obtain ⟨B,hB,H⟩ := rr64c1_matchingCurveOutgoingFlux
    (C := 2*(n : ℝ)*(C1+Cmu*Cp)) hn hc hEta hEta1 hK hk
  refine ⟨B,hB,?_⟩
  intro A Z U eps s mu p q hAZ hZ hU hU1 hEps hWidth hs hCont hGeom hTrace
  apply H hAZ hZ hU hU1 hWidth hs hCont (fun y hy => (hGeom y hy).1)
  intro y hy
  obtain ⟨hScale,hsU,hLower,hUpper⟩ := hGeom y hy
  have hy0 : 0 < |y| := abs_pos.mpr (hy.2.trans_lt hZ).ne
  have hs0 : 0 < s y := (mul_pos hk (Real.rpow_pos_of_pos hy0 _)).trans_le hScale
  let w := |y|^(2*(n : ℝ))
  have hw : 0 < w := Real.rpow_pos_of_pos hy0 _
  obtain ⟨hD,hMu,hP⟩ := hTrace y hy
  have hWeight := rr64c1_d1vMatchingWeight ha hTheta hkV ⟨hs0,hsU.trans hU1⟩ hw
    hUpper hLower
  have hDiff : |p y-(1-eps)*q y| ≤ C1*eps*w^(-1/2 : ℝ)*(s y)^(-1/2-theta) := by
    refine hD.trans ((mul_le_mul_of_nonneg_left hWeight (mul_nonneg hCD hEps)).trans_eq ?_)
    dsimp only [C1]
    ring
  have h := rr64c1_matchedCurveTrace hn hc hs0 hw rfl hEps hCmu hDiff hMu hP
  simpa only [w, ← Real.rpow_mul (abs_nonneg y)] using h

end CriticalCollapse.RrChainE
