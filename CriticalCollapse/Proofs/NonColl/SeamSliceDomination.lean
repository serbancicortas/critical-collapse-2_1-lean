module

public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.Ode4.BN08Commuted
public import CriticalCollapse.Proofs.Ode4.BN08LapseJets
public import CriticalCollapse.Proofs.Ode4.BN08RadiusJets
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory

private theorem mulBound {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x * y| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg x).trans hx)

private theorem productBound {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |x * y| ≤ B ^ 2 := by
  simpa only [pow_two] using mulBound hx hy

private theorem addBound {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x + y| ≤ A + B :=
  (abs_add_le x y).trans (add_le_add hx hy)

private theorem subBound {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    |x - y| ≤ A + B :=
  (abs_sub x y).trans (add_le_add hx hy)

private theorem scaleBound {x A : ℝ} (k : ℝ) (hk : 0 ≤ k) (hx : |x| ≤ A) :
    |k * x| ≤ k * A := by
  rw [abs_mul, abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left hx hk

private theorem divideByRadiusBound {x R r K : ℝ}
    (hR : 0 < R) (hr : R ≤ r) (hx : |x| ≤ K) :
    |x / (2 * Real.sqrt r)| ≤ K / (2 * Real.sqrt R) := by
  have hr' : 0 < 2 * Real.sqrt r := mul_pos two_pos (Real.sqrt_pos.mpr (hR.trans_le hr))
  have hR' : 0 < 2 * Real.sqrt R := mul_pos two_pos (Real.sqrt_pos.mpr hR)
  rw [abs_div, abs_of_pos hr']
  exact (div_le_div_of_nonneg_right hx hr'.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg x).trans hx) hR'
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) two_pos.le))

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4).
At fixed epsilon on a compact positive-radius side, uniform bounds for
the factors in the four actual commuted sources give constant
interval-integrable dominators for their incoming-slice representations. -/
theorem seamC3S1_compactSliceDominators {D K : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ R B a b : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B)
    (hr : ∀ p ∈ K, R ≤ r p)
    (hjets : ∀ p ∈ K,
      |partialV D r p| ≤ B ∧ |partialU D φ p| ≤ B ∧ |partialV D φ p| ≤ B ∧
      |partialU D (partialV D φ) p| ≤ B ∧ |partialU D (partialV D r) p| ≤ B ∧
      |partialV D (partialV D r) p| ≤ B ∧ |partialV D (partialV D φ) p| ≤ B ∧
      |partialV D (partialU D (partialV D φ)) p| ≤ B ∧
      |partialV D (partialU D (partialV D r)) p| ≤ B ∧
      |partialV D (partialV D (partialV D r)) p| ≤ B ∧
      |partialV D (partialV D (partialV D φ)) p| ≤ B ∧
      |partialV D Ω p| ≤ B ∧ |partialV D (partialV D Ω) p| ≤ B) :
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    let H := U (V r)
    let G₂ := fun p => (-3 * V r p * M p - H p * V φ p -
      V (V r) p * U φ p) / (2 * Real.sqrt (r p))
    let N₂ := fun p => -(U φ p * V (V φ) p + M p * V φ p) + Λ / 2 * V Ω p
    let G₃ := fun p => (-5 * V r p * V M p - 4 * V (V r) p * M p -
      2 * H p * V (V φ) p - V H p * V φ p - V (V (V r)) p * U φ p) /
        (2 * Real.sqrt (r p))
    let N₃ := fun p => -(U φ p * V (V (V φ)) p + 2 * M p * V (V φ) p +
      V M p * V φ p) + Λ / 2 * V (V Ω) p
    ∃ C ≥ 0, IntervalIntegrable (fun _ : ℝ => C) volume a b ∧
      ∀ x y z : ℝ, (∀ s ∈ Ioc x y, (s,z) ∈ K) →
        ∀ s : ℝ,
          ‖(Ioc x y).indicator (fun t => G₂ (t,z)) s‖ ≤ C ∧
          ‖(Ioc x y).indicator (fun t => N₂ (t,z)) s‖ ≤ C ∧
          ‖(Ioc x y).indicator (fun t => G₃ (t,z)) s‖ ≤ C ∧
          ‖(Ioc x y).indicator (fun t => N₃ (t,z)) s‖ ≤ C := by
  intro U V M H G₂ N₂ G₃ N₃
  let Cs := 13 * B ^ 2 / (2 * Real.sqrt R)
  let Cl := 4 * B ^ 2 + |Λ / 2| * B
  have hCs : 0 ≤ Cs := by dsimp [Cs]; positivity
  have hCl : 0 ≤ Cl := by dsimp [Cl]; positivity
  let C := Cs + Cl
  have hC : 0 ≤ C := add_nonneg hCs hCl
  refine ⟨C, hC, intervalIntegrable_const, ?_⟩
  intro x y z hslice s
  by_cases hs : s ∈ Ioc x y
  · let p := (s,z)
    have hp : p ∈ K := hslice s hs
    obtain ⟨hVr,hUφ,hVφ,hM,hH,hV₂r,hV₂φ,hVM,hVH,hV₃r,hV₃φ,hVΩ,hV₂Ω⟩ :=
      hjets p hp
    suffices |G₂ p| ≤ Cs ∧ |N₂ p| ≤ Cl ∧ |G₃ p| ≤ Cs ∧ |N₃ p| ≤ Cl by
      have hSC : Cs ≤ C := le_add_of_nonneg_right hCl
      have hLC : Cl ≤ C := le_add_of_nonneg_left hCs
      simpa only [indicator_of_mem hs, Real.norm_eq_abs] using
        And.intro (this.1.trans hSC) (And.intro (this.2.1.trans hLC)
          (And.intro (this.2.2.1.trans hSC) (this.2.2.2.trans hLC)))
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [G₂, Cs]
      apply divideByRadiusBound hR (hr p hp)
      rw [show -3 * V r p * M p = -(3 * (V r p * M p)) by ring]
      have h₁ := scaleBound 3 (by norm_num) (productBound hVr hM)
      have h₁' : |-(3 * (V r p * M p))| ≤ 3 * B ^ 2 := by simpa only [abs_neg] using h₁
      have hsum := subBound (subBound h₁' (productBound hH hVφ)) (productBound hV₂r hUφ)
      exact hsum.trans (by linarith [sq_nonneg B])
    · dsimp only [N₂, Cl]
      have hsum := addBound (productBound hUφ hV₂φ) (productBound hM hVφ)
      have hsum' : |-(U φ p * V (V φ) p + M p * V φ p)| ≤ B ^ 2 + B ^ 2 :=
        by simpa only [abs_neg] using hsum
      have hΛ : |Λ / 2 * V Ω p| ≤ |Λ / 2| * B := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hVΩ (abs_nonneg _)
      exact (addBound hsum' hΛ).trans (by linarith [sq_nonneg B])
    · dsimp only [G₃, Cs]
      apply divideByRadiusBound hR (hr p hp)
      rw [show -5 * V r p * V M p = -(5 * (V r p * V M p)) by ring,
        show 4 * V (V r) p * M p = 4 * (V (V r) p * M p) by ring,
        show 2 * H p * V (V φ) p = 2 * (H p * V (V φ) p) by ring]
      have h₁ := scaleBound 5 (by norm_num) (productBound hVr hVM)
      have h₁' : |-(5 * (V r p * V M p))| ≤ 5 * B ^ 2 := by simpa only [abs_neg] using h₁
      have h₂ := scaleBound 4 (by norm_num) (productBound hV₂r hM)
      have h₃ := scaleBound 2 (by norm_num) (productBound hH hV₂φ)
      have hsum := subBound (subBound (subBound (subBound h₁' h₂) h₃) (productBound hVH hVφ))
        (productBound hV₃r hUφ)
      exact hsum.trans (by linarith)
    · dsimp only [N₃, Cl]
      rw [show 2 * M p * V (V φ) p = 2 * (M p * V (V φ) p) by ring]
      have h₂ := scaleBound 2 (by norm_num) (productBound hM hV₂φ)
      have hsum := addBound (addBound (productBound hUφ hV₃φ) h₂) (productBound hVM hVφ)
      have hsum' : |-(U φ p * V (V (V φ)) p + 2 * (M p * V (V φ) p) + V M p * V φ p)| ≤
          B ^ 2 + 2 * B ^ 2 + B ^ 2 := by simpa only [abs_neg] using hsum
      have hΛ : |Λ / 2 * V (V Ω) p| ≤ |Λ / 2| * B := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hV₂Ω (abs_nonneg _)
      exact (addBound hsum' hΛ).trans (by linarith)
  · simp only [indicator_of_notMem hs, norm_zero, hC, and_self]

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, C23 source bounds).
On a compact positive-radius portion of a side, the first-order source
rows and C23 rows for the weighted scalar and log lapse bound all raw
factors of the four transport integrands. Mixed wave derivatives and
higher radius factors are obtained from the equations. -/
theorem seamC3S1_compactJetBounds {D K : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ R B : ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hpos : ∀ p ∈ D, 0 < r p) (hcl : D ⊆ closure (interior D))
    (hK : K ⊆ D) (hR : 0 < R) (hB : 0 ≤ B) :
    let U := partialU D
    let V := partialV D
    let L := fun p => Real.log (Ω p)
    (∀ p ∈ K, R ≤ r p ∧ |r p| ≤ B ∧ |Ω p| ≤ B ∧
      |U r p| ≤ B ∧ |V r p| ≤ B ∧ |U φ p| ≤ B ∧ |V φ p| ≤ B ∧
      |V L p| ≤ B ∧ |V (V L) p| ≤ B ∧
      |Real.sqrt (r p) * V (V φ) p| ≤ B ∧
      |Real.sqrt (r p) * V (V (V φ)) p| ≤ B) →
    ∃ C ≥ 0, ∀ p ∈ K,
      |V r p| ≤ C ∧ |U φ p| ≤ C ∧ |V φ p| ≤ C ∧
      |U (V φ) p| ≤ C ∧ |U (V r) p| ≤ C ∧
      |V (V r) p| ≤ C ∧ |V (V φ) p| ≤ C ∧
      |V (U (V φ)) p| ≤ C ∧ |V (U (V r)) p| ≤ C ∧
      |V (V (V r)) p| ≤ C ∧ |V (V (V φ)) p| ≤ C ∧
      |V Ω p| ≤ C ∧ |V (V Ω) p| ≤ C := by
  intro U V L hrows
  let CQ := B / Real.sqrt R
  let CM := (B ^ 2 + B ^ 2) / (2 * R)
  let CH := |Λ / 2| * B ^ 2
  let CR₂ := B ^ 2 + B * B ^ 2
  let CO₂ := B * (B ^ 2 + B)
  let CM₁ := (B * CQ + 3 * (B * CM) + CH * B + CR₂ * B) / (2 * R)
  let CH₁ := |Λ / 2| * (B ^ 2 * B + B ^ 2)
  let CR₃ := B ^ 2 + B * CR₂ + B * B ^ 2 + 2 * (B * B * CQ)
  have hCQ : 0 ≤ CQ := by dsimp [CQ]; positivity
  have hCM : 0 ≤ CM := by dsimp [CM]; positivity
  have hCH : 0 ≤ CH := by dsimp [CH]; positivity
  have hCR₂ : 0 ≤ CR₂ := by dsimp [CR₂]; positivity
  have hCO₂ : 0 ≤ CO₂ := by dsimp [CO₂]; positivity
  have hCM₁ : 0 ≤ CM₁ := by dsimp only [CM₁]; positivity
  have hCH₁ : 0 ≤ CH₁ := by dsimp [CH₁]; positivity
  have hCR₃ : 0 ≤ CR₃ := by dsimp only [CR₃]; positivity
  let C := B + B ^ 2 + CQ + CM + CH + CR₂ + CO₂ + CM₁ + CH₁ + CR₃
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have unweight (x ρ : ℝ) (hρ : R ≤ ρ) (hx : |Real.sqrt ρ * x| ≤ B) :
      |x| ≤ CQ := by
    have hroot := Real.sqrt_pos.mpr hR
    have hroot' := Real.sqrt_le_sqrt hρ
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hx
    apply (le_div_iff₀ hroot).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hroot' (abs_nonneg _)).trans hx
  have divisor (x ρ A : ℝ) (hρ : R ≤ ρ) (hx : |x| ≤ A) :
      |x / (2 * ρ)| ≤ A / (2 * R) := by
    have hden : 0 < 2 * ρ := mul_pos two_pos (hR.trans_le hρ)
    rw [abs_div, abs_of_pos hden]
    exact (div_le_div_of_nonneg_right hx hden.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg x).trans hx) (by positivity)
        (mul_le_mul_of_nonneg_left hρ (by norm_num)))
  obtain ⟨_, _, _, _, _, _, hM_eq, _, hH_eq⟩ := Ode4.bn08_sources hsol (by norm_num) hpos
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hpD := hK hp
  obtain ⟨hr,habsr,hΩ,hUr,hVr,hUφ,hVφ,hL₁,hL₂,hQ₂w,hQ₃w⟩ := hrows p hp
  have hQ₂ := unweight _ _ hr hQ₂w
  have hQ₃ := unweight _ _ hr hQ₃w
  have hM : |U (V φ) p| ≤ CM := by
    change |partialU D (partialV D φ) p| ≤ CM
    rw [hM_eq hpD]
    unfold Ode4.bn08PhiSource
    apply divisor _ _ _ hr
    rw [abs_neg]
    exact addBound (productBound hUr hVφ) (productBound hVr hUφ)
  have hH : |U (V r) p| ≤ CH := by
    change |partialU D (partialV D r) p| ≤ CH
    rw [hH_eq hpD]
    dsimp only [Ode4.bn08RadiusSource, CH]
    rw [show Λ * Ω p * r p / 2 = (Λ / 2) * (Ω p * r p) by ring]
    exact mulBound (le_refl _) (productBound hΩ habsr)
  have hQsq : |V φ p ^ 2| ≤ B ^ 2 := by
    simpa only [pow_two] using mulBound hVφ hVφ
  have hR₂ : |V (V r) p| ≤ CR₂ := by
    change |partialV D (partialV D r) p| ≤ CR₂
    rw [Ode4.bn08_radius_constraint hsol (by norm_num) hpD]
    exact subBound (productBound hL₁ hVr) (mulBound habsr hQsq)
  obtain ⟨hO₁eq,hO₂eq,_⟩ := Ode4.bn08_lapse_jets hsol.2.1 hsol.2.2.1 hsol.2.2.2.2.2.1 hpD
  have hO₁ : |V Ω p| ≤ B ^ 2 := by
    change |partialV D Ω p| ≤ B ^ 2
    rw [hO₁eq]
    exact productBound hΩ hL₁
  have hO₂ : |V (V Ω) p| ≤ CO₂ := by
    change |partialV D (partialV D Ω) p| ≤ CO₂
    rw [hO₂eq]
    apply mulBound hΩ (addBound _ hL₂)
    simpa only [pow_two] using mulBound hL₁ hL₁
  have hM₁ : |V (U (V φ)) p| ≤ CM₁ := by
    have he := (Ode4.bn08_phi_commuted hsol (by norm_num) hpos hcl hpD).1
    have he' : V (U (V φ)) p =
        (-U r p * V (V φ) p - 3 * (V r p * U (V φ) p) -
          U (V r) p * V φ p - V (V r) p * U φ p) / (2 * r p) := by
      apply (eq_div_iff (mul_ne_zero two_ne_zero (hpos p hpD).ne')).mpr
      linear_combination he
    rw [he']
    apply divisor _ _ _ hr
    have hleft : |-U r p * V (V φ) p| ≤ B * CQ := by
      simpa only [neg_mul, abs_neg] using mulBound hUr hQ₂
    exact subBound (subBound (subBound hleft (scaleBound 3 (by norm_num) (mulBound hVr hM)))
      (mulBound hH hVφ)) (mulBound hR₂ hUφ)
  have hH₁ : |V (U (V r)) p| ≤ CH₁ := by
    change |partialV D (partialU D (partialV D r)) p| ≤ CH₁
    rw [Ode4.bn08_radius_source_derivative hsol (by norm_num) hpD]
    exact mulBound (le_refl _) (addBound (mulBound hO₁ habsr) (productBound hΩ hVr))
  have hR₃ : |V (V (V r)) p| ≤ CR₃ := by
    change |partialV D (partialV D (partialV D r)) p| ≤ CR₃
    rw [(Ode4.bn08_radius_recursion hsol (by norm_num) hpD).2.1]
    change |V (V L) p * V r p + V L p * V (V r) p -
      V r p * V φ p ^ 2 - 2 * r p * V φ p * V (V φ) p| ≤ CR₃
    rw [show 2 * r p * V φ p * V (V φ) p = 2 * (r p * V φ p * V (V φ) p) by ring]
    have hlast := scaleBound 2 (by norm_num) (mulBound (mulBound habsr hVφ) hQ₂)
    exact subBound (subBound (addBound (productBound hL₂ hVr) (mulBound hL₁ hR₂))
      (mulBound hVr hQsq)) hlast
  refine ⟨hVr.trans ?_, hUφ.trans ?_, hVφ.trans ?_, hM.trans ?_, hH.trans ?_,
    hR₂.trans ?_, hQ₂.trans ?_, hM₁.trans ?_, hH₁.trans ?_, hR₃.trans ?_, hQ₃.trans ?_,
    hO₁.trans ?_, hO₂.trans ?_⟩ <;> dsimp only [C] <;> linarith [sq_nonneg B]

private theorem rpowBoundOnInterval {x lo hi e : ℝ} (hlo : 0 < lo)
    (hx₁ : lo ≤ x) (hx₂ : x ≤ hi) :
    x ^ e ≤ max (lo ^ e) (hi ^ e) := by
  rcases le_total 0 e with he | he
  · exact (Real.rpow_le_rpow (hlo.le.trans hx₁) hx₂ he).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hlo hx₁ he).trans (le_max_left _ _)

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4 and RR-64-B-C23 §2).
On fixed positive coordinate intervals, every finite sum of the C23
monomials in U, W and U_C has a uniform bound independent of the
distance to the seam. Negative real exponents are allowed. -/
theorem seamC3S1_compactC23Weights {ι : Type*} (rows : Finset ι)
    (a b d : ι → ℝ) {uLo uHi wLo wHi cLo cHi : ℝ}
    (huLo : 0 < uLo) (hwLo : 0 < wLo) (hcLo : 0 < cLo) :
    ∃ B ≥ 0, ∀ U W Uc : ℝ, U ∈ Icc uLo uHi → W ∈ Icc wLo wHi → Uc ∈ Icc cLo cHi →
      (∑ i ∈ rows, U ^ (a i) * W ^ (b i) * Uc ^ (d i)) ≤ B := by
  let uBound := fun i => max (uLo ^ (a i)) (uHi ^ (a i))
  let wBound := fun i => max (wLo ^ (b i)) (wHi ^ (b i))
  let cBound := fun i => max (cLo ^ (d i)) (cHi ^ (d i))
  let B := ∑ i ∈ rows, uBound i * wBound i * cBound i
  have huB (i : ι) : 0 ≤ uBound i :=
    (Real.rpow_nonneg huLo.le _).trans (le_max_left _ _)
  have hwB (i : ι) : 0 ≤ wBound i :=
    (Real.rpow_nonneg hwLo.le _).trans (le_max_left _ _)
  have hcB (i : ι) : 0 ≤ cBound i :=
    (Real.rpow_nonneg hcLo.le _).trans (le_max_left _ _)
  refine ⟨B, Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (huB i) (hwB i)) (hcB i)), ?_⟩
  intro U W Uc hU hW hUc
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul
    (mul_le_mul (rpowBoundOnInterval huLo hU.1 hU.2) (rpowBoundOnInterval hwLo hW.1 hW.2)
      (Real.rpow_nonneg (hwLo.le.trans hW.1) _) (huB i))
    (rpowBoundOnInterval hcLo hUc.1 hUc.2)
    (Real.rpow_nonneg (hcLo.le.trans hUc.1) _) (mul_nonneg (huB i) (hwB i))

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, RR-64-B-C23 §2).
For the actual first strip, the cone and the matching curve at its
upper incoming endpoint keep the C23 scales U, W and U_C away from
zero at fixed epsilon. A finite sum of their real powers is bounded
on the entire strip. -/
theorem seamC3S1_firstStripC23Weights {ι : Type*} (rows : Finset ι)
    (a b d : ι → ℝ) {c Λ ε uIn uEnd : ℝ}
    (hΛ : Λ < 0) (hc : NCData.cEps c ε ≠ 0)
    (hc₁ : (NCData.cEps c ε) ^ 2 < 1) (hEnd : uEnd < 0) :
    ∃ B ≥ 0, ∀ p ∈ NCData.regionIIEps uIn uEnd c Λ ε,
      p.2 ≤ NCData.vCurveEps c Λ ε uEnd →
      ∀ uC < 0, NCData.vCurveEps c Λ ε uC = p.2 →
        (∑ i ∈ rows, |p.1| ^ (a i) * (|p.2| ^ (1 - (NCData.cEps c ε)^2)) ^ (b i) *
          |uC| ^ (d i)) ≤ B := by
  let vC := NCData.vCurveEps c Λ ε
  let β := 1 - (NCData.cEps c ε)^2
  have hmono : StrictMonoOn vC (Iic 0) := by
    intro x hx y hy hxy
    have hpow : 0 < 1 + NCData.alphaEps c ε / (NCData.cEps c ε)^2 := by
      unfold NCData.alphaEps
      have hsq := sq_pos_of_ne_zero hc
      positivity
    have hAbs : |y| < |x| := by
      rw [abs_of_nonpos hx, abs_of_nonpos hy]
      exact neg_lt_neg hxy
    have hlt := Real.rpow_lt_rpow (abs_nonneg y) hAbs hpow
    have hcoef : 0 <
        Real.rpow 4 (NCData.zEps c ε) * Real.rpow |Λ| (1 / (NCData.cEps c ε)^2) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
    dsimp only [vC, NCData.vCurveEps]
    simpa only [neg_mul, neg_lt_neg_iff] using mul_lt_mul_of_pos_left hlt hcoef
  have hvEnd : vC uEnd < 0 := NCData.vCurveEps_neg c Λ ε uEnd hΛ hc hEnd
  obtain ⟨B,hB,hbound⟩ := seamC3S1_compactC23Weights rows a b d
    (uHi := -uIn) (wHi := (-vC uIn)^β) (cHi := -uIn)
    (neg_pos.mpr hEnd) (Real.rpow_pos_of_pos (neg_pos.mpr hvEnd) β) (neg_pos.mpr hEnd)
  refine ⟨B,hB,?_⟩
  intro p hp hpv uC huC heq
  have hnegp := hp.2.1.trans_lt hEnd
  have hnegIn := hp.1.trans_lt hnegp
  have hcurveIn : vC uIn ≤ p.2 :=
    (hmono.monotoneOn hnegIn.le hnegp.le hp.1).trans hp.2.2.1
  have hneighbour : uIn ≤ uC ∧ uC ≤ uEnd := by
    constructor
    · by_contra! hlt
      have h := hmono huC.le hnegIn.le hlt
      exact (not_lt_of_ge hcurveIn) (heq ▸ h)
    · by_contra! hlt
      have h := hmono hEnd.le huC.le hlt
      exact (not_lt_of_ge hpv) (heq ▸ h)
  have hvp : p.2 < 0 := hpv.trans_lt hvEnd
  have hβ : 0 ≤ β := sub_nonneg.mpr hc₁.le
  apply hbound
  · rw [abs_of_neg hnegp]
    exact ⟨neg_le_neg hp.2.1, neg_le_neg hp.1⟩
  · rw [abs_of_neg hvp]
    exact ⟨Real.rpow_le_rpow (neg_nonneg.mpr hvEnd.le) (neg_le_neg hpv) hβ,
      Real.rpow_le_rpow (neg_nonneg.mpr hvp.le) (neg_le_neg hcurveIn) hβ⟩
  · rw [abs_of_neg huC]
    exact ⟨neg_le_neg hneighbour.2, neg_le_neg hneighbour.1⟩

end CriticalCollapse.NonColl
