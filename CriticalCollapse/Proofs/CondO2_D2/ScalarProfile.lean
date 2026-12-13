module

public import CriticalCollapse.Proofs.O2Chain.D2PerturbedScalarProfile
public import CriticalCollapse.Proofs.DoubleNull.GT32

@[expose] public section

namespace CriticalCollapse.Cond.O2D2

open Set DoubleNull O2Chain

set_option autoImplicit false

private theorem translateOutgoing (m : ℕ) (b : ℝ) :
    IsIncrDiffeoOn m (fun v : ℝ => v + b) (fun v : ℝ => v - b) univ univ := by
  refine ⟨ordConnected_univ, ordConnected_univ,
    ⟨0, mem_univ _, 1, mem_univ _, by norm_num⟩,
    fun _ _ => mem_univ _, fun _ _ => mem_univ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro v _
    dsimp
    ring
  · intro v _
    dsimp
    ring
  · exact (contDiff_id.add contDiff_const).contDiffOn
  · exact (contDiff_id.sub contDiff_const).contDiffOn
  · intro v _ w _ h
    exact add_lt_add_left h b

/-- The first-order scalar transport estimate on an original null
characteristic. Translating the outgoing coordinate lets the existing
scalar transport estimate use the prescribed power-chart weight. -/
theorem scalarProfile {N q k L H : ℝ} (hN : 4 ≤ N) (hk : 0 < k)
    (hq : q = 1 - 1 / (2 * N)) (hL : 0 < L) (hH : 0 < H) :
    ∃ C > 0, ∀ {a x V v μ Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ},
      0 < a → a ≤ x → x ≤ 1 → k * |V| ^ (2 * N / (q + 2)) ≤ a →
      IsDoubleNullSolution 3 Λ D Ω r φ →
      (∀ s ∈ Icc a x, (-s, v) ∈ D ∧ L * s ≤ r (-s, v) ∧
        |μ * partialV D r (-s, v)| ≤ H * (s ^ (q + 2) + |V| ^ (2 * N - 1)) ∧
        |partialU D φ (-s, v)| ≤ H / s) →
      |Real.sqrt (r (-a, v)) * (μ * partialV D φ (-a, v))| ≤ H * |V| ^ (N - 1) →
      |μ * partialV D φ (-x, v)| ≤
        C * (x ^ (q + 1) + |V| ^ (N - 1) * x ^ (-(1 / 2 : ℝ))) := by
  have heq : 3 - 1 / (2 * N) = q + 2 := by rw [hq]; ring
  obtain ⟨C, hC, HC⟩ := o2D2_perturbedScalarProfile hN hk hL hH
  refine ⟨C, hC, ?_⟩
  intro a x V v μ Λ D Ω r φ ha hax hx1 hmatch hSol hrows hdata
  let b := V - v
  let D' := (fun p : ℝ × ℝ => (p.1, p.2 + b)) '' D
  let w := fun p : ℝ × ℝ => (p.1, p.2 - b)
  have hid : IsIncrDiffeoOn 4 (id : ℝ → ℝ) id univ univ :=
    ⟨ordConnected_univ, ordConnected_univ, ⟨0, mem_univ _, 1, mem_univ _, by norm_num⟩,
      fun _ _ => mem_univ _, fun _ _ => mem_univ _, fun _ _ => rfl, fun _ _ => rfl,
      contDiffOn_id, contDiffOn_id, fun _ _ _ _ h => h⟩
  have rep : IsNullReparam 4 id id (fun t => t + b) (fun t => t - b)
      univ univ univ univ D D' :=
    ⟨hid, translateOutgoing 4 b, fun _ _ => ⟨mem_univ _, mem_univ _⟩, rfl⟩
  have hrel (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (_ : p ∈ D) :
      (f ∘ w) (id p.1, p.2 + b) = f p := by simp [w]
  have hΩ (p : ℝ × ℝ) (hp : p ∈ D) :
      (Ω ∘ w) (id p.1, p.2 + b) = Ω p /
        (derivWithin id univ p.1 * derivWithin (fun t : ℝ => t + b) univ p.2) := by
    rw [hrel Ω p hp]
    simp [derivWithin_univ]
  have hSol' : IsDoubleNullSolution 3 Λ D' (Ω ∘ w) (r ∘ w) (φ ∘ w) :=
    (isDoubleNullSolution_reparam_iff rep (hrel r) (hrel φ) hΩ).2 hSol
  have hshift : v + b = V := by dsimp only [b]; ring
  have hder {f : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 f D) {s : ℝ} (hsD : (-s, v) ∈ D) :
      partialU D' (f ∘ w) (-s, V) = partialU D f (-s, v) ∧
      partialV D' (f ∘ w) (-s, V) = partialV D f (-s, v) := by
    have h := partials_r_of_reparam (k := 3) rep (by decide) hSol.2.1 hF (hrel f) hsD
    simpa only [id_eq, Prod.fst, Prod.snd, hshift, derivWithin_univ, deriv_id',
      deriv_sub_const, deriv_id'', one_mul] using h
  have hRadAt (s : ℝ) : (r ∘ w) (-s, V) = r (-s, v) := by
    have h : V - b = v := by dsimp only [b]; ring
    simp [w, h]
  have hR (s : ℝ) (hs' : s ∈ Icc a x) := hder
    (hSol.2.2.2.1.of_le (by norm_num)) (hrows s hs').1
  have hP (s : ℝ) (hs' : s ∈ Icc a x) := hder
    (hSol.2.2.2.2.1.of_le (by norm_num)) (hrows s hs').1
  have hResult := HC (μ := μ) (V := V) ha hax hx1 (by rwa [heq]) hSol'
    (fun s hs' => by
      obtain ⟨hmem, hlow, hr, hφ⟩ := hrows s hs'
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact ⟨(-s, v), hmem, Prod.ext rfl hshift⟩
      · simpa only [hRadAt] using hlow
      · simpa only [heq, (hR s hs').2] using hr
      · simpa only [(hP s hs').1] using hφ)
    (by simpa only [hRadAt, (hP a ⟨le_rfl, hax⟩).2] using hdata)
  simpa only [heq, (hP x ⟨hax, le_rfl⟩).2, show q + 2 - 1 = q + 1 by ring] using hResult

/-- The matching exponent absorbs the loss in the pure incoming term
of the scalar difference. The logarithm on the outgoing term is paid
by the bounded product of epsilon and the outgoing logarithm. -/
theorem scalarEndpointDatum {N q θ k B H M : ℝ}
    (hN : 4 ≤ N) (hq : (7 / 8 : ℝ) ≤ q)
    (hθ : θ ∈ Icc 0 (1 / 3 : ℝ)) (hk : 0 < k)
    (hB : 0 < B) (hH : 0 ≤ H) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ {a y ε re f fe : ℝ},
      a ∈ Ioc 0 1 → y ∈ Ioc 0 1 → ε ∈ Icc 0 1 →
      k * a ^ ((q + 2) / (2 * N)) ≤ y →
      re ≤ B * a →
      |f| ≤ B * (a ^ (q + 1) + y ^ (N - 1) * a ^ (-(1 / 2 : ℝ))) →
      |fe - (1 - ε) * f| ≤ H * ε * (a ^ (q + 1 - 2 * θ) +
        (1 + Real.log (1 / y)) * y ^ (N - 1) * a ^ (-(1 / 2 : ℝ))) →
      ε * (1 + Real.log (1 / y)) ≤ M →
      |Real.sqrt re * fe| ≤ C * y ^ (N - 1) := by
  let K := (k ^ (N - 1))⁻¹
  have hK : 0 < K := inv_pos.mpr (Real.rpow_pos_of_pos hk _)
  let C := Real.sqrt B * (B * (K + 1) + H * (K + M))
  have hC : 0 < C := mul_pos (Real.sqrt_pos.mpr hB)
    (add_pos_of_pos_of_nonneg (by positivity) (by positivity))
  refine ⟨C, hC, ?_⟩
  intro a y ε re f fe ha hy he hmatch hRe hf hP hlog
  have hN₀ : 0 < N := by linarith
  have hN₁ : 0 ≤ N - 1 := by linarith
  have hq₀ : 0 ≤ q + 2 := by linarith
  have ha₀ : 0 < a := ha.1
  have hy₀ : 0 < y := hy.1
  have he₀ : 0 ≤ ε := he.1
  have hθ₀ : 0 ≤ θ := hθ.1
  have hθ₁ : θ ≤ 1 / 3 := hθ.2
  have hlog₀ : 0 ≤ 1 + Real.log (1 / y) :=
    add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hy.1).mpr hy.2))
  have hPow := Real.rpow_le_rpow (mul_nonneg hk.le (Real.rpow_nonneg ha₀.le _)) hmatch hN₁
  rw [Real.mul_rpow hk.le (Real.rpow_nonneg ha₀.le _), ← Real.rpow_mul ha₀.le] at hPow
  have hexp : (q + 2) / (2 * N) * (N - 1) ≤ q + 3 / 2 - 2 * θ := by
    calc
      _ ≤ (q + 2) / (2 * N) * N := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (q + 2) / 2 := by field_simp
      _ ≤ _ := by linarith
  have hA : a ^ (q + 3 / 2 - 2 * θ) ≤ K * y ^ (N - 1) := by
    apply (Real.rpow_le_rpow_of_exponent_ge ha₀ ha.2 hexp).trans
    dsimp only [K]
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hk _)).mpr (by simpa only [mul_comm] using hPow)
  have hA' : a ^ (q + 3 / 2) ≤ K * y ^ (N - 1) :=
    (Real.rpow_le_rpow_of_exponent_ge ha₀ ha.2 (by linarith)).trans hA
  have hroot : Real.sqrt re ≤ Real.sqrt B * Real.sqrt a := by
    rw [← Real.sqrt_mul hB.le]
    exact Real.sqrt_le_sqrt hRe
  have hf' : Real.sqrt a * |f| ≤ B * (K + 1) * y ^ (N - 1) := by
    calc
      _ ≤ Real.sqrt a * (B * (a ^ (q + 1) + y ^ (N - 1) * a ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg _)
      _ = B * (a ^ (q + 3 / 2) + y ^ (N - 1)) := by
        have h₁ : Real.sqrt a * a ^ (q + 1) = a ^ (q + 3 / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha₀]; congr 1; ring
        have h₂ : Real.sqrt a * a ^ (-(1 / 2 : ℝ)) = 1 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha₀]; norm_num
        linear_combination B * h₁ + B * y ^ (N - 1) * h₂
      _ ≤ B * (K * y ^ (N - 1) + y ^ (N - 1)) := by gcongr
      _ = _ := by ring
  have hP' : Real.sqrt a * |fe - (1 - ε) * f| ≤ H * (K + M) * y ^ (N - 1) := by
    calc
      _ ≤ Real.sqrt a * (H * ε * (a ^ (q + 1 - 2 * θ) +
          (1 + Real.log (1 / y)) * y ^ (N - 1) * a ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _)
      _ = H * (ε * a ^ (q + 3 / 2 - 2 * θ) + (ε * (1 + Real.log (1 / y))) * y ^ (N - 1)) := by
        have h₁ : Real.sqrt a * a ^ (q + 1 - 2 * θ) = a ^ (q + 3 / 2 - 2 * θ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha₀]; congr 1; ring
        have h₂ : Real.sqrt a * a ^ (-(1 / 2 : ℝ)) = 1 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add ha₀]; norm_num
        linear_combination H * ε * h₁ + H * ε * (1 + Real.log (1 / y)) * y ^ (N - 1) * h₂
      _ ≤ H * (K * y ^ (N - 1) + M * y ^ (N - 1)) := by
        have hεA := (mul_le_of_le_one_left (Real.rpow_nonneg ha₀.le (q + 3 / 2 - 2 * θ)) he.2).trans hA
        gcongr
      _ = _ := by ring
  have hfe : |fe| ≤ |fe - (1 - ε) * f| + |f| := by
    have hsum := abs_add_le (fe - (1 - ε) * f) ((1 - ε) * f)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg (sub_nonneg.mpr he.2)] at hsum
    have h := mul_le_of_le_one_left (abs_nonneg f) (show 1 - ε ≤ 1 by linarith)
    linarith
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ (Real.sqrt B * Real.sqrt a) * (|fe - (1 - ε) * f| + |f|) :=
      mul_le_mul hroot hfe (abs_nonneg _) (by positivity)
    _ = Real.sqrt B * (Real.sqrt a * |fe - (1 - ε) * f| + Real.sqrt a * |f|) := by ring
    _ ≤ Real.sqrt B * (H * (K + M) * y ^ (N - 1) + B * (K + 1) * y ^ (N - 1)) := by gcongr
    _ = _ := by dsimp only [C]; ring

end CriticalCollapse.Cond.O2D2
