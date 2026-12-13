module

public import CriticalCollapse.Proofs.Reg41.Inputs
public import CriticalCollapse.Proofs.Reg41.Bridge
public import CriticalCollapse.Proofs.Chi.OneSideBridge

@[expose] public section

/-!
# B0-REG41, step S3: one-sided assembly up to `C₀⁻`

 (conclusion) and L.359 (S3).  The region is
`ℛ^II = toUV n '' regionII n Λ uIn` in the chart `(u,V)` and `C₀⁻ = coneC0minus uIn`.
The S1/S2/R0 output "every `∂_u^a ∂_V^b` of `φ, ℓ` (`a+b ≤ 3`) and of `r` (`a+b ≤ 4`) extends
continuously to `ℛ^II ∪ C₀⁻`" is carried by `Reg41WordExtensions` (all orderings of the
partials; on `ℛ^II` they coincide by smoothness).  From it, B0-ONESIDE together with the all-order
bridge `reg41_iteratedFDerivWithin_extension` gives the one-sided `C³/C⁴/C³` conclusion for the
extensions.
-/

namespace CriticalCollapse
namespace B0

open Set Filter Topology Elem

/-- Exponentiation step of B0-REG41 ("Ω̄² = e^ℓ ∈ C³"): if
`log Ω2` is `C^k` on `S` and `Ω2 > 0` on `S`, then `Ω2` is `C^k` on `S`. -/
theorem reg41_expLog_contDiffOn {S : Set (ℝ × ℝ)} {k : ℕ} {Ω2 : ℝ × ℝ → ℝ}
    (hΩ : ∀ p ∈ S, 0 < Ω2 p)
    (hl : ContDiffOn ℝ k (fun p => Real.log (Ω2 p)) S) :
    ContDiffOn ℝ k Ω2 S := by
  have he : ContDiffOn ℝ k (fun p => Real.exp (Real.log (Ω2 p))) S :=
    Real.contDiff_exp.comp_contDiffOn hl
  apply he.congr
  intro p hp
  exact (Real.exp_log (hΩ p hp)).symm

/-- Continuous extension to `R ∪ C` of every ordered coordinate word (`partialU`/`partialV`
within `R`) of length `≤ k` of `f`; length `0` is the continuous extension of `f` itself.
This is the form of the B0-REG41 clause "every `∂_u^a ∂_V^b f` with `a + b ≤ k` extends
continuously to `ℛ^II ∪ C₀⁻`". -/
def Reg41WordExtensions (R C : Set (ℝ × ℝ)) (k : ℕ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ j : ℕ, j ≤ k → ∀ w : Fin j → Bool,
    ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (R ∪ C) ∧ EqOn F (reg41Word R j w f) R

/-- `V_𝒞` is continuous. -/
theorem b0VC_continuous (n : ℕ) (Λ : ℝ) : Continuous (b0VC n Λ) := by
  unfold b0VC b0Vchart b0vC
  have hn : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
  have hc : (0 : ℝ) ≤ b0c n ^ 2 + 2 := by positivity
  exact ((continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr hc)).abs.rpow_const
    fun _ => Or.inr hn).neg

/-- For `V_𝒞(u₁) < V₁` there is `u₁' ∈ (u₁, 0)` with `V_𝒞(u₁') < V₁`. -/
theorem reg41_exists_wider {n : ℕ} {Λ : ℝ} {u1 V1 : ℝ} (hu1 : u1 < 0)
    (hV1 : b0VC n Λ u1 < V1) : ∃ u1' : ℝ, u1 < u1' ∧ u1' < 0 ∧ b0VC n Λ u1' < V1 := by
  have h1 : ∀ᶠ u in 𝓝[>] u1, b0VC n Λ u < V1 :=
    ((b0VC_continuous n Λ).continuousAt.eventually_lt continuousAt_const hV1).filter_mono
      nhdsWithin_le_nhds
  have h2 : ∀ᶠ u in 𝓝[>] u1, u1 < u := self_mem_nhdsWithin
  have h3 : ∀ᶠ u in 𝓝[>] u1, u < 0 := (eventually_lt_nhds hu1).filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu⟩ := (h1.and (h2.and h3)).exists
  exact ⟨u, hu.2.1, hu.2.2, hu.1⟩

/-- B0-REG41, S3 for one field ( with B0-ONESIDE, B0-REGIONS): if `f` is
`C^k` on `ℛ^II`, `f'` is a continuous extension of `f` to `ℛ^II ∪ C₀⁻`, and all ordered coordinate
words of `f` of length `≤ k` extend continuously to `ℛ^II ∪ C₀⁻`, then `f'` is `C^k` (one-sided at
`V = 0`) on every `[u_in, u₁] × [V₁, 0]`, `u₁ < 0`, `V₁ ∈ (V_𝒞(u₁), 0)`. -/
theorem reg41_oneField_rectangle {n : ℕ} (hn : 1 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) {uIn : ℝ} (k : ℕ)
    {f f' : ℝ × ℝ → ℝ}
    (hR : UniqueDiffOn ℝ (toUV n '' regionII n Λ uIn))
    (hf : ContDiffOn ℝ k f (toUV n '' regionII n Λ uIn))
    (hf' : ContinuousOn f' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))
    (heq : EqOn f' f (toUV n '' regionII n Λ uIn))
    (hW : Reg41WordExtensions (toUV n '' regionII n Λ uIn) (coneC0minus uIn) k f) :
    ∀ u1 : ℝ, u1 < 0 → ∀ V1 ∈ Ioo (b0VC n Λ u1) 0,
      ContDiffOn ℝ k f' (Icc uIn u1 ×ˢ Icc V1 0) := by
  intro u1 hu1 V1 hV1
  rcases lt_or_ge u1 uIn with hlt | hle
  · rw [Icc_eq_empty (not_le.2 hlt), empty_prod]; exact contDiffOn_empty
  obtain ⟨u1', hu11', hu1'0, hVC⟩ := reg41_exists_wider (n := n) (Λ := Λ) hu1 hV1.1
  set a : ℝ := (b0VC n Λ u1' + V1) / 2 with ha_def
  have ha1 : b0VC n Λ u1' < a := by rw [ha_def]; linarith
  have haV : a < V1 := by rw [ha_def]; linarith
  have ha0 : a < 0 := by linarith [hV1.2]
  have hIoc : (Icc uIn u1').OrdConnected := ordConnected_Icc
  have hInt : (Icc uIn u1').Nontrivial :=
    ⟨uIn, ⟨le_rfl, by linarith⟩, u1', ⟨by linarith, le_rfl⟩, ne_of_lt (by linarith)⟩
  have hTR : Icc uIn u1' ×ˢ Ioo a 0 ⊆ toUV n '' regionII n Λ uIn :=
    (prod_mono subset_rfl Ioo_subset_Ico_self).trans
      (product_subset_regionII hn hΛ hu1'0 ⟨ha1, ha0⟩)
  have hSRC : Icc uIn u1' ×ˢ Ioc a 0 ⊆ toUV n '' regionII n Λ uIn ∪ coneC0minus uIn := by
    rintro ⟨u, V⟩ ⟨hu, hV⟩
    rcases lt_or_eq_of_le hV.2 with h | h
    · exact Or.inl (hTR ⟨hu, hV.1, h⟩)
    · exact Or.inr ⟨hu.1, lt_of_le_of_lt hu.2 hu1'0, h⟩
  have hTu : UniqueDiffOn ℝ (Icc uIn u1' ×ˢ Ioo a 0) :=
    (uniqueDiffOn_Icc (by linarith)).prod isOpen_Ioo.uniqueDiffOn
  have hmain : ContDiffOn ℝ k f' (Icc uIn u1' ×ˢ Ioc a 0) := by
    refine Chi.b0Reg41_oneField_fromDerivativeExtensions hIoc hInt ha0 k ?_ (hf'.mono hSRC) ?_
    · exact (hf.mono hTR).congr fun x hx => heq (hTR hx)
    · intro j _ hjk
      obtain ⟨F, hFc, hFeq⟩ := reg41_iteratedFDerivWithin_extension hR hTu hTR hf hjk
        (fun w => by
          obtain ⟨G, hGc, hGeq⟩ := hW j hjk w
          exact ⟨G, hGc.mono hSRC, hGeq.mono hTR⟩)
      refine ⟨F, hFc, fun x hx => ?_⟩
      rw [hFeq hx]
      exact (iteratedFDerivWithin_congr (fun y hy => heq (hTR hy)) hx j).symm
  refine hmain.mono (prod_mono (Icc_subset_Icc le_rfl hu11'.le) ?_)
  intro V hV
  exact ⟨lt_of_lt_of_le haV hV.1, hV.2⟩

/-- Graph node B0-REG41, conditional form `_of_wordExtensions`:
under (Q0), (Q1') (`Reg41Inputs`, chart `(u,V)`, `ℛ^II = toUV n '' regionII n Λ uIn`) and the
standing `n ≥ 4`, `Λ < 0`, suppose every ordered `∂_u/∂_V` word of `φ`, `ℓ = log Ω̄²` of length
`≤ 3` and of `r` of length `≤ 4` extends continuously to `ℛ^II ∪ C₀⁻` (the first conclusion
clause of the node, the joint output of R0, S1, S2; premises `hφ`, `hl`, `hr`).  Then there are
extensions `Ω̄²'`, `r'`, `φ'` of `Ω̄²`, `r`, `φ` to `ℛ^II ∪ C₀⁻`, continuous there, with
`Ω̄²' > 0` on `C₀⁻`, such that on every `[u_in, u₁] × [V₁, 0]` (`u₁ < 0`,
`V₁ ∈ (V_𝒞(u₁), 0)`): `φ' ∈ C³`, `log Ω̄²' ∈ C³`, `r' ∈ C⁴`, `Ω̄²' = e^{ℓ'} ∈ C³`, one-sided at
`V = 0` (B0-ONESIDE). -/
theorem b0Reg41_of_wordExtensions {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) {uIn : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : Reg41Inputs n Λ uIn Ω2 r φ)
    (hφ : Reg41WordExtensions (toUV n '' regionII n Λ uIn) (coneC0minus uIn) 3 φ)
    (hl : Reg41WordExtensions (toUV n '' regionII n Λ uIn) (coneC0minus uIn) 3
      (fun p => Real.log (Ω2 p)))
    (hr : Reg41WordExtensions (toUV n '' regionII n Λ uIn) (coneC0minus uIn) 4 r) :
    ∃ Ω2' r' φ' : ℝ × ℝ → ℝ,
      EqOn Ω2' Ω2 (toUV n '' regionII n Λ uIn) ∧ EqOn r' r (toUV n '' regionII n Λ uIn) ∧
      EqOn φ' φ (toUV n '' regionII n Λ uIn) ∧
      ContinuousOn Ω2' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ContinuousOn r' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      ContinuousOn φ' (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn) ∧
      (∀ p ∈ coneC0minus uIn, 0 < Ω2' p) ∧
      ∀ u1 : ℝ, u1 < 0 → ∀ V1 ∈ Ioo (b0VC n Λ u1) 0,
        ContDiffOn ℝ 3 φ' (Icc uIn u1 ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 3 (fun p => Real.log (Ω2' p)) (Icc uIn u1 ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 4 r' (Icc uIn u1 ×ˢ Icc V1 0) ∧
        ContDiffOn ℝ 3 Ω2' (Icc uIn u1 ×ˢ Icc V1 0) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨_, hU, hΩc, hrc, hφc, hpos, _⟩ := h.smoothSolution 5 (by norm_num)
  obtain ⟨φ', hφ'c, hφ'eq⟩ := hφ 0 (Nat.zero_le _) Fin.elim0
  obtain ⟨l', hl'c, hl'eq⟩ := hl 0 (Nat.zero_le _) Fin.elim0
  obtain ⟨r', hr'c, hr'eq⟩ := hr 0 (Nat.zero_le _) Fin.elim0
  have hφ'eq' : EqOn φ' φ (toUV n '' regionII n Λ uIn) := hφ'eq
  have hl'eq' : EqOn l' (fun p => Real.log (Ω2 p)) (toUV n '' regionII n Λ uIn) := hl'eq
  have hr'eq' : EqOn r' r (toUV n '' regionII n Λ uIn) := hr'eq
  have hlogc : ContDiffOn ℝ (3 : ℕ) (fun p => Real.log (Ω2 p)) (toUV n '' regionII n Λ uIn) :=
    (hΩc.log fun p hp => (hpos p hp).ne').of_le (by norm_num)
  have hφ3 : ContDiffOn ℝ (3 : ℕ) φ (toUV n '' regionII n Λ uIn) := hφc.of_le (by norm_num)
  have hr4 : ContDiffOn ℝ (4 : ℕ) r (toUV n '' regionII n Λ uIn) := hrc.of_le (by norm_num)
  refine ⟨fun p => Real.exp (l' p), r', φ', ?_, hr'eq', hφ'eq', ?_, hr'c, hφ'c,
    fun p _ => Real.exp_pos _, ?_⟩
  · intro p hp
    simp only
    rw [hl'eq' hp, Real.exp_log (hpos p hp)]
  · exact Real.continuous_exp.comp_continuousOn hl'c
  · intro u1 hu1 V1 hV1
    have hL := reg41_oneField_rectangle hn1 hΛ 3 hU hlogc hl'c hl'eq' hl u1 hu1 V1 hV1
    refine ⟨reg41_oneField_rectangle hn1 hΛ 3 hU hφ3 hφ'c hφ'eq' hφ u1 hu1 V1 hV1, ?_,
      reg41_oneField_rectangle hn1 hΛ 4 hU hr4 hr'c hr'eq' hr u1 hu1 V1 hV1, ?_⟩
    · exact hL.congr fun p _ => Real.log_exp _
    · exact Real.contDiff_exp.comp_contDiffOn hL

end B0
end CriticalCollapse
