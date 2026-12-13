module

public import CriticalCollapse.Proofs.Locex173.WcInduction
public import CriticalCollapse.Proofs.Locex173.WcFinite

/-!
The LOCEX-W theorem (L.100-L.131,
proof §2.2 L.275-L.316): the clauses (W-a), (W-b), (W-c) as one conjunction, from the proved
clause theorems (W-a: `SmallB151.locexW_flatIdentity`, `SmallB151.locexW_flatEstimate`,
`Locex161.locexW_commutedZeroDataEstimate`; W-b, W-c: this development).
-/

@[expose] public section

namespace CriticalCollapse.Locex173

open Set Finset MeasureTheory Loc4 CriticalCollapse.LocexLean CriticalCollapse.Locex161

/-- LOCEX-W (proof L.275-L.316). On `T = T(u,v)`, `u < v`,
with `r, φ ∈ C^{k+2}(T)`, `r > 0` and `r_ρ > 0` on `T ∖ Γ`, (ρt1) on `T ∖ Γ` and the centre data
`r = 0, r_ρ = 1, φ = F, φ_ρ = 0` on `Γ`:
(W-a) every `C²(T)` flat wave `w_ρρ − w_tt = H` (`H ∈ C⁰(T)`) satisfies the sideways energy
identity and `E[w](ρ') ≤ e^{ρ'}(E[w](0) + ∫∫_{T_{ρ'}} H²)`, and its `t`-commutations with zero
data satisfy `E[∂_t^m w](ρ') ≤ e^{ρ'} ∫∫_{T_{ρ'}} (∂_t^m H)²`;
(W-b) the finite centre traces, `R = ∫₀¹ r_ρ(sρ,t) ds ∈ C^{k+1}(T)`, `R = 1` on `Γ`, `r = ρR`,
`R > 0`, `r_ρ/r = 1/ρ + R_ρ/R` and `r_t/r = R_t/R` on `T ∖ Γ`;
(W-c) the commuted equation with `G_k ∈ C⁰(T)` and data, finiteness of `A` and `A_k`, the energy
bound `E[ψ_k](ρ') ≤ e^{(A+1)ρ'}(∫(F^{(k+1)})² + 2k·4^k·A_k²·ρ'·Σ_{j<k}𝓔_j)`, and its induction
in `k`. -/
theorem locexW {u v : ℝ} (huv : u < v) (k : ℕ) {r φ : ℝ × ℝ → ℝ} {F : ℝ → ℝ}
    (hr : ContDiffOn ℝ (k + 2 : ℕ) r (energyTrapezoid u v))
    (hφ : ContDiffOn ℝ (k + 2 : ℕ) φ (energyTrapezoid u v))
    (hrpos : ∀ p ∈ energyTrapezoid u v, 0 < p.1 → 0 < r p)
    (hrρpos : ∀ p ∈ energyTrapezoid u v, 0 < p.1 → 0 < partialU (energyTrapezoid u v) r p)
    (hwave : ∀ p ∈ energyTrapezoid u v, 0 < p.1 →
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) φ) p
          - partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) φ) p
          + (partialU (energyTrapezoid u v) r p / r p) * partialU (energyTrapezoid u v) φ p
        = (partialV (energyTrapezoid u v) r p / r p) * partialV (energyTrapezoid u v) φ p)
    (hr0 : ∀ t ∈ Icc u v, r (0, t) = 0)
    (hr1 : ∀ t ∈ Icc u v, partialU (energyTrapezoid u v) r (0, t) = 1)
    (hφ0 : ∀ t ∈ Icc u v, φ (0, t) = F t)
    (hφ1 : ∀ t ∈ Icc u v, partialU (energyTrapezoid u v) φ (0, t) = 0) :
    -- (W-a)
    ((∀ w H : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 w (energyTrapezoid u v) →
        ContinuousOn H (energyTrapezoid u v) →
        (∀ q ∈ energyTrapezoid u v,
          partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) w) q -
            partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) w) q = H q) →
        ∀ s : ℝ, 0 ≤ s → s ≤ (v - u) / 2 →
          realSliceEnergy u v w s +
              (∫ ρ in (0 : ℝ)..s, (partialV (energyTrapezoid u v) w (ρ, u + ρ) +
                partialU (energyTrapezoid u v) w (ρ, u + ρ)) ^ 2) +
              (∫ ρ in (0 : ℝ)..s, (partialV (energyTrapezoid u v) w (ρ, v - ρ) -
                partialU (energyTrapezoid u v) w (ρ, v - ρ)) ^ 2) =
            realSliceEnergy u v w 0 +
              2 * ∫ ρ in (0 : ℝ)..s, ∫ t in (u + ρ)..(v - ρ),
                partialU (energyTrapezoid u v) w (ρ, t) * H (ρ, t) ∧
          realSliceEnergy u v w s ≤ Real.exp s * (realSliceEnergy u v w 0 +
            ∫ ρ in (0 : ℝ)..s, ∫ t in (u + ρ)..(v - ρ), H (ρ, t) ^ 2)) ∧
      (∀ (m : ℕ) (w H : ℝ × ℝ → ℝ),
        ContDiffOn ℝ ((m + 2 : ℕ) : WithTop ℕ∞) w (energyTrapezoid u v) →
        ContDiffOn ℝ (m : WithTop ℕ∞) H (energyTrapezoid u v) →
        (∀ q ∈ energyTrapezoid u v, 0 < q.1 →
          partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v) w) q -
            partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v) w) q = H q) →
        (∀ t ∈ Icc u v, w (0, t) = 0) →
        (∀ t ∈ Icc u v, partialU (energyTrapezoid u v) w (0, t) = 0) →
        ∀ s : ℝ, 0 ≤ s → s ≤ (v - u) / 2 →
          realSliceEnergy u v ((partialV (energyTrapezoid u v))^[m] w) s ≤ Real.exp s *
            ∫ ρ in (0 : ℝ)..s, ∫ t in (u + ρ)..(v - ρ),
              ((partialV (energyTrapezoid u v))^[m] H (ρ, t)) ^ 2)) ∧
    -- (W-b)
    ((∀ i ≤ k + 2, ∀ t ∈ Icc u v, (partialV (energyTrapezoid u v))^[i] r (0, t) = 0) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → ∀ t ∈ Icc u v,
        (partialV (energyTrapezoid u v))^[j] (partialU (energyTrapezoid u v) r) (0, t) = 0) ∧
      ContDiffOn ℝ (k + 1 : ℕ) (locexR u v r) (energyTrapezoid u v) ∧
      (∀ t ∈ Icc u v, locexR u v r (0, t) = 1) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → ∀ t ∈ Icc u v,
        (partialV (energyTrapezoid u v))^[j] (locexR u v r) (0, t) = 0) ∧
      (∀ p ∈ energyTrapezoid u v, r p = p.1 * locexR u v r p) ∧
      (∀ p ∈ energyTrapezoid u v, 0 < locexR u v r p) ∧
      (∀ p ∈ energyTrapezoid u v, 0 < p.1 →
        partialU (energyTrapezoid u v) r p / r p =
            1 / p.1 + partialU (energyTrapezoid u v) (locexR u v r) p / locexR u v r p ∧
          partialV (energyTrapezoid u v) r p / r p =
            partialV (energyTrapezoid u v) (locexR u v r) p / locexR u v r p)) ∧
    -- (W-c)
    ((∀ p ∈ energyTrapezoid u v, 0 < p.1 →
      partialU (energyTrapezoid u v) (partialU (energyTrapezoid u v)
          ((partialV (energyTrapezoid u v))^[k] φ)) p
        - partialV (energyTrapezoid u v) (partialV (energyTrapezoid u v)
          ((partialV (energyTrapezoid u v))^[k] φ)) p
        + (partialU (energyTrapezoid u v) r p / r p)
          * partialU (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k] φ) p
      = (partialV (energyTrapezoid u v) r p / r p)
          * partialV (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k] φ) p
        + ∑ a ∈ Finset.Icc 1 k, (k.choose a : ℝ) *
          ((partialV (energyTrapezoid u v))^[a]
              (fun q => partialV (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p
            * partialV (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k - a] φ) p
           - (partialV (energyTrapezoid u v))^[a]
              (fun q => partialU (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p
            * partialU (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k - a] φ) p)) ∧
    ContinuousOn (fun p => ∑ a ∈ Finset.Icc 1 k, (k.choose a : ℝ) *
          ((partialV (energyTrapezoid u v))^[a]
              (fun q => partialV (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p
            * partialV (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k - a] φ) p
           - (partialV (energyTrapezoid u v))^[a]
              (fun q => partialU (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p
            * partialU (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k - a] φ) p))
      (energyTrapezoid u v) ∧
    (∀ t ∈ Icc u v,
      (partialV (energyTrapezoid u v))^[k] φ (0, t) = iteratedDerivWithin k F (Icc u v) t) ∧
    (∀ t ∈ Icc u v,
      partialU (energyTrapezoid u v) ((partialV (energyTrapezoid u v))^[k] φ) (0, t) = 0) ∧
    (∃ A : ℝ, ∀ p ∈ energyTrapezoid u v, 0 < p.1 →
      partialV (energyTrapezoid u v) r p ^ 2 / (r p * partialU (energyTrapezoid u v) r p) ≤ A) ∧
    (∃ Ak : ℝ, ∀ a ∈ Finset.Icc 1 k, ∀ p ∈ energyTrapezoid u v,
      |(partialV (energyTrapezoid u v))^[a]
          (fun q => partialV (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p| +
        |(partialV (energyTrapezoid u v))^[a]
          (fun q => partialU (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p| ≤ Ak) ∧
    (∀ A Ak s : ℝ, ∀ ℰ : ℕ → ℝ,
      (∀ p ∈ energyTrapezoid u v, 0 < p.1 →
        partialV (energyTrapezoid u v) r p ^ 2 / (r p * partialU (energyTrapezoid u v) r p) ≤ A) →
      (∀ a ∈ Finset.Icc 1 k, ∀ p ∈ energyTrapezoid u v,
        |(partialV (energyTrapezoid u v))^[a]
            (fun q => partialV (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p| +
          |(partialV (energyTrapezoid u v))^[a]
            (fun q => partialU (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p|
          ≤ Ak) →
      0 ≤ s → s ≤ (v - u) / 2 →
      (∀ j < k, ∀ ρ ∈ Icc 0 s,
        realSliceEnergy u v ((partialV (energyTrapezoid u v))^[j] φ) ρ ≤ ℰ j) →
      realSliceEnergy u v ((partialV (energyTrapezoid u v))^[k] φ) s ≤
        Real.exp ((A + 1) * s) *
          ((∫ t in u..v, iteratedDerivWithin (k + 1) F (Icc u v) t ^ 2) +
            2 * k * 4 ^ k * Ak ^ 2 * s * ∑ j ∈ range k, ℰ j)) ∧
    (∀ A Ak s : ℝ,
      (∀ p ∈ energyTrapezoid u v, 0 < p.1 →
        partialV (energyTrapezoid u v) r p ^ 2 / (r p * partialU (energyTrapezoid u v) r p) ≤ A) →
      (∀ a ∈ Finset.Icc 1 k, ∀ p ∈ energyTrapezoid u v,
        |(partialV (energyTrapezoid u v))^[a]
            (fun q => partialV (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p| +
          |(partialV (energyTrapezoid u v))^[a]
            (fun q => partialU (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p|
          ≤ Ak) →
      0 ≤ s → s ≤ (v - u) / 2 →
      ∃ B : ℕ → ℝ,
        (∀ j ≤ k, B j = Real.exp ((A + 1) * s) *
          ((∫ t in u..v, iteratedDerivWithin (j + 1) F (Icc u v) t ^ 2) +
            2 * j * 4 ^ j * Ak ^ 2 * s * ∑ i ∈ range j, B i)) ∧
        (∀ j ≤ k, ∀ ρ ∈ Icc 0 s,
          realSliceEnergy u v ((partialV (energyTrapezoid u v))^[j] φ) ρ ≤ B j))) := by
  refine ⟨⟨fun w H hw hH hw' s hs0 hs =>
      ⟨SmallB151.locexW_flatIdentity huv hw hw' hs0 hs,
        SmallB151.locexW_flatEstimate huv hw hH hw' hs0 hs⟩,
      fun m w H hw hH hw' h0 h1 s hs0 hs =>
        locexW_commutedZeroDataEstimate huv m hw hH hw' h0 h1 hs0 hs⟩,
    locexW_radiusFactorization huv k hr hr0 hr1 hrpos, ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ :=
    locexW_commutedEquation huv k hr hφ hrpos hrρpos hwave hr0 hr1 hφ0 hφ1
  obtain ⟨f1, f2⟩ := locexW_coefficientBoundsFinite huv k hr hrpos hrρpos hr0 hr1
  exact ⟨c1, c2, c3, c4, f1, f2,
    fun A Ak s ℰ hA hAk hs0 hs hℰ => locexW_commutedEnergyBound huv k hr hφ hrpos hrρpos
      hwave hr0 hr1 hφ0 hφ1 hA hAk hs0 hs hℰ,
    fun A Ak s hA hAk hs0 hs => locexW_commutedInduction huv k hr hφ hrpos hrρpos hwave hr0
      hr1 hφ0 hφ1 hA hAk hs0 hs⟩

end CriticalCollapse.Locex173
