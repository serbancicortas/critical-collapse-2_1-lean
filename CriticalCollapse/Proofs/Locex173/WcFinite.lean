module

public import CriticalCollapse.Proofs.Locex173.WcCommuted

/-!
Finiteness of `A = sup_{T∖Γ} r_t²/(r r_ρ)` and `A_k`, the coefficient bounds in
clause (W-c) of LOCEX-W (proof L.307-L.308).
-/

@[expose] public section

namespace CriticalCollapse.Locex173

open Set Finset Loc4 CriticalCollapse.LocexLean CriticalCollapse.Locex161

/-- Graph node LOCEX-W, clause (W-c), finiteness of `A` and `A_k` (proof L.307-L.308): for `r ∈ C^{k+2}(T)` with `r = 0`, `r_ρ = 1` on `Γ` and `r, r_ρ > 0` on
`T ∖ Γ`, the quantity `r_t²/(r r_ρ)` is bounded on `T ∖ Γ`, and the coefficients
`∂_t^a(R_t/R)`, `∂_t^a(R_ρ/R)` (`1 ≤ a ≤ k`) are bounded on `T`. -/
theorem locexW_coefficientBoundsFinite {u v : ℝ} (huv : u < v) (k : ℕ) {r : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ (k + 2 : ℕ) r (energyTrapezoid u v))
    (hrpos : ∀ p ∈ energyTrapezoid u v, 0 < p.1 → 0 < r p)
    (hrρpos : ∀ p ∈ energyTrapezoid u v, 0 < p.1 → 0 < partialU (energyTrapezoid u v) r p)
    (hr0 : ∀ t ∈ Icc u v, r (0, t) = 0)
    (hr1 : ∀ t ∈ Icc u v, partialU (energyTrapezoid u v) r (0, t) = 1) :
    (∃ A : ℝ, ∀ p ∈ energyTrapezoid u v, 0 < p.1 →
      partialV (energyTrapezoid u v) r p ^ 2 / (r p * partialU (energyTrapezoid u v) r p) ≤ A) ∧
    (∃ Ak : ℝ, ∀ a ∈ Finset.Icc 1 k, ∀ p ∈ energyTrapezoid u v,
      |(partialV (energyTrapezoid u v))^[a]
          (fun q => partialV (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p| +
        |(partialV (energyTrapezoid u v))^[a]
          (fun q => partialU (energyTrapezoid u v) (locexR u v r) q / locexR u v r q) p| ≤ Ak) := by
  obtain ⟨-, -, hRreg0, hR1, -, hfactor0, hRpos0, hcoef0⟩ :=
    locexW_radiusFactorization huv k hr hr0 hr1 hrpos
  set T := energyTrapezoid u v with hTdef
  set R := locexR u v r with hRdef
  have hs : UniqueDiffOn ℝ T := trapezoid_uniqueDiffOn huv
  have hTc : IsCompact T := by rw [hTdef, locexE_trapezoid_eq_deltaJ]; exact Loc4b.isCompact_deltaJ _ _
  have hRreg : ContDiffOn ℝ (k + 1 : ℕ) R T := hRreg0
  have hRpos : ∀ p ∈ T, 0 < R p := hRpos0
  have hfactor : ∀ p ∈ T, r p = p.1 * R p := hfactor0
  have hcoef : ∀ p ∈ T, 0 < p.1 →
      partialU T r p / r p = 1 / p.1 + partialU T R p / R p ∧
        partialV T r p / r p = partialV T R p / R p := hcoef0
  have hU : ∀ {n : ℕ} {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ (n + 1 : ℕ) g T →
      ContDiffOn ℝ n (partialU T g) T := by
    intro n g hg; rw [Loc4b.partialU_eq_dirD]; exact contDiffOn_dirD hs hg
  have hV : ∀ {n : ℕ} {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ (n + 1 : ℕ) g T →
      ContDiffOn ℝ n (partialV T g) T := by
    intro n g hg; rw [Loc4b.partialV_eq_dirD]; exact contDiffOn_dirD hs hg
  have hRk : ContDiffOn ℝ k R T := hRreg.of_le (by exact_mod_cast (by omega : k ≤ k + 1))
  have ha : ContDiffOn ℝ k (fun q => partialU T R q / R q) T :=
    (hU hRreg).div hRk fun q hq => (hRpos q hq).ne'
  have hb : ContDiffOn ℝ k (fun q => partialV T R q / R q) T :=
    (hV hRreg).div hRk fun q hq => (hRpos q hq).ne'
  constructor
  · -- `r_ρ` has a positive minimum on `T`
    have hrU : ContinuousOn (partialU T r) T := (hU (n := k + 1) hr).continuousOn
    have hne : T.Nonempty := ⟨(0, u), le_rfl, by simp, by linarith⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hTc.exists_isMinOn hne hrU
    have hrUpos : ∀ p ∈ T, 0 < partialU T r p := by
      intro p hp
      rcases eq_or_lt_of_le hp.1 with h0 | hpos
      · have hpt : p = (0, p.2) := Prod.ext h0.symm rfl
        have ht : p.2 ∈ Icc u v := ⟨by linarith [hp.2.1, h0], by linarith [hp.2.2, h0]⟩
        rw [hpt, hr1 p.2 ht]; norm_num
      · exact hrρpos p hp hpos
    set m := partialU T r p₀ with hm
    have hm0 : 0 < m := hrUpos p₀ hp₀
    obtain ⟨MR, hMR⟩ := hTc.exists_bound_of_continuousOn hRk.continuousOn
    obtain ⟨Mb, hMb⟩ := hTc.exists_bound_of_continuousOn hb.continuousOn
    refine ⟨Mb ^ 2 * ((v - u) / 2 * MR / m), fun p hp hρ => ?_⟩
    have hrp := hrpos p hp hρ
    have hrUp := hrUpos p hp
    have hRp := hRpos p hp
    have hbp : |partialV T R p / R p| ≤ Mb := by
      have := hMb p hp; rwa [Real.norm_eq_abs] at this
    have hRle : R p ≤ MR := by
      have := hMR p hp; rw [Real.norm_eq_abs] at this; exact (le_abs_self _).trans this
    have hρle : p.1 ≤ (v - u) / 2 := by linarith [hp.2.1, hp.2.2]
    have hmle : m ≤ partialU T r p := hmin hp
    have hsplit : partialV T r p ^ 2 / (r p * partialU T r p) =
        (partialV T r p / r p) ^ 2 * (r p / partialU T r p) := by
      field_simp
    rw [hsplit, (hcoef p hp hρ).2, hfactor p hp]
    have h1 : (partialV T R p / R p) ^ 2 ≤ Mb ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbp 2
    have h2 : p.1 * R p / partialU T r p ≤ (v - u) / 2 * MR / m := by
      rw [div_le_div_iff₀ hrUp hm0]
      have hMR0 : 0 ≤ MR := hRp.le.trans hRle
      calc p.1 * R p * m ≤ (v - u) / 2 * MR * m := by gcongr
        _ ≤ (v - u) / 2 * MR * partialU T r p := by gcongr
    have h3 : 0 ≤ p.1 * R p / partialU T r p := by positivity
    calc (partialV T R p / R p) ^ 2 * (p.1 * R p / partialU T r p)
        ≤ Mb ^ 2 * (p.1 * R p / partialU T r p) := mul_le_mul_of_nonneg_right h1 h3
      _ ≤ Mb ^ 2 * ((v - u) / 2 * MR / m) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  · -- `A_k` by compactness
    set g : ℝ × ℝ → ℝ := fun p => ∑ a ∈ Finset.Icc 1 k,
      (|(partialV T)^[a] (fun q => partialV T R q / R q) p| +
        |(partialV T)^[a] (fun q => partialU T R q / R q) p|) with hgdef
    have hgc : ContinuousOn g T := by
      refine continuousOn_finsetSum _ fun a hamem => ?_
      have hak : a ≤ k := (Finset.mem_Icc.mp hamem).2
      have hai : ContDiffOn ℝ (0 : ℕ) ((partialV T)^[a] (fun q => partialU T R q / R q)) T := by
        have := contDiffOn_iterate_partialV hs a (k - a) (g := fun q => partialU T R q / R q)
          (by rw [show k - a + a = k by omega]; exact ha)
        exact this.of_le (by exact_mod_cast Nat.zero_le _)
      have hbi : ContDiffOn ℝ (0 : ℕ) ((partialV T)^[a] (fun q => partialV T R q / R q)) T := by
        have := contDiffOn_iterate_partialV hs a (k - a) (g := fun q => partialV T R q / R q)
          (by rw [show k - a + a = k by omega]; exact hb)
        exact this.of_le (by exact_mod_cast Nat.zero_le _)
      exact hbi.continuousOn.abs.add hai.continuousOn.abs
    obtain ⟨M, hM⟩ := hTc.exists_bound_of_continuousOn hgc
    refine ⟨M, fun a ha p hp => ?_⟩
    have hle : (|(partialV T)^[a] (fun q => partialV T R q / R q) p| +
        |(partialV T)^[a] (fun q => partialU T R q / R q) p|) ≤ g p :=
      Finset.single_le_sum (f := fun a => |(partialV T)^[a] (fun q => partialV T R q / R q) p| +
        |(partialV T)^[a] (fun q => partialU T R q / R q) p|)
        (fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) ha
    have := hM p hp
    rw [Real.norm_eq_abs] at this
    exact hle.trans ((le_abs_self _).trans this)

end CriticalCollapse.Locex173
