module

public import CriticalCollapse.Proofs.Ap263.Root

@[expose] public section
namespace CriticalCollapse.Ap263
open Set Geom LocRi191 Gcc258

/-- Graph node GT-CONT-AP: with the landed maximum
norm on triples, the component sum is bounded by three times the source
sum |X|+|partial_u X|+|partial_xi X|. This keeps the source norm convention
explicit without changing the allowed dependence of the final constant. -/
theorem firstOrderSize_le_sourceNorm (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    firstOrderSize D Ω r φ p ≤ 3 *
      (‖(r p,Real.log (Ω p),φ p)‖ +
       ‖(partialU D r p,partialU D (fun q => Real.log (Ω q)) p,partialU D φ p)‖ +
       ‖(partialV D r p,partialV D (fun q => Real.log (Ω q)) p,partialV D φ p)‖) := by
  have triple (a b c : ℝ) : |a|+|b|+|c| ≤ 3 * ‖(a,b,c)‖ := by
    rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
    have h1 := le_max_left |a| (max |b| |c|)
    have h2 := (le_max_left |b| |c|).trans (le_max_right |a| (max |b| |c|))
    have h3 := (le_max_right |b| |c|).trans (le_max_right |a| (max |b| |c|))
    linarith
  have h1 := triple (r p) (Real.log (Ω p)) (φ p)
  have h2 := triple (partialU D r p) (partialU D (fun q => Real.log (Ω q)) p) (partialU D φ p)
  have h3 := triple (partialV D r p) (partialV D (fun q => Real.log (Ω q)) p) (partialV D φ p)
  unfold firstOrderSize
  linarith

/-- Graph node GT-CONT-AP, literal source-norm
rectangle export. The only known-region premise is the source bound for
|X|+|partial_u X|+|partial_xi X|, and the conclusion bounds every component
and first within-domain derivative by an explicit uniform constant. -/
theorem gtContAp_sourceNorm_typeR_nondegenerate {k : ℕ} {Λ u₁ u₂ v₁ v₂ r₀ M CZ : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kR u₁ u₂ v₁ v₂) (dataR u₁ u₂ v₁ v₂) ∅ a Ωd rd φd)
    (hΛ : Λ < 0) (hu : u₁ < u₂) (hv : v₁ < v₂)
    {P : Set (ℝ × ℝ)} (hPc : IsCompact P) (hP : IsBPast (kR u₁ u₂ v₁ v₂) P)
    (hr₀ : 0 < r₀)
    (hbound : ∀ p ∈ (d.domain ∩ P) \ (dataR u₁ u₂ v₁ v₂ ∩ (d.domain ∩ P)),
      r₀ ≤ d.radius p ∧ d.lapse p ≤ M)
    (hCZ : ∀ p ∈ (d.domain ∩ P) ∩ closure (dataR u₁ u₂ v₁ v₂ ∩ (d.domain ∩ P)),
      ‖(d.radius p,Real.log (d.lapse p),d.scalar p)‖ +
      ‖(partialU d.domain d.radius p,partialU d.domain (fun q => Real.log (d.lapse q)) p,partialU d.domain d.scalar p)‖ +
      ‖(partialV d.domain d.radius p,partialV d.domain (fun q => Real.log (d.lapse q)) p,partialV d.domain d.scalar p)‖ ≤ CZ) :
    ∀ p ∈ d.domain ∩ P,
      firstOrderSize d.domain d.lapse d.radius d.scalar p ≤
        firstOrderBound Λ r₀ (max M 0) (max (3*CZ) 1) ((u₂-u₁)+(v₂-v₁)) := by
  apply gtContAp_typeR d hΛ hu hv hPc hP hr₀ hbound
  intro p hp
  exact (firstOrderSize_le_sourceNorm _ _ _ _ p).trans
    (mul_le_mul_of_nonneg_left (hCZ p hp) (by norm_num))

/-- Graph node GT-CONT-AP: the explicit C1
constant dominates its positive known-region control, also when a side
length is zero. This is the numerical bound used in the degenerate case. -/
theorem firstOrderBound_ge_control {Λ r₀ M B Δ : ℝ} (hM : 0 ≤ M)
    (hB : 0 < B) (hΔ : 0 ≤ Δ) : B ≤ firstOrderBound Λ r₀ M B Δ := by
  have hE : 1 ≤ Real.exp (4 * (1 + |Λ| * M / 2) * Δ) := Real.one_le_exp (by positivity)
  have hR : 6*B ≤ radiusBound Λ M B Δ := by
    unfold radiusBound
    nlinarith [mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 6*B)]
  have hF : 0 ≤ scalarBound Λ r₀ M B Δ := by unfold scalarBound; positivity
  have hW : 0 ≤ lapseMixedBound Λ r₀ M B Δ := by unfold lapseMixedBound; positivity
  have h1 : 0 ≤ Δ * scalarBound Λ r₀ M B Δ := mul_nonneg hΔ hF
  have h2 : 0 ≤ lapseMixedBound Λ r₀ M B Δ * Δ := mul_nonneg hW hΔ
  have h3 : 0 ≤ Δ * (B + lapseMixedBound Λ r₀ M B Δ * Δ) := mul_nonneg hΔ (by positivity)
  unfold firstOrderBound
  linarith

/-- Graph node GT-CONT-AP, source-norm rectangle
export without additional side-length hypotheses. A degenerate rectangle
lies entirely in its data edges; otherwise the analytic estimate applies. -/
theorem gtContAp_sourceNorm_typeR {k : ℕ} {Λ u₁ u₂ v₁ v₂ r₀ M CZ : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kR u₁ u₂ v₁ v₂) (dataR u₁ u₂ v₁ v₂) ∅ a Ωd rd φd)
    (hΛ : Λ < 0)
    {P : Set (ℝ × ℝ)} (hPc : IsCompact P) (hP : IsBPast (kR u₁ u₂ v₁ v₂) P)
    (hr₀ : 0 < r₀)
    (hbound : ∀ p ∈ (d.domain ∩ P) \ (dataR u₁ u₂ v₁ v₂ ∩ (d.domain ∩ P)),
      r₀ ≤ d.radius p ∧ d.lapse p ≤ M)
    (hCZ : ∀ p ∈ (d.domain ∩ P) ∩ closure (dataR u₁ u₂ v₁ v₂ ∩ (d.domain ∩ P)),
      ‖(d.radius p,Real.log (d.lapse p),d.scalar p)‖ +
      ‖(partialU d.domain d.radius p,partialU d.domain (fun q => Real.log (d.lapse q)) p,partialU d.domain d.scalar p)‖ +
      ‖(partialV d.domain d.radius p,partialV d.domain (fun q => Real.log (d.lapse q)) p,partialV d.domain d.scalar p)‖ ≤ CZ) :
    ∀ p ∈ d.domain ∩ P,
      firstOrderSize d.domain d.lapse d.radius d.scalar p ≤
        firstOrderBound Λ r₀ (max M 0) (max (3*CZ) 1) ((u₂-u₁)+(v₂-v₁)) := by
  have hdeg (hside : u₂ ≤ u₁ ∨ v₂ ≤ v₁) :
      ∀ p ∈ d.domain ∩ P,
        firstOrderSize d.domain d.lapse d.radius d.scalar p ≤
          firstOrderBound Λ r₀ (max M 0) (max (3*CZ) 1) ((u₂-u₁)+(v₂-v₁)) := by
    intro p hp
    have hpK := d.sub hp.1
    have hpdata : p ∈ dataR u₁ u₂ v₁ v₂ := by
      rcases hside with hu | hv
      · exact Or.inl ⟨by change p.1 = u₂; have := hpK.1.1; have := hpK.1.2; linarith,hpK.2⟩
      · exact Or.inr ⟨hpK.1,by change p.2 = v₁; have := hpK.2.1; have := hpK.2.2; linarith⟩
    have hnorm := hCZ p ⟨hp,subset_closure ⟨hpdata,hp⟩⟩
    calc firstOrderSize d.domain d.lapse d.radius d.scalar p
        ≤ 3*CZ := (firstOrderSize_le_sourceNorm _ _ _ _ p).trans
          (mul_le_mul_of_nonneg_left hnorm (by norm_num))
      _ ≤ max (3*CZ) 1 := le_max_left _ _
      _ ≤ _ := firstOrderBound_ge_control (le_max_right _ _)
        (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
        (by linarith [hpK.1.1,hpK.1.2,hpK.2.1,hpK.2.2])
  by_cases hu : u₁ < u₂
  · by_cases hv : v₁ < v₂
    · exact gtContAp_sourceNorm_typeR_nondegenerate d hΛ hu hv hPc hP hr₀ hbound hCZ
    · exact hdeg (Or.inr (le_of_not_gt hv))
  · exact hdeg (Or.inl (le_of_not_gt hu))

/-- Graph node GT-CONT-AP, literal source-norm
mixed export. The known-region bound is the collar bound in the source
triple norm, and the explicit estimate depends only on the allowed parameters. -/
theorem gtContAp_sourceNorm_typeM {k : ℕ} {Λ u₁ uS X₂ r₀ M CN δc aN : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kM u₁ uS X₂) (dataM u₁ uS X₂) centerLine a Ωd rd φd)
    (hΛ : Λ < 0) (hu : u₁ < uS) (hv : uS < X₂)
    {P : Set (ℝ × ℝ)} (hPc : IsCompact P) (hP : IsBPast (kM u₁ uS X₂) P)
    (hδ : 0 < δc) (ha : 0 < aN) (hr₀ : 0 < r₀)
    (hbound : ∀ p ∈ (d.domain ∩ P) \ mixedCollar u₁ uS X₂ (δc/4) (aN/2),
      r₀ ≤ d.radius p ∧ d.lapse p ≤ M)
    (hCN : ∀ p ∈ closure (mixedCollar u₁ uS X₂ (δc/2) (aN/2)),
      ‖(d.radius p,Real.log (d.lapse p),d.scalar p)‖ +
      ‖(partialU d.domain d.radius p,partialU d.domain (fun q => Real.log (d.lapse q)) p,partialU d.domain d.scalar p)‖ +
      ‖(partialV d.domain d.radius p,partialV d.domain (fun q => Real.log (d.lapse q)) p,partialV d.domain d.scalar p)‖ ≤ CN) :
    ∀ p ∈ d.domain ∩ P,
      firstOrderSize d.domain d.lapse d.radius d.scalar p ≤
        firstOrderBound Λ r₀ (max M 0) (max (3*CN) 1) ((uS-u₁)+(X₂-u₁)) := by
  apply gtContAp_typeM d hΛ hu hv hPc hP hδ ha hr₀ hbound
  intro p hp
  exact (firstOrderSize_le_sourceNorm _ _ _ _ p).trans
    (mul_le_mul_of_nonneg_left (hCN p hp) (by norm_num))

end CriticalCollapse.Ap263
