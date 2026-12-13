module

public import CriticalCollapse.Proofs.GtChain176.Union
public import CriticalCollapse.Proofs.Calc.PartialCalc

@[expose] public section
namespace CriticalCollapse.Gt21Fix188
open Set Filter Topology GtChain176

variable {k : ℕ} {Λ rIn : ℝ} {φd : ℝ → ℝ}

/--: the fields of the union of all developments, defined
only on D*: the membership proof `hp : p ∈ unionDomain` is an argument and there is
no default branch ( representation fix for `GtChain176.unionFields`).
They are the fields of a development through `p`; GT-19 makes them independent of
that choice. -/
noncomputable def unionFields' (k : ℕ) (Λ rIn : ℝ) (φd : ℝ → ℝ) (p : ℝ × ℝ)
    (hp : p ∈ unionDomain k Λ rIn φd) : ℝ × ℝ × ℝ :=
  let d := Classical.choose hp
  (d.lapse p, d.radius p, d.scalar p)

theorem unionFields_eq_unionFields' {p : ℝ × ℝ} (hp : p ∈ unionDomain k Λ rIn φd) :
    unionFields k Λ rIn φd p = unionFields' k Λ rIn φd p hp := by
  classical
  simp only [unionFields, unionFields', dite_eq_left hp]

/-- `IsDevelopment` depends on the fields only through their values on the domain. -/
theorem isDevelopment_congr {D : Set (ℝ × ℝ)} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (h1 : EqOn Ω Ω' D) (h2 : EqOn r r' D) (h3 : EqOn φ φ' D)
    (h : IsDevelopment k Λ rIn φd D Ω r φ) : IsDevelopment k Λ rIn φd D Ω' r' φ' := by
  obtain ⟨h0, hsub, hopen, hpast, hcone, ⟨hk, hud, hΩ, hr, hφ, hpos, heq⟩, hreg, hmass,
    hinit⟩ := h
  have hlog : EqOn (fun q => Real.log (Ω q)) (fun q => Real.log (Ω' q)) D :=
    fun q hq => by simp only [h1 hq]
  refine ⟨h0, hsub, hopen, hpast, hcone, ⟨hk, hud, hΩ.congr h1.symm, hr.congr h2.symm,
    hφ.congr h3.symm, fun p hp => (h1 hp) ▸ hpos p hp, ?_⟩, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨e1, e2, e3, e4, e5⟩ := heq p hp
    have pUφ := Calc.partialU_congr h3 hp
    have pVφ := Calc.partialV_congr h3 hp
    have pUr := Calc.partialU_congr h2 hp
    have pVr := Calc.partialV_congr h2 hp
    have pUVφ : partialU D (partialV D φ) p = partialU D (partialV D φ') p :=
      Calc.partialU_congr (fun q hq => Calc.partialV_congr h3 hq) hp
    have pUVr : partialU D (partialV D r) p = partialU D (partialV D r') p :=
      Calc.partialU_congr (fun q hq => Calc.partialV_congr h2 hq) hp
    have pUVl : partialU D (partialV D (fun q => Real.log (Ω q))) p =
        partialU D (partialV D (fun q => Real.log (Ω' q))) p :=
      Calc.partialU_congr (fun q hq => Calc.partialV_congr hlog hq) hp
    have pU2 : partialU D (fun q => (Ω q)⁻¹ * partialU D r q) p =
        partialU D (fun q => (Ω' q)⁻¹ * partialU D r' q) p :=
      Calc.partialU_congr (fun q hq => by simp only [h1 hq, Calc.partialU_congr h2 hq]) hp
    have pV2 : partialV D (fun q => (Ω q)⁻¹ * partialV D r q) p =
        partialV D (fun q => (Ω' q)⁻¹ * partialV D r' q) p :=
      Calc.partialV_congr (fun q hq => by simp only [h1 hq, Calc.partialV_congr h2 hq]) hp
    have a1 := h1 hp
    have a2 := h2 hp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← pUVφ, ← pUφ, ← pVφ, ← pUr, ← pVr, ← a2]; exact e1
    · rw [← pUVr, ← a1, ← a2]; exact e2
    · rw [← pUVl, ← pUφ, ← pVφ, ← a1]; exact e3
    · rw [← pU2, ← a1, ← a2, ← pUφ]; exact e4
    · rw [← pV2, ← a1, ← a2, ← pVφ]; exact e5
  · intro p hp
    rw [← h2 hp]; exact hreg p hp
  · intro p hp hc
    have := hmass p hp hc
    unfold hawkingMass at this ⊢
    rw [← h1 hp, ← h2 hp, ← Calc.partialU_congr h2 hp, ← Calc.partialV_congr h2 hp]
    exact this
  · intro p hp
    rw [← h2 (hcone hp), ← h3 (hcone hp)]; exact hinit p hp

theorem isMaximalDevelopment_congr {D : Set (ℝ × ℝ)} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (h1 : EqOn Ω Ω' D) (h2 : EqOn r r' D) (h3 : EqOn φ φ' D)
    (h : IsMaximalDevelopment k Λ rIn φd D Ω r φ) :
    IsMaximalDevelopment k Λ rIn φd D Ω' r' φ' :=
  ⟨isDevelopment_congr h1 h2 h3 h.1, fun D' Ω2 r2 φ2 hd hsub e1 e2 e3 =>
    h.2 D' Ω2 r2 φ2 hd hsub (h1.trans e1) (h2.trans e2) (h3.trans e3)⟩

/-- Graph node GT-21, restated with the domain-indexed
union fields `unionFields'` (no default off D*): given one development, D* carries a
development, it is the unique maximal development, and every development is contained
in D* and agrees with it. All clauses quantify only over points of D*. Since
`IsDevelopment` takes fields on `ℝ × ℝ`, the first two clauses hold for every total
extension of the domain-indexed fields (the predicate only sees values on D*). -/
theorem gt21
    (hex : ∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment k Λ rIn φd D Ω r φ) :
    (∀ Ω r φ : ℝ × ℝ → ℝ,
      (∀ (p : ℝ × ℝ) (hp : p ∈ unionDomain k Λ rIn φd),
        (Ω p, r p, φ p) = unionFields' k Λ rIn φd p hp) →
      IsDevelopment k Λ rIn φd (unionDomain k Λ rIn φd) Ω r φ) ∧
    ((∀ Ω r φ : ℝ × ℝ → ℝ,
      (∀ (p : ℝ × ℝ) (hp : p ∈ unionDomain k Λ rIn φd),
        (Ω p, r p, φ p) = unionFields' k Λ rIn φd p hp) →
      IsMaximalDevelopment k Λ rIn φd (unionDomain k Λ rIn φd) Ω r φ) ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment k Λ rIn φd D Ω r φ →
        D = unionDomain k Λ rIn φd ∧
        ∀ (p : ℝ × ℝ) (hp : p ∈ unionDomain k Λ rIn φd),
          (Ω p, r p, φ p) = unionFields' k Λ rIn φd p hp) ∧
    (∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment k Λ rIn φd D Ω r φ →
      D ⊆ unionDomain k Λ rIn φd ∧
      ∀ (p : ℝ × ℝ) (_ : p ∈ D) (hp : p ∈ unionDomain k Λ rIn φd),
        (Ω p, r p, φ p) = unionFields' k Λ rIn φd p hp) := by
  have H := GtChain176.gt21 (k := k) (Λ := Λ) (rIn := rIn) (φd := φd) hex
  obtain ⟨hU, ⟨hM, hMu⟩, hC⟩ := H
  have key : ∀ (Ω r φ : ℝ × ℝ → ℝ),
      (∀ (p : ℝ × ℝ) (hp : p ∈ unionDomain k Λ rIn φd),
        (Ω p, r p, φ p) = unionFields' k Λ rIn φd p hp) →
      EqOn Ω (fun p => (unionFields k Λ rIn φd p).1) (unionDomain k Λ rIn φd) ∧
      EqOn r (fun p => (unionFields k Λ rIn φd p).2.1) (unionDomain k Λ rIn φd) ∧
      EqOn φ (fun p => (unionFields k Λ rIn φd p).2.2) (unionDomain k Λ rIn φd) := by
    intro Ω r φ h
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩ <;>
      simp only [unionFields_eq_unionFields' hp, ← h p hp]
  have back : ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      EqOn Ω (fun p => (unionFields k Λ rIn φd p).1) D →
      EqOn r (fun p => (unionFields k Λ rIn φd p).2.1) D →
      EqOn φ (fun p => (unionFields k Λ rIn φd p).2.2) D →
      ∀ (p : ℝ × ℝ) (_ : p ∈ D) (hp : p ∈ unionDomain k Λ rIn φd),
        (Ω p, r p, φ p) = unionFields' k Λ rIn φd p hp := by
    intro D Ω r φ e1 e2 e3 p hpD hp
    rw [← unionFields_eq_unionFields' hp, e1 hpD, e2 hpD, e3 hpD]
  refine ⟨fun Ω r φ h => ?_, ⟨fun Ω r φ h => ?_, fun D Ω r φ hmax => ?_⟩,
    fun D Ω r φ hd => ?_⟩
  · have e := key Ω r φ h
    exact isDevelopment_congr e.1.symm e.2.1.symm e.2.2.symm hU
  · have e := key Ω r φ h
    exact isMaximalDevelopment_congr e.1.symm e.2.1.symm e.2.2.symm hM
  · obtain ⟨hD, e1, e2, e3⟩ := hMu D Ω r φ hmax
    exact ⟨hD, back _ Ω r φ (hD ▸ e1) (hD ▸ e2) (hD ▸ e3) |> fun f p hp => f p hp hp⟩
  · obtain ⟨hD, e1, e2, e3⟩ := hC D Ω r φ hd
    exact ⟨hD, back D Ω r φ e1 e2 e3⟩

end CriticalCollapse.Gt21Fix188
