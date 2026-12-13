module

public import Mathlib
public import CriticalCollapse.Proofs.B0.Regions

@[expose] public section

/-!
# COV-REG: region identities under the restriction `u_in ↦ u₁`

Graph node COV-REG. Every region of the
λ = 0 branch (BRANCH-ZERO §2.2, L.84–L.91; `P_{V₀}` at L.27; `Γ_P` at L.21/L.390) is
`{u_in ≤ u < 0}` intersected with a condition not mentioning `u_in`, so replacing `u_in` by
`u₁ ∈ [u_in⁰, 0)` intersects it with `{u ≥ u₁}`. The region carriers are the landed ones of
`CriticalCollapse.Proofs.B0.Regions`; the only carrier added here is the centre `Γ_P` in the
chart `(u,V)`, for which no landed carrier exists.
-/

namespace CriticalCollapse
namespace B0

open Set

/-- (arXiv v1 L.1301, L.1846): the centre
`Γ_P := {u_in ≤ u < 0, V = V_Γ(u)}` of `P_{V₀}` in the chart `(u,V)`, `V_Γ(u) = -|u|^{1/(2n)}`
(the image of `Γ = {u = v}` under `V = -|v|^{1/(2n)}`). -/
noncomputable def gammaP (n : ℕ) (uIn : ℝ) : Set (ℝ × ℝ) :=
  {q | uIn ≤ q.1 ∧ q.1 < 0 ∧ q.2 = b0VGamma n q.1}

/-- The outgoing initial cone `{u = u₁} × [V_Γ(u₁), V₀]` of `P_{V₀}(u₁)`. -/
noncomputable def outgoingCone (n : ℕ) (u1 V0 : ℝ) : Set (ℝ × ℝ) :=
  {u1} ×ˢ Icc (b0VGamma n u1) V0

section CovReg

variable {n : ℕ} {Λ uIn0 u1 : ℝ}

/-- Generic form: `{u_in⁰ ≤ u ∧ P}` restricted to `{u ≥ u₁}` is `{u₁ ≤ u ∧ P}`. -/
lemma setOf_le_fst_inter (h : uIn0 ≤ u1) (P : ℝ × ℝ → Prop) :
    {p : ℝ × ℝ | u1 ≤ p.1 ∧ P p} = {p : ℝ × ℝ | uIn0 ≤ p.1 ∧ P p} ∩ {p | u1 ≤ p.1} := by
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨le_trans h h1, h2⟩, h1⟩
  · rintro ⟨⟨_, h2⟩, h1⟩
    exact ⟨h1, h2⟩

lemma regionI_restrict (h : uIn0 ≤ u1) :
    regionI n Λ u1 = regionI n Λ uIn0 ∩ {p | u1 ≤ p.1} :=
  setOf_le_fst_inter h _

lemma regionII_restrict (h : uIn0 ≤ u1) :
    regionII n Λ u1 = regionII n Λ uIn0 ∩ {p | u1 ≤ p.1} :=
  setOf_le_fst_inter h _

lemma curveC_restrict (h : uIn0 ≤ u1) :
    curveC n Λ u1 = curveC n Λ uIn0 ∩ {p | u1 ≤ p.1} :=
  setOf_le_fst_inter h _

lemma coneC0minus_restrict (h : uIn0 ≤ u1) :
    coneC0minus u1 = coneC0minus uIn0 ∩ {p | u1 ≤ p.1} :=
  setOf_le_fst_inter h _

lemma regionExt_restrict (h : uIn0 ≤ u1) (V0 : ℝ) :
    regionExt u1 V0 = regionExt uIn0 V0 ∩ {p | u1 ≤ p.1} :=
  setOf_le_fst_inter h _

lemma gammaP_restrict (h : uIn0 ≤ u1) :
    gammaP n u1 = gammaP n uIn0 ∩ {p | u1 ≤ p.1} :=
  setOf_le_fst_inter h _

lemma b0P_restrict (h : uIn0 ≤ u1) (V0 : ℝ) :
    b0P n u1 V0 = b0P n uIn0 V0 ∩ {p | u1 ≤ p.1} :=
  setOf_le_fst_inter h _

/-- `𝒟(u₁) = 𝒟 ∩ {u ≥ u₁}` (not part of the COV-REG list, used with it by
COV-RESTRICT-DERIVED). -/
lemma b0D_restrict (h : uIn0 ≤ u1) : b0D u1 = b0D uIn0 ∩ {p | u1 ≤ p.1} :=
  setOf_le_fst_inter h _

/-- The slice `{u = u₁}` of `P_{V₀}(u₁)` is the outgoing cone `{u₁} × [V_Γ(u₁), V₀]`. -/
lemma b0P_inter_eq_outgoingCone (hu1 : u1 < 0) (V0 : ℝ) :
    b0P n u1 V0 ∩ {q | q.1 = u1} = outgoingCone n u1 V0 := by
  ext ⟨u, V⟩
  simp only [b0P, outgoingCone, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_singleton_iff,
    mem_Icc]
  constructor
  · rintro ⟨⟨_, _, h3, h4⟩, h5⟩
    subst h5
    exact ⟨rfl, h3, h4⟩
  · rintro ⟨h5, h3, h4⟩
    subst h5
    exact ⟨⟨le_refl _, hu1, h3, h4⟩, rfl⟩

end CovReg

/-- Graph node COV-REG: for every `u₁ ∈ [u_in⁰, 0)`,
`ℛ^I(u₁) = ℛ^I ∩ {u ≥ u₁}`, `ℛ^II(u₁) = ℛ^II ∩ {u ≥ u₁}`, `𝒞(u₁) = 𝒞 ∩ {u ≥ u₁}`,
`C₀⁻(u₁) = C₀⁻ ∩ {u ≥ u₁}`, `ℛ_Ext(u₁) = ℛ_Ext ∩ {u ≥ u₁}`, `Γ_P(u₁) = Γ_P ∩ {u ≥ u₁}`,
`P_{V₀}(u₁) = P_{V₀} ∩ {u ≥ u₁}`, and the outgoing initial cone of `P_{V₀}(u₁)` (its slice
`{u = u₁}`) is `{u₁} × [V_Γ(u₁), V₀]`. Here a region "at `u₁`" is the landed region carrier with
`u_in := u₁`, and the unadorned region is the one with `u_in := u_in⁰`. -/
theorem covReg (n : ℕ) (Λ : ℝ) {uIn0 u1 : ℝ} (hu1 : u1 ∈ Ico uIn0 0) (V0 : ℝ) :
    regionI n Λ u1 = regionI n Λ uIn0 ∩ {p | u1 ≤ p.1} ∧
      regionII n Λ u1 = regionII n Λ uIn0 ∩ {p | u1 ≤ p.1} ∧
      curveC n Λ u1 = curveC n Λ uIn0 ∩ {p | u1 ≤ p.1} ∧
      coneC0minus u1 = coneC0minus uIn0 ∩ {p | u1 ≤ p.1} ∧
      regionExt u1 V0 = regionExt uIn0 V0 ∩ {p | u1 ≤ p.1} ∧
      gammaP n u1 = gammaP n uIn0 ∩ {p | u1 ≤ p.1} ∧
      b0P n u1 V0 = b0P n uIn0 V0 ∩ {p | u1 ≤ p.1} ∧
      b0P n u1 V0 ∩ {q | q.1 = u1} = outgoingCone n u1 V0 :=
  ⟨regionI_restrict hu1.1, regionII_restrict hu1.1, curveC_restrict hu1.1,
    coneC0minus_restrict hu1.1, regionExt_restrict hu1.1 V0, gammaP_restrict hu1.1,
    b0P_restrict hu1.1 V0, b0P_inter_eq_outgoingCone hu1.2 V0⟩

end B0
end CriticalCollapse
