module

public import CriticalCollapse.Model.HawkingMass
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Proofs.B0.Regions
public import CriticalCollapse.Proofs.Elem.B0Par
public import CriticalCollapse.Proofs.Riabc272.Root
public import CriticalCollapse.Proofs.Riasm275.Regularity
public import CriticalCollapse.Proofs.Riasm275.Trace
public import CriticalCollapse.Proofs.Rij276.Jets
public import CriticalCollapse.Proofs.Ria279.Region

@[expose] public section

/-!
# B0-IN31: consumed form of Proposition 3.1 on `ℛ^I`

Graph node `B0-IN31`.
Consumes the landed Region I existence, centre-data, smoothness, and centre-jet
exports (`RIA-BC`, `RIA-SM`, `RIA-SG`, `RIA-JET`, `P:main-proposition-region-i#jets-and-smoothness`)
to supply the `C^∞` centre-normalized solution of the five double-null equations on
`ℛ^I` up to `Γ` and `{u = u_in}`, including `∂_u r = -1/2`, `m = 0`, and
`φ(u, u) = -c log(-u)` on `Γ`.
-/

namespace CriticalCollapse
namespace B0in286

open Set DoubleNull Elem Riabc272 Riasm275 Rij276 Ria279
open scoped ContDiff

/-- For `n ≥ 4`, the `B0-REGIONS` carrier `B0.regionI n Λ uIn` (defined via `b0c`,
`b0z`, `b0K`, `b0vC`) coincides with the frozen Section 3 carrier
`CriticalCollapse.regionI (b0c n) Λ uIn`. -/
lemma b0RegionI_eq_regionI {n : ℕ} (hn : 4 ≤ n) (Λ uIn : ℝ) :
    B0.regionI n Λ uIn = CriticalCollapse.regionI (b0c n) Λ uIn := by
  have hc : 0 < b0c n ^ 2 := by
    have hmem := (b0Par_c_sq_mem n hn).1
    linarith [hmem.1]
  have hz : b0z n = zC (b0c n) := rfl
  have hK : b0K n Λ = (4 : ℝ) ^ zC (b0c n) * |Λ| ^ (1 / b0c n ^ 2) := by
    rw [b0K, hz]
  have hexp : b0c n ^ 2 + 2 = 1 + alphaC (b0c n) / b0c n ^ 2 := by
    rw [alphaC, mul_div_cancel_left₀ _ hc.ne']
    ring
  ext p
  simp only [B0.regionI, CriticalCollapse.regionI, b0vC, mem_ofPred_eq]
  rw [hK, hexp]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, h3, ?_⟩ <;> linarith

/-- On `regionK (c^2) K uIn` under `(P1)`, any `C^2` solution with `HasCenterData`
satisfies `∂_u r = -1/2` and `m = 0` at every centre point `(u, u) ∈ R`. -/
lemma b0In31_centerGauge {Λ c K uIn : ℝ} (hc : 0 ≤ c ^ 2) (hK : 0 < K) (huIn : uIn < 0)
    (hP1 : K * |uIn| ^ (c ^ 2 + 1) < 1) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (Ri211.regionK (c ^ 2) K uIn) Ω2 r φ)
    (hdata : HasCenterData (Ri211.regionK (c ^ 2) K uIn) (phiCenterLog c) Ω2 r φ) :
    ∀ p ∈ Ri211.regionK (c ^ 2) K uIn, p.1 = p.2 →
      partialU (Ri211.regionK (c ^ 2) K uIn) r p = -(1 / 2) ∧
        hawkingMass Λ (Ri211.regionK (c ^ 2) K uIn) Ω2 r p = 0 := by
  let R := Ri211.regionK (c ^ 2) K uIn
  intro p hp he
  have hp_eq : p = (p.1, p.1) := Prod.ext rfl he.symm
  rw [hp_eq]
  have ht : p.1 ∈ Ico uIn 0 := ⟨hp.1, hp.2.1⟩
  obtain ⟨b, h, htb, hb, hh, htube⟩ := regionI_centreTube hc hK huIn hP1 ht
  have hd : ∀ s ∈ Icc p.1 b, (s, s) ∈ R := fun s hs' => by
    simpa using htube s hs' 0 ⟨le_rfl, hh.le⟩
  let C := LocexRi184.centreOfSolution hs htb hb hh htube
    (fun s hs' => (hdata.1 (s, s) (hd s hs')).2.mpr rfl)
    (fun s hs' => (hdata.2 (s, s) (hd s hs') rfl).1)
  have hjet := LocexRi184.riaJet C hs.2.2.2.2.2.1
    (fun s hs' => (hdata.2 (s, s) (hd s hs') rfl).2.2.2.2.1)
    (fun q hq => (hs.2.2.2.2.2.2 q hq).2.2.2.2)
    (s := p.1) ⟨le_rfl, htb.le⟩
  have hru : partialU R r (p.1, p.1) = -(1 / 2) := by
    change partialU C.D C.radius (p.1, p.1) = -(1 / 2)
    have hjet_ru : partialU C.D C.radius (p.1, p.1) = -1 / 2 := hjet.2.2.2.2.2.2.1
    linarith
  have hc_data := hdata.2 (p.1, p.1) (hd p.1 ⟨le_rfl, htb.le⟩) rfl
  have hr0 : r (p.1, p.1) = 0 := (hdata.1 (p.1, p.1) (hd p.1 ⟨le_rfl, htb.le⟩)).2.mpr rfl
  have hmass : hawkingMass Λ R Ω2 r (p.1, p.1) = 0 := by
    unfold hawkingMass
    rw [hc_data.2.2.2.2.1, hru, hc_data.1, hr0]
    norm_num
  exact ⟨hru, hmass⟩

/-- Graph node B0-IN31,
general `c` form: for `Λ < 0` and `3/4 ≤ c² < 1` (either sign of `c`), there exists a
threshold `U₃ > 0` depending only on `c` and `|Λ|` such that for every `u_in ∈ [-U₃, 0)`,
there exists a `C^∞` double-null solution `(Ω², r, φ)` on `regionI c Λ u_in` (up to `Γ`
and `{u = u_in}`) with centre-normalized data (`r = 0`, `∂_v r = -∂_u r = 1/2`,
`Ω² = 1`, `m = 0` on `Γ`) and `φ(u, u) = -c log(-u)` on `Γ`. -/
theorem b0In31_of_c (c Λ : ℝ) (hΛ : Λ < 0) (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) :
    ∃ U₃ > 0, ∀ uIn ∈ Set.Ico (-U₃) 0,
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
        let R := CriticalCollapse.regionI c Λ uIn
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ R Ω2 r φ) ∧
        ContDiffOn ℝ ∞ Ω2 R ∧
        ContDiffOn ℝ ∞ r R ∧
        ContDiffOn ℝ ∞ φ R ∧
        HasCenterData R (phiCenterLog c) Ω2 r φ ∧
        (∀ t ∈ Set.Ico uIn 0, (t, t) ∈ R) ∧
        (∀ p ∈ R, p.1 = p.2 →
          partialU R r p = -(1 / 2) ∧ hawkingMass Λ R Ω2 r p = 0) := by
  let K := (4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2)
  have hc_pos : 0 < c ^ 2 := by linarith only [hc₁]
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  let U₃ := bootstrapThreshold Λ (c ^ 2) K
  have hU₃ : 0 < U₃ := riaBc_threshold_positive hΛ hc₁ hc₂ hK
  refine ⟨U₃, hU₃, ?_⟩
  intro uIn huIn
  have hcut : |uIn| ≤ U₃ := by
    rw [abs_of_neg huIn.2]
    linarith only [huIn.1]
  have hP1 := riaBc_threshold_p1 hΛ hc₁ hc₂ hK huIn.2 hcut
  obtain ⟨-, -, ⟨Ω2, r, φ, hs, hdata, hpos, -⟩, -⟩ :=
    riaBc hΛ hc₁ hc₂ hK huIn.2 hcut
  have hcentre : ∀ t, (t, t) ∈ Ri211.regionK (c ^ 2) K uIn →
      r (t, t) = 0 ∧ partialV (Ri211.regionK (c ^ 2) K uIn) r (t, t) = 1 / 2 ∧
      Ω2 (t, t) = 1 ∧ φ (t, t) = phiCenterLog c t := by
    intro t ht
    have hh := hdata.2 (t, t) ht rfl
    exact ⟨(hdata.1 (t, t) ht).2.mpr rfl, hh.1, hh.2.2.2.2.1, hh.2.1⟩
  obtain ⟨hΩ, hr, hφ⟩ := riaSm hΛ hc₁ hc₂ hK huIn.2 hcut hs hpos hcentre
  have hdiag : ∀ t ∈ Ico uIn 0, (t, t) ∈ Ri211.regionK (c ^ 2) K uIn :=
    fun t ht => riaSg_diagonal_mem (sq_nonneg c) hK huIn.2 hP1 ht
  have hgauge := b0In31_centerGauge (sq_nonneg c) hK huIn.2 hP1 hs hdata
  have heq : CriticalCollapse.regionI c Λ uIn = Ri211.regionK (c ^ 2) K uIn :=
    regionI_eq_regionK hc_pos
  refine ⟨Ω2, r, φ, ?_⟩
  dsimp only
  rw [heq]
  refine ⟨?_, hΩ, hr, hφ, hdata, hdiag, hgauge⟩
  intro k hk
  exact ⟨hk, hs.2.1, hΩ.of_le (by simp), hr.of_le (by simp), hφ.of_le (by simp), hs.2.2.2.2.2⟩

/-- Graph node B0-IN31:
for `n ≥ 4` and `Λ < 0` (with `c = √((2n-1)/(2n))` so `c² ∈ [7/8, 1) ⊂ [3/4, 1)`),
there exists a threshold `U₃ > 0` depending only on `c` and `|Λ|` such that for every
`u_in ∈ [-U₃, 0)`, there exists a solution `(Ω², r, φ)` of the five double-null equations
on `B0.regionI n Λ u_in` which is `C^∞` up to `Γ` and `{u = u_in}`, is centre-normalized
(`r = 0`, `∂_v r = -∂_u r = 1/2`, `Ω² = 1`, `m = 0` on `Γ`), and satisfies
`φ(u, u) = -c log(-u)` on `Γ`. -/
theorem b0In31 (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U₃ > 0, ∀ uIn ∈ Set.Ico (-U₃) 0,
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
        let R := B0.regionI n Λ uIn
        let c := b0c n
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ R Ω2 r φ) ∧
        ContDiffOn ℝ ∞ Ω2 R ∧
        ContDiffOn ℝ ∞ r R ∧
        ContDiffOn ℝ ∞ φ R ∧
        HasCenterData R (phiCenterLog c) Ω2 r φ ∧
        (∀ t ∈ Set.Ico uIn 0, (t, t) ∈ R) ∧
        (∀ p ∈ R, p.1 = p.2 →
          partialU R r p = -(1 / 2) ∧ hawkingMass Λ R Ω2 r p = 0) := by
  have hmem := b0Par_c_sq_mem n hn
  have hsub := hmem.2 hmem.1
  obtain ⟨U₃, hU₃, h⟩ := b0In31_of_c (b0c n) Λ hΛ hsub.1 hsub.2
  refine ⟨U₃, hU₃, ?_⟩
  intro uIn huIn
  obtain ⟨Ω2, r, φ, hsol⟩ := h uIn huIn
  refine ⟨Ω2, r, φ, ?_⟩
  dsimp only
  rwa [b0RegionI_eq_regionI hn Λ uIn]

end B0in286
end CriticalCollapse
