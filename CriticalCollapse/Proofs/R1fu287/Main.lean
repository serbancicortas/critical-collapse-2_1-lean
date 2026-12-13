module

public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Riabc272.Root
public import CriticalCollapse.Proofs.Riasm275.Root
public import CriticalCollapse.Proofs.Ria279.Region
public import CriticalCollapse.Proofs.Ria279.Closure
public import CriticalCollapse.Proofs.Ria279.Singularity
public import CriticalCollapse.Proofs.Ria279.ScalarFirst
public import CriticalCollapse.Proofs.Ria279.LapseRadius
public import CriticalCollapse.Proofs.Ria279.ImprovedAll
public import CriticalCollapse.Proofs.Ria279.C2Parent
public import CriticalCollapse.Proofs.Ria279.LapseParentFive
public import CriticalCollapse.Proofs.Ria279.C3ParentFive
public import CriticalCollapse.Proofs.Ria279.C3PhiParentSix
public import CriticalCollapse.Proofs.Ria279.C3LapseParentFive

@[expose] public section
namespace CriticalCollapse.R1fu287

open Set Filter Topology

/-- L.32 (`K = 4^z |Λ|^{1/c²}`): the Region I
curve coefficient as a function of `c` and `|Λ|`. -/
noncomputable def r1fK (c absΛ : ℝ) : ℝ :=
  (4 : ℝ) ^ zC c * absΛ ^ (1 / c ^ 2)

/-- Positivity of `r1fK c absΛ` for `0 < absΛ`. -/
lemma r1fK_pos {c absΛ : ℝ} (hΛ : 0 < absΛ) : 0 < r1fK c absΛ := by
  unfold r1fK
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hΛ _)

/-- Bridge from `regionI c Λ uIn` to `regionK (c^2) (r1fK c |Λ|) uIn` (via
`Ria279.regionI_eq_regionK`). -/
lemma regionI_eq_regionK_r1fK {c Λ uIn : ℝ} (hc : 0 < c ^ 2) :
    regionI c Λ uIn = Ri211.regionK (c ^ 2) (r1fK c |Λ|) uIn :=
  Ria279.regionI_eq_regionK hc

/-- L.42–45 (R1F-U): shrink any positive
Proposition 3.1 threshold `U₀` depending only on `c` and `|Λ|` so that
`U₃ ≤ 1`, `|Λ| U₃² ≤ 1`, and `K (5/4)^{c²+2} U₃^{c²+1} ≤ 1/8`. -/
noncomputable def r1fShrinkU3 (c absΛ U0 : ℝ) : ℝ :=
  min U0 (min 1 (min (Real.sqrt (1 / absΛ))
    ((1 / (8 * r1fK c absΛ * (5 / 4 : ℝ) ^ (c ^ 2 + 2))) ^ (1 / (c ^ 2 + 1)))))

/-- L.47 (R1F-U): `U_F := (4/5) U₃`. -/
noncomputable def r1fUFOf (U3 : ℝ) : ℝ := (4 / 5 : ℝ) * U3

/-- Positivity of the shrunk threshold `r1fShrinkU3 c absΛ U0`. -/
lemma r1fShrinkU3_pos {c absΛ U0 : ℝ} (hΛ : 0 < absΛ) (hU0 : 0 < U0) :
    0 < r1fShrinkU3 c absΛ U0 := by
  have hK : 0 < r1fK c absΛ := r1fK_pos hΛ
  unfold r1fShrinkU3
  positivity

/-- The shrunk threshold `r1fShrinkU3 c absΛ U0` does not exceed `U0`. -/
lemma r1fShrinkU3_le {c absΛ U0 : ℝ} : r1fShrinkU3 c absΛ U0 ≤ U0 :=
  min_le_left _ _

/-- L.42–45 (R1F-U): the three explicit
smallness inequalities satisfied by `U₃ = r1fShrinkU3 c |Λ| U₀`. -/
lemma r1fShrinkU3_conditions {c absΛ U0 : ℝ} (hΛ : 0 < absΛ) (hU0 : 0 < U0) :
    let U3 := r1fShrinkU3 c absΛ U0
    0 < U3 ∧
    U3 ≤ U0 ∧
    U3 ≤ 1 ∧
    absΛ * U3 ^ 2 ≤ 1 ∧
    r1fK c absΛ * (5 / 4 : ℝ) ^ (c ^ 2 + 2) * U3 ^ (c ^ 2 + 1) ≤ 1 / 8 := by
  intro U3
  have hpos : 0 < U3 := r1fShrinkU3_pos hΛ hU0
  have hle0 : U3 ≤ U0 := r1fShrinkU3_le
  have hrest : U3 ≤ min 1 (min (Real.sqrt (1 / absΛ))
      ((1 / (8 * r1fK c absΛ * (5 / 4 : ℝ) ^ (c ^ 2 + 2))) ^ (1 / (c ^ 2 + 1)))) :=
    min_le_right _ _
  have h1 : U3 ≤ 1 := hrest.trans (min_le_left _ _)
  have h2 : U3 ≤ Real.sqrt (1 / absΛ) :=
    (hrest.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h3 : U3 ≤ (1 / (8 * r1fK c absΛ * (5 / 4 : ℝ) ^ (c ^ 2 + 2))) ^ (1 / (c ^ 2 + 1)) :=
    (hrest.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsq : U3 ^ 2 ≤ 1 / absΛ := by
    have hs := pow_le_pow_left₀ hpos.le h2 2
    rwa [Real.sq_sqrt (by positivity)] at hs
  have hΛU : absΛ * U3 ^ 2 ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hsq hΛ.le
    rwa [mul_one_div_cancel hΛ.ne'] at hm
  have hK : 0 < r1fK c absΛ := r1fK_pos hΛ
  have hA : 0 < 8 * (r1fK c absΛ * (5 / 4 : ℝ) ^ (c ^ 2 + 2)) := by positivity
  have hβ : 0 < c ^ 2 + 1 := by positivity
  have h3' : U3 ≤ (1 / (8 * (r1fK c absΛ * (5 / 4 : ℝ) ^ (c ^ 2 + 2)))) ^ (1 / (c ^ 2 + 1)) := by
    simpa only [mul_assoc] using h3
  have hcut := Riabc272.riaBc_power_cutoff hA hβ hpos.le h3'
  have hKpow : r1fK c absΛ * (5 / 4 : ℝ) ^ (c ^ 2 + 2) * U3 ^ (c ^ 2 + 1) ≤ 1 / 8 := by
    linarith only [hcut]
  exact ⟨hpos, hle0, h1, hΛU, hKpow⟩

/-- Basic relations between `U_F = (4/5) U_3` and `U_3`. -/
lemma r1fUFOf_props {U3 : ℝ} (hU3 : 0 < U3) (hU3_le : U3 ≤ 1) :
    0 < r1fUFOf U3 ∧ r1fUFOf U3 < U3 ∧ r1fUFOf U3 < 1 ∧ (5 / 4 : ℝ) * r1fUFOf U3 = U3 := by
  unfold r1fUFOf
  refine ⟨by linarith, by linarith, by linarith, by ring⟩

/-- For any `uIn ∈ [-U_F, 0)` where `U_F = (4/5) U_3`, `uIn ∈ [-U_3, 0)` and
`(u, v) ∈ regionI c Λ uIn` satisfies `|v| ≤ |u| ≤ |uIn| ≤ U_F < U_3 ≤ 1` (for `Λ < 0`). -/
lemma regionI_smallness_coords {c Λ U3 uIn : ℝ} (hΛ : Λ < 0) (hc : 0 < c ^ 2)
    (hU3 : 0 < U3) (hU3_le1 : U3 ≤ 1)
    (hK : r1fK c |Λ| * (5 / 4 : ℝ) ^ (c ^ 2 + 2) * U3 ^ (c ^ 2 + 1) ≤ 1 / 8)
    (huIn : uIn ∈ Set.Ico (-r1fUFOf U3) 0) :
    uIn ∈ Set.Ico (-U3) 0 ∧
    |uIn| ≤ r1fUFOf U3 ∧
    r1fK c |Λ| * |uIn| ^ (c ^ 2 + 1) ≤ 1 / 8 ∧
    ∀ p ∈ regionI c Λ uIn,
      p.1 < 0 ∧ p.2 < 0 ∧ |p.2| ≤ |p.1| ∧ |p.1| ≤ |uIn| ∧ |p.1| ≤ 1 := by
  have hUF := r1fUFOf_props hU3 hU3_le1
  have hu3 : uIn ∈ Set.Ico (-U3) 0 := ⟨by linarith [huIn.1, hUF.2.1], huIn.2⟩
  have habs : |uIn| ≤ r1fUFOf U3 := by
    rw [abs_of_neg huIn.2]
    linarith [huIn.1]
  have hu_le_U3 : |uIn| ≤ U3 := habs.trans hUF.2.1.le
  have hpow_le : |uIn| ^ (c ^ 2 + 1) ≤ U3 ^ (c ^ 2 + 1) :=
    Real.rpow_le_rpow (abs_nonneg _) hu_le_U3 (by positivity)
  have hfive : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ (c ^ 2 + 2) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hKpos : 0 < r1fK c |Λ| := r1fK_pos (abs_pos.mpr hΛ.ne)
  have hKU : r1fK c |Λ| * |uIn| ^ (c ^ 2 + 1) ≤ 1 / 8 := by
    calc
      r1fK c |Λ| * |uIn| ^ (c ^ 2 + 1)
          ≤ r1fK c |Λ| * U3 ^ (c ^ 2 + 1) := mul_le_mul_of_nonneg_left hpow_le hKpos.le
      _ = r1fK c |Λ| * 1 * U3 ^ (c ^ 2 + 1) := by ring
      _ ≤ r1fK c |Λ| * (5 / 4 : ℝ) ^ (c ^ 2 + 2) * U3 ^ (c ^ 2 + 1) := by
          gcongr
      _ ≤ 1 / 8 := hK
  refine ⟨hu3, habs, hKU, ?_⟩
  intro p hp
  rw [regionI_eq_regionK_r1fK hc] at hp
  have hp2neg : p.2 < 0 := hp.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hKpos (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))
  have hvu : |p.2| ≤ |p.1| := by
    rw [abs_of_neg hp.2.1, abs_of_neg hp2neg]
    linarith [hp.2.2.1]
  have huuIn : |p.1| ≤ |uIn| := by
    rw [abs_of_neg hp.2.1, abs_of_neg huIn.2]
    linarith [hp.1]
  exact ⟨hp.2.1, hp2neg, hvu, huuIn, huuIn.trans (hu_le_U3.trans hU3_le1)⟩

/-- Monotonicity of `regionI` in `uIn`: if `uIn ≤ uIn'`, then `regionI c Λ uIn' ⊆ regionI c Λ uIn`. -/
lemma regionI_subset_of_le {c Λ uIn uIn' : ℝ} (hle : uIn ≤ uIn') :
    regionI c Λ uIn' ⊆ regionI c Λ uIn :=
  fun _ hp => ⟨hle.trans hp.1, hp.2⟩

/-- `regionI c Λ uIn` has `UniqueDiffOn ℝ` whenever `|uIn| ≤ bootstrapThreshold Λ (c^2) (r1fK c |Λ|)`. -/
lemma regionI_uniqueDiffOn {Λ c uIn : ℝ} (hΛ : Λ < 0) (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1)
    (huIn : uIn < 0) (hcut : |uIn| ≤ Riabc272.bootstrapThreshold Λ (c ^ 2) (r1fK c |Λ|)) :
    UniqueDiffOn ℝ (regionI c Λ uIn) := by
  have hd : 0 < c ^ 2 := by linarith only [hc₁]
  have hK : 0 < r1fK c |Λ| := r1fK_pos (abs_pos.mpr hΛ.ne)
  rw [regionI_eq_regionK_r1fK hd]
  exact Riabc272.riaBc_region_uniqueDiff (sq_nonneg c) hK huIn
    (Riabc272.riaBc_threshold_p1 hΛ hc₁ hc₂ hK huIn hcut)

/-- `HasCenterData` restricts from `D` to any `Q ⊆ D` with `UniqueDiffOn ℝ Q` when
`(Ω, r, φ)` is a `C²` double-null solution on `D`. -/
lemma hasCenterData_mono {Λ : ℝ} {D Q : Set (ℝ × ℝ)} {φΓ : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ) (hdata : HasCenterData D φΓ Ω r φ)
    (hQD : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q) :
    HasCenterData Q φΓ Ω r φ := by
  refine ⟨fun p hp => hdata.1 p (hQD hp), ?_⟩
  intro p hp he
  have hpD := hQD hp
  have hc := hdata.2 p hpD he
  have hΩd : DifferentiableWithinAt ℝ Ω D p := hs.2.2.1.differentiableOn (by norm_num) p hpD
  have hrd : DifferentiableWithinAt ℝ r D p := hs.2.2.2.1.differentiableOn (by norm_num) p hpD
  have hφd : DifferentiableWithinAt ℝ φ D p := hs.2.2.2.2.1.differentiableOn (by norm_num) p hpD
  refine ⟨?_, hc.2.1, ?_, ?_, hc.2.2.2.2.1, ?_, ?_⟩
  · rw [Model2.partialV_subset hQD hQ hp hrd]; exact hc.1
  · rw [Model2.partialU_subset hQD hQ hp hφd]; exact hc.2.2.1
  · rw [Model2.partialV_subset hQD hQ hp hφd]; exact hc.2.2.2.1
  · rw [Model2.partialU_subset hQD hQ hp hΩd]; exact hc.2.2.2.2.2.1
  · rw [Model2.partialV_subset hQD hQ hp hΩd]; exact hc.2.2.2.2.2.2

/-- Extract `r > 0` off `Γ` and the reduced centre trace assumptions of `Riabc272` from
`HasCenterData`. -/
lemma centerHypotheses_of_hasCenterData {D : Set (ℝ × ℝ)} {φΓ : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hdata : HasCenterData D φΓ Ω r φ) :
    (∀ p ∈ D, p.1 < p.2 → 0 < r p) ∧
    (∀ t, (t, t) ∈ D → r (t, t) = 0 ∧ partialV D r (t, t) = 1 / 2 ∧ Ω (t, t) = 1 ∧ φ (t, t) = φΓ t) := by
  refine ⟨?_, ?_⟩
  · intro p hp hlt
    exact lt_of_le_of_ne (hdata.1 p hp).1 (fun he => hlt.ne ((hdata.1 p hp).2.mp he.symm))
  · intro t ht
    have hh := hdata.2 (t, t) ht rfl
    exact ⟨(hdata.1 (t, t) ht).2.mpr rfl, hh.1, hh.2.2.2.2.1, hh.2.1⟩

/-- L.46–48 (R1F-U): restricting a single Region I
solution from `regionI c Λ (-U3)` to `regionI c Λ uIn` for `uIn ∈ [-U3, 0)` preserves
all-orders `IsDoubleNullSolution` and `HasCenterData`, and any `C²` centre-data solution on
`regionI c Λ uIn` coincides with that restriction. -/
lemma regionI_restrict_solution {Λ c U3 uIn : ℝ} (hΛ : Λ < 0) (hc₁ : 3 / 4 ≤ c ^ 2)
    (hc₂ : c ^ 2 < 1) (hU3_cut : U3 ≤ Riabc272.bootstrapThreshold Λ (c ^ 2) (r1fK c |Λ|))
    (huIn : uIn ∈ Set.Ico (-U3) 0) {Ω r φ : ℝ × ℝ → ℝ}
    (hs : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionI c Λ (-U3)) Ω r φ)
    (hdata : HasCenterData (regionI c Λ (-U3)) (phiCenterLog c) Ω r φ) :
    regionI c Λ uIn ⊆ regionI c Λ (-U3) ∧
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionI c Λ uIn) Ω r φ) ∧
    HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ ∧
    (∀ p ∈ regionI c Λ uIn, p.1 < p.2 → 0 < r p) ∧
    (∀ Ω' r' φ' : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω' r' φ' →
      HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω' r' φ' →
      EqOn Ω' Ω (regionI c Λ uIn) ∧ EqOn r' r (regionI c Λ uIn) ∧
        EqOn φ' φ (regionI c Λ uIn)) ∧
    (∀ Ω' r' φ' : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω' r' φ' →
      (∀ p ∈ regionI c Λ uIn, p.1 < p.2 → 0 < r' p) →
      (∀ t, (t, t) ∈ regionI c Λ uIn → r' (t, t) = 0 ∧
        partialV (regionI c Λ uIn) r' (t, t) = 1 / 2 ∧ Ω' (t, t) = 1 ∧
        φ' (t, t) = phiCenterLog c t) →
      EqOn Ω' Ω (regionI c Λ uIn) ∧ EqOn r' r (regionI c Λ uIn) ∧
        EqOn φ' φ (regionI c Λ uIn)) := by
  have hd : 0 < c ^ 2 := by linarith only [hc₁]
  have hK : 0 < r1fK c |Λ| := r1fK_pos (abs_pos.mpr hΛ.ne)
  have hsub : regionI c Λ uIn ⊆ regionI c Λ (-U3) := regionI_subset_of_le huIn.1
  have habs : |uIn| ≤ Riabc272.bootstrapThreshold Λ (c ^ 2) (r1fK c |Λ|) := by
    rw [abs_of_neg huIn.2]
    linarith [huIn.1, hU3_cut]
  have hUD : UniqueDiffOn ℝ (regionI c Λ uIn) :=
    regionI_uniqueDiffOn hΛ hc₁ hc₂ huIn.2 habs
  have hsol : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionI c Λ uIn) Ω r φ :=
    fun k hk => Model2.isDoubleNullSolution_mono (hs k hk) hsub hUD
  have hdata' : HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω r φ :=
    hasCenterData_mono (hs 2 le_rfl) hdata hsub hUD
  obtain ⟨hpos0, hcen0⟩ := centerHypotheses_of_hasCenterData hdata
  obtain ⟨hpos', _⟩ := centerHypotheses_of_hasCenterData hdata'
  have huniq_trace : ∀ Ω' r' φ' : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω' r' φ' →
      (∀ p ∈ regionI c Λ uIn, p.1 < p.2 → 0 < r' p) →
      (∀ t, (t, t) ∈ regionI c Λ uIn → r' (t, t) = 0 ∧
        partialV (regionI c Λ uIn) r' (t, t) = 1 / 2 ∧ Ω' (t, t) = 1 ∧
        φ' (t, t) = phiCenterLog c t) →
      EqOn Ω' Ω (regionI c Λ uIn) ∧ EqOn r' r (regionI c Λ uIn) ∧
        EqOn φ' φ (regionI c Λ uIn) := by
    intro Ω' r' φ' hs' hpos'' hcen''
    have hs2 := hs 2 le_rfl
    rw [regionI_eq_regionK_r1fK hd] at hs2 hs' hpos0 hpos'' hcen0 hcen'' ⊢
    have hrest := Riabc272.riaBc_restriction hΛ hc₁ hc₂ hK huIn.2 huIn.1 habs
      hs2 hs' hpos0 hpos'' hcen0 hcen''
    exact ⟨hrest.1.symm, hrest.2.1.symm, hrest.2.2.symm⟩
  refine ⟨hsub, hsol, hdata', hpos', ?_, huniq_trace⟩
  intro Ω' r' φ' hs' hdata''
  obtain ⟨hpos'', hcen''⟩ := centerHypotheses_of_hasCenterData hdata''
  exact huniq_trace Ω' r' φ' hs' hpos'' hcen''

/-- Extract the threshold `U` from an existential statement of the form
`∃ C > 0, ∃ U > 0, P C U`. -/
noncomputable def extractThreshold {P : ℝ → ℝ → Prop}
    (h : ∃ C > 0, ∃ U > 0, P C U) : ℝ :=
  Classical.choose (Classical.choose_spec h).2

/-- Positivity of `extractThreshold h`. -/
lemma extractThreshold_pos {P : ℝ → ℝ → Prop}
    (h : ∃ C > 0, ∃ U > 0, P C U) : 0 < extractThreshold h :=
  (Classical.choose_spec (Classical.choose_spec h).2).1

/-- Extract the threshold `U` from the Region I closure theorem shape
`∃ C > 0, ∃ m > 0, ∃ M > 0, ∃ U > 0, P C m M U`. -/
noncomputable def extractClosureThreshold {P : ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∃ C > 0, ∃ m > 0, ∃ M > 0, ∃ U > 0, P C m M U) : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h).2).2).2

/-- Positivity of `extractClosureThreshold h`. -/
lemma extractClosureThreshold_pos {P : ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∃ C > 0, ∃ m > 0, ∃ M > 0, ∃ U > 0, P C m M U) :
    0 < extractClosureThreshold h :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h).2).2).2).1

/-- Proposition 3.1 threshold on the Region I source domain `Λ < 0`, `c² ∈ [3/4, 1)`,
obtained as the minimum of the landed bootstrap threshold and all landed Region I C⁰–C³ step
thresholds at `(c, Λ)`. (Compare L.42, §2.4.) -/
noncomputable def r1fU_prop31Threshold (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) : ℝ :=
  min (Riabc272.bootstrapThreshold Λ (c ^ 2) (r1fK c |Λ|))
    (min (extractClosureThreshold (Ria279.mainPropositionRegionI_bootstrapClosureI c Λ hΛ hc₁ hc₂))
      (min (extractThreshold (Ria279.mainPropositionRegionI_c1_phiEstimates c Λ hΛ hc₁ hc₂))
        (min (extractThreshold (Ria279.mainPropositionRegionI_c1_lapseAndREstimates c Λ hΛ hc₁ hc₂))
          (min (extractThreshold (Ria279.mainPropositionRegionI_c1_improvedRWeights c Λ hΛ hc₁ hc₂))
            (min (extractThreshold (Ria279.mainPropositionRegionI_c2_phiEstimates c Λ hΛ hc₁ hc₂))
              (min (extractThreshold (Ria279.mainPropositionRegionI_c2_lapseEstimates5 c Λ hΛ hc₁ hc₂))
                (min (extractThreshold (Ria279.mainPropositionRegionI_c3_rBound5 c Λ hΛ hc₁ hc₂))
                  (min (extractThreshold (Ria279.mainPropositionRegionI_c3_phiEstimates6 c Λ hΛ hc₁ hc₂))
                    (extractThreshold (Ria279.mainPropositionRegionI_c3_lapseEstimates5 c Λ hΛ hc₁ hc₂))))))))))

/-- L.42–45 (R1F-U): the shrunk Region I threshold
`U₃(c, |Λ|)` for the fourth-order Region I lemmas on the source domain `Λ < 0`, `c² ∈ [3/4, 1)`. -/
noncomputable def r1fU_U3 (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) : ℝ :=
  r1fShrinkU3 c |Λ| (r1fU_prop31Threshold Λ hΛ c hc₁ hc₂)

/-- L.47 (R1F-U): `U_F(c, |Λ|) := (4/5) U₃(c, |Λ|)` on
the source domain `Λ < 0`, `c² ∈ [3/4, 1)`. -/
noncomputable def r1fU_UF (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ)
    (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) : ℝ :=
  r1fUFOf (r1fU_U3 Λ hΛ c hc₁ hc₂)

/-- Positivity and comparison of `r1fU_prop31Threshold Λ hΛ c hc₁ hc₂` against every landed
Proposition 3.1 threshold. -/
lemma r1fU_prop31Threshold_spec {Λ c : ℝ} (hΛ : Λ < 0) (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) :
    let U0 := r1fU_prop31Threshold Λ hΛ c hc₁ hc₂
    0 < U0 ∧
    U0 ≤ Riabc272.bootstrapThreshold Λ (c ^ 2) (r1fK c |Λ|) ∧
    U0 ≤ extractClosureThreshold (Ria279.mainPropositionRegionI_bootstrapClosureI c Λ hΛ hc₁ hc₂) ∧
    U0 ≤ extractThreshold (Ria279.mainPropositionRegionI_c1_phiEstimates c Λ hΛ hc₁ hc₂) ∧
    U0 ≤ extractThreshold (Ria279.mainPropositionRegionI_c1_lapseAndREstimates c Λ hΛ hc₁ hc₂) ∧
    U0 ≤ extractThreshold (Ria279.mainPropositionRegionI_c1_improvedRWeights c Λ hΛ hc₁ hc₂) ∧
    U0 ≤ extractThreshold (Ria279.mainPropositionRegionI_c2_phiEstimates c Λ hΛ hc₁ hc₂) ∧
    U0 ≤ extractThreshold (Ria279.mainPropositionRegionI_c2_lapseEstimates5 c Λ hΛ hc₁ hc₂) ∧
    U0 ≤ extractThreshold (Ria279.mainPropositionRegionI_c3_rBound5 c Λ hΛ hc₁ hc₂) ∧
    U0 ≤ extractThreshold (Ria279.mainPropositionRegionI_c3_phiEstimates6 c Λ hΛ hc₁ hc₂) ∧
    U0 ≤ extractThreshold (Ria279.mainPropositionRegionI_c3_lapseEstimates5 c Λ hΛ hc₁ hc₂) := by
  have hK : 0 < r1fK c |Λ| := r1fK_pos (abs_pos.mpr hΛ.ne)
  have hbc : 0 < Riabc272.bootstrapThreshold Λ (c ^ 2) (r1fK c |Λ|) :=
    Riabc272.riaBc_threshold_positive hΛ hc₁ hc₂ hK
  intro U0
  dsimp only [U0, r1fU_prop31Threshold]
  refine ⟨?_, min_le_left _ _, ?_⟩
  · refine lt_min hbc (lt_min (extractClosureThreshold_pos _) (lt_min (extractThreshold_pos _)
      (lt_min (extractThreshold_pos _) (lt_min (extractThreshold_pos _)
      (lt_min (extractThreshold_pos _) (lt_min (extractThreshold_pos _)
      (lt_min (extractThreshold_pos _) (lt_min (extractThreshold_pos _)
      (extractThreshold_pos _)))))))))
  · refine ⟨(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))))⟩

/-- `r1fU_U3 Λ hΛ c hc₁ hc₂` satisfies the three R1F-U smallness bounds and is bounded above by
every landed Proposition 3.1 threshold. -/
lemma r1fU_U3_spec {Λ c : ℝ} (hΛ : Λ < 0) (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) :
    let U3 := r1fU_U3 Λ hΛ c hc₁ hc₂
    0 < U3 ∧
    U3 ≤ 1 ∧
    |Λ| * U3 ^ 2 ≤ 1 ∧
    r1fK c |Λ| * (5 / 4 : ℝ) ^ (c ^ 2 + 2) * U3 ^ (c ^ 2 + 1) ≤ 1 / 8 ∧
    U3 ≤ Riabc272.bootstrapThreshold Λ (c ^ 2) (r1fK c |Λ|) ∧
    U3 ≤ extractClosureThreshold (Ria279.mainPropositionRegionI_bootstrapClosureI c Λ hΛ hc₁ hc₂) ∧
    U3 ≤ extractThreshold (Ria279.mainPropositionRegionI_c1_phiEstimates c Λ hΛ hc₁ hc₂) ∧
    U3 ≤ extractThreshold (Ria279.mainPropositionRegionI_c1_lapseAndREstimates c Λ hΛ hc₁ hc₂) ∧
    U3 ≤ extractThreshold (Ria279.mainPropositionRegionI_c1_improvedRWeights c Λ hΛ hc₁ hc₂) ∧
    U3 ≤ extractThreshold (Ria279.mainPropositionRegionI_c2_phiEstimates c Λ hΛ hc₁ hc₂) ∧
    U3 ≤ extractThreshold (Ria279.mainPropositionRegionI_c2_lapseEstimates5 c Λ hΛ hc₁ hc₂) ∧
    U3 ≤ extractThreshold (Ria279.mainPropositionRegionI_c3_rBound5 c Λ hΛ hc₁ hc₂) ∧
    U3 ≤ extractThreshold (Ria279.mainPropositionRegionI_c3_phiEstimates6 c Λ hΛ hc₁ hc₂) ∧
    U3 ≤ extractThreshold (Ria279.mainPropositionRegionI_c3_lapseEstimates5 c Λ hΛ hc₁ hc₂) := by
  have h0 := r1fU_prop31Threshold_spec hΛ hc₁ hc₂
  have hsh := r1fShrinkU3_conditions (c := c) (abs_pos.mpr hΛ.ne) h0.1
  have hle : r1fU_U3 Λ hΛ c hc₁ hc₂ ≤ r1fU_prop31Threshold Λ hΛ c hc₁ hc₂ := hsh.2.1
  exact ⟨hsh.1, hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2,
    hle.trans h0.2.1,
    hle.trans h0.2.2.1,
    hle.trans h0.2.2.2.1,
    hle.trans h0.2.2.2.2.1,
    hle.trans h0.2.2.2.2.2.1,
    hle.trans h0.2.2.2.2.2.2.1,
    hle.trans h0.2.2.2.2.2.2.2.1,
    hle.trans h0.2.2.2.2.2.2.2.2.1,
    hle.trans h0.2.2.2.2.2.2.2.2.2.1,
    hle.trans h0.2.2.2.2.2.2.2.2.2.2⟩

/-- Helper: shrinking a threshold preserves membership in `Set.Ico (-U) 0`. -/
lemma mem_Ico_of_le_threshold {uIn U U' : ℝ} (hU : U ≤ U') (huIn : uIn ∈ Set.Ico (-U) 0) :
    uIn ∈ Set.Ico (-U') 0 :=
  ⟨by linarith [huIn.1, hU], huIn.2⟩

/-- Any `uIn ∈ Set.Ico (-r1fU_UF Λ hΛ c hc₁ hc₂) 0` lies inside `Set.Ico (-U) 0` for every
landed Proposition 3.1 step threshold, and satisfies `|uIn| ≤ r1fU_UF Λ hΛ c hc₁ hc₂` and
`K * |uIn|^(c^2+1) ≤ 1/8`. -/
lemma r1fU_mem_prop31Thresholds {Λ c uIn : ℝ} (hΛ : Λ < 0) (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1)
    (huIn : uIn ∈ Set.Ico (-r1fU_UF Λ hΛ c hc₁ hc₂) 0) :
    uIn ∈ Set.Ico (-r1fU_U3 Λ hΛ c hc₁ hc₂) 0 ∧
    |uIn| ≤ r1fU_UF Λ hΛ c hc₁ hc₂ ∧
    r1fK c |Λ| * |uIn| ^ (c ^ 2 + 1) ≤ 1 / 8 ∧
    |uIn| ≤ Riabc272.bootstrapThreshold Λ (c ^ 2) (r1fK c |Λ|) ∧
    uIn ∈ Set.Ico (-extractClosureThreshold (Ria279.mainPropositionRegionI_bootstrapClosureI c Λ hΛ hc₁ hc₂)) 0 ∧
    uIn ∈ Set.Ico (-extractThreshold (Ria279.mainPropositionRegionI_c1_phiEstimates c Λ hΛ hc₁ hc₂)) 0 ∧
    uIn ∈ Set.Ico (-extractThreshold (Ria279.mainPropositionRegionI_c1_lapseAndREstimates c Λ hΛ hc₁ hc₂)) 0 ∧
    uIn ∈ Set.Ico (-extractThreshold (Ria279.mainPropositionRegionI_c1_improvedRWeights c Λ hΛ hc₁ hc₂)) 0 ∧
    uIn ∈ Set.Ico (-extractThreshold (Ria279.mainPropositionRegionI_c2_phiEstimates c Λ hΛ hc₁ hc₂)) 0 ∧
    uIn ∈ Set.Ico (-extractThreshold (Ria279.mainPropositionRegionI_c2_lapseEstimates5 c Λ hΛ hc₁ hc₂)) 0 ∧
    uIn ∈ Set.Ico (-extractThreshold (Ria279.mainPropositionRegionI_c3_rBound5 c Λ hΛ hc₁ hc₂)) 0 ∧
    uIn ∈ Set.Ico (-extractThreshold (Ria279.mainPropositionRegionI_c3_phiEstimates6 c Λ hΛ hc₁ hc₂)) 0 ∧
    uIn ∈ Set.Ico (-extractThreshold (Ria279.mainPropositionRegionI_c3_lapseEstimates5 c Λ hΛ hc₁ hc₂)) 0 := by
  have hd : 0 < c ^ 2 := by linarith only [hc₁]
  have hsp := r1fU_U3_spec hΛ hc₁ hc₂
  have hco := regionI_smallness_coords hΛ hd hsp.1 hsp.2.1 hsp.2.2.2.1 huIn
  have hu3 : uIn ∈ Set.Ico (-r1fU_U3 Λ hΛ c hc₁ hc₂) 0 := hco.1
  have habs : |uIn| ≤ Riabc272.bootstrapThreshold Λ (c ^ 2) (r1fK c |Λ|) := by
    rw [abs_of_neg hu3.2]
    linarith [hu3.1, hsp.2.2.2.2.1]
  exact ⟨hu3, hco.2.1, hco.2.2.1, habs,
    mem_Ico_of_le_threshold hsp.2.2.2.2.2.1 hu3,
    mem_Ico_of_le_threshold hsp.2.2.2.2.2.2.1 hu3,
    mem_Ico_of_le_threshold hsp.2.2.2.2.2.2.2.1 hu3,
    mem_Ico_of_le_threshold hsp.2.2.2.2.2.2.2.2.1 hu3,
    mem_Ico_of_le_threshold hsp.2.2.2.2.2.2.2.2.2.1 hu3,
    mem_Ico_of_le_threshold hsp.2.2.2.2.2.2.2.2.2.2.1 hu3,
    mem_Ico_of_le_threshold hsp.2.2.2.2.2.2.2.2.2.2.2.1 hu3,
    mem_Ico_of_le_threshold hsp.2.2.2.2.2.2.2.2.2.2.2.2.1 hu3,
    mem_Ico_of_le_threshold hsp.2.2.2.2.2.2.2.2.2.2.2.2.2 hu3⟩

/-- Existence of the single all-orders centre-data solution on `regionI c Λ (-U₃)` when
`0 < U₃ ≤ bootstrapThreshold Λ (c^2) (r1fK c |Λ|)`. -/
lemma regionI_singleSolution {Λ c U3 : ℝ} (hΛ : Λ < 0) (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1)
    (hU3 : 0 < U3) (hU3_cut : U3 ≤ Riabc272.bootstrapThreshold Λ (c ^ 2) (r1fK c |Λ|)) :
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionI c Λ (-U3)) Ω2 r φ) ∧
      HasCenterData (regionI c Λ (-U3)) (phiCenterLog c) Ω2 r φ ∧
      (∀ p ∈ regionI c Λ (-U3), p.1 < p.2 → 0 < r p) ∧
      Tendsto (fun u : ℝ => |φ (u, u)|) (𝓝[<] (0 : ℝ)) atTop := by
  have hd : 0 < c ^ 2 := by linarith only [hc₁]
  have hK : 0 < r1fK c |Λ| := r1fK_pos (abs_pos.mpr hΛ.ne)
  have huIn : -U3 < 0 := neg_lt_zero.mpr hU3
  have hcut : |-U3| ≤ Riabc272.bootstrapThreshold Λ (c ^ 2) (r1fK c |Λ|) := by
    rwa [abs_neg, abs_of_pos hU3]
  obtain ⟨Ω, r, φ, hs, hpos, hcentre, _⟩ :=
    Riabc272.riaBc_exists_unique hΛ hc₁ hc₂ hK huIn hcut
  have hdata := Riabc272.riaBc_global_centerData hΛ hc₁ hc₂ hK huIn hcut hs hpos hcentre
  have hall := Riasm275.riaSm_allOrders hΛ hc₁ hc₂ hK huIn hcut hs hpos hcentre
  have hP1 := Riabc272.riaBc_threshold_p1 hΛ hc₁ hc₂ hK huIn hcut
  have htrace : ∀ t ∈ Set.Ico (-U3) 0, φ (t, t) = phiCenterLog c t := by
    intro t ht
    have htd : (t, t) ∈ Ri211.regionK (c ^ 2) (r1fK c |Λ|) (-U3) :=
      Riasm275.riaSg_diagonal_mem (sq_nonneg c) hK huIn hP1 ht
    exact (hcentre t htd).2.2.2
  have hsing := (Ria279.mainPropositionRegionI_singularAtBGamma hc₁ huIn htrace).2.1
  rw [← regionI_eq_regionK_r1fK hd] at hall hdata hpos
  exact ⟨Ω, r, φ, hall, hdata, hpos, hsing⟩

/-- `R1F-U` with an arbitrary positive Proposition 3.1 threshold `U₀`: shrinking `U₀` yields
`U₃ = r1fShrinkU3 c |Λ| U₀` and `U_F = (4/5) U₃` satisfying the three smallness bounds and
`U₃ ≤ U₀`, `U_F = (4/5) U₃`, and `[-U_F, 0) ⊆ [-U₀, 0)`. -/
lemma r1fU_of_prop31Threshold {Λ c U0 : ℝ} (hΛ : Λ < 0) (hU0 : 0 < U0) :
    let U3 := r1fShrinkU3 c |Λ| U0
    let UF := r1fUFOf U3
    0 < U3 ∧ U3 ≤ U0 ∧ U3 ≤ 1 ∧ |Λ| * U3 ^ 2 ≤ 1 ∧
    r1fK c |Λ| * (5 / 4 : ℝ) ^ (c ^ 2 + 2) * U3 ^ (c ^ 2 + 1) ≤ 1 / 8 ∧
    0 < UF ∧ UF = (4 / 5 : ℝ) * U3 ∧ Set.Ico (-UF) 0 ⊆ Set.Ico (-U0) 0 := by
  have hsh := r1fShrinkU3_conditions (c := c) (abs_pos.mpr hΛ.ne) hU0
  have hUF := r1fUFOf_props hsh.1 hsh.2.2.1
  refine ⟨hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2, hUF.1, rfl, ?_⟩
  intro u hu
  exact ⟨by linarith [hu.1, hUF.2.1, hsh.2.1], hu.2⟩

/-- Graph node `R1F-U`:
for `c² ∈ [3/4, 1)` and `Λ < 0`, the thresholds `U₃ = r1fU_U3 Λ hΛ c hc₁ hc₂` and
`U_F = r1fU_UF Λ hΛ c hc₁ hc₂` depend only on `c` and `|Λ|`, satisfy `U₃ ≤ 1`, `|Λ| U₃² ≤ 1`,
`K (5/4)^{c²+2} U₃^{c²+1} ≤ 1/8` and `U_F = (4/5) U₃`, and there is a single all-orders
centre-data solution `(Ω2, r, φ)` on `regionI c Λ (-U₃)` whose restrictions to `regionI c Λ uIn`
for all `uIn ∈ [-U_F, 0)` remain all-orders centre-data solutions and are the unique `C²`
centre-data solutions there. -/
theorem r1fU (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ) (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) :
    let U₃ := r1fU_U3 Λ hΛ c hc₁ hc₂
    let U_F := r1fU_UF Λ hΛ c hc₁ hc₂
    let K := r1fK c |Λ|
    0 < U₃ ∧
    U₃ ≤ 1 ∧
    |Λ| * U₃ ^ 2 ≤ 1 ∧
    K * (5 / 4 : ℝ) ^ (c ^ 2 + 2) * U₃ ^ (c ^ 2 + 1) ≤ 1 / 8 ∧
    0 < U_F ∧
    U_F = (4 / 5 : ℝ) * U₃ ∧
    U₃ ≤ Riabc272.bootstrapThreshold Λ (c ^ 2) K ∧
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionI c Λ (-U₃)) Ω2 r φ) ∧
      HasCenterData (regionI c Λ (-U₃)) (phiCenterLog c) Ω2 r φ ∧
      (∀ p ∈ regionI c Λ (-U₃), p.1 < p.2 → 0 < r p) ∧
      Tendsto (fun u : ℝ => |φ (u, u)|) (𝓝[<] (0 : ℝ)) atTop ∧
      ∀ uIn ∈ Set.Ico (-U_F) 0,
        regionI c Λ uIn ⊆ regionI c Λ (-U₃) ∧
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionI c Λ uIn) Ω2 r φ) ∧
        HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω2 r φ ∧
        (∀ p ∈ regionI c Λ uIn, p.1 < p.2 → 0 < r p) ∧
        (∀ Ω' r' φ' : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω' r' φ' →
          HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω' r' φ' →
          EqOn Ω' Ω2 (regionI c Λ uIn) ∧ EqOn r' r (regionI c Λ uIn) ∧
            EqOn φ' φ (regionI c Λ uIn)) := by
  intro U₃ U_F K
  have hsp := r1fU_U3_spec hΛ hc₁ hc₂
  have hUF := r1fUFOf_props hsp.1 hsp.2.1
  have hU3_cut : U₃ ≤ Riabc272.bootstrapThreshold Λ (c ^ 2) K := hsp.2.2.2.2.1
  obtain ⟨Ω2, r, φ, hs, hdata, hpos, hsing⟩ :=
    regionI_singleSolution hΛ hc₁ hc₂ hsp.1 hU3_cut
  refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hUF.1, rfl, hU3_cut,
    Ω2, r, φ, hs, hdata, hpos, hsing, ?_⟩
  intro uIn huIn
  change uIn ∈ Set.Ico (-r1fUFOf U₃) 0 at huIn
  have hu3 : uIn ∈ Set.Ico (-U₃) 0 := ⟨by linarith [huIn.1, hUF.2.1], huIn.2⟩
  have hrest := regionI_restrict_solution hΛ hc₁ hc₂ hU3_cut hu3 hs hdata
  exact ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1⟩

end CriticalCollapse.R1fu287
