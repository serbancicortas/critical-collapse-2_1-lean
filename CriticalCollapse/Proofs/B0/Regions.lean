module

public import Mathlib
public import CriticalCollapse.Proofs.Elem.B0Par

@[expose] public section

/-!
# B0-REGIONS: the region decomposition of the λ = 0 branch

Graph node B0-REGIONS. The paper's
regions (BRANCH-ZERO §2.2, L.84–L.91) in the centre-normalized chart `(u,v)`, the chart
`V = -|v|^{1/(2n)}` (L.8) and the domain `P_{V₀}` (L.27), all carried as subsets of `ℝ × ℝ`.
No frozen `CriticalCollapse.Model.*` carrier exists for these regions, so they are defined here.
-/

namespace CriticalCollapse
namespace B0

open Set Elem

/-- (paper charts): the chart `V = -|v|^{1/(2n)}`, used for `v < 0`. -/
noncomputable def b0Vchart (n : ℕ) (v : ℝ) : ℝ := -(|v| ^ (1 / (2 * (n : ℝ))))

/-- The inverse of the chart `b0Vchart` on `V < 0 v = -|V|^{2n}`. -/
noncomputable def b0vOfV (n : ℕ) (V : ℝ) : ℝ := -(|V| ^ (2 * (n : ℝ)))

/--: `V_𝒞(u) := -|v_𝒞(u)|^{1/(2n)}`. -/
noncomputable def b0VC (n : ℕ) (Λ u : ℝ) : ℝ := b0Vchart n (b0vC n Λ u)

/--: `V_Γ(u) := -|u|^{1/(2n)}`. -/
noncomputable def b0VGamma (n : ℕ) (u : ℝ) : ℝ := b0Vchart n u

/-- (arXiv v1 L.969–973): `ℛ^I := {u_in ≤ u < 0, u ≤ v ≤ v_𝒞(u)}`, in `(u,v)`. -/
noncomputable def regionI (n : ℕ) (Λ uIn : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 < 0 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b0vC n Λ p.1}

/-- (arXiv v1 L.1279–1282): `ℛ^II := {u_in ≤ u < 0, v_𝒞(u) ≤ v < 0}`,
in `(u,v)`. -/
noncomputable def regionII (n : ℕ) (Λ uIn : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 < 0 ∧ b0vC n Λ p.1 ≤ p.2 ∧ p.2 < 0}

/-- (arXiv v1 L.1283–1287): the curve `𝒞 = {v = v_𝒞(u)}`, `u_in ≤ u < 0`,
in `(u,v)`. -/
noncomputable def curveC (n : ℕ) (Λ uIn : ℝ) : Set (ℝ × ℝ) :=
  {p | uIn ≤ p.1 ∧ p.1 < 0 ∧ p.2 = b0vC n Λ p.1}

/--: `𝒟 := {u_in ≤ u ≤ v < 0}`, in `(u,v)`. -/
def b0D (uIn : ℝ) : Set (ℝ × ℝ) := {p | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}

/-- (arXiv v1 L.1905): `ℛ_Ext := {u_in ≤ u < 0, 0 ≤ V ≤ V₀}`, in `(u,V)`. -/
def regionExt (uIn V0 : ℝ) : Set (ℝ × ℝ) := {q | uIn ≤ q.1 ∧ q.1 < 0 ∧ 0 ≤ q.2 ∧ q.2 ≤ V0}

/-- (arXiv v1 L.1289–1291): `C₀⁻ = {(u,0) : u_in ≤ u < 0}`, in `(u,V)`. -/
def coneC0minus (uIn : ℝ) : Set (ℝ × ℝ) := {q | uIn ≤ q.1 ∧ q.1 < 0 ∧ q.2 = 0}

/--: `P_{V₀} := {u_in ≤ u < 0, V_Γ(u) ≤ V ≤ V₀}`, in `(u,V)`. -/
noncomputable def b0P (n : ℕ) (uIn V0 : ℝ) : Set (ℝ × ℝ) :=
  {q | uIn ≤ q.1 ∧ q.1 < 0 ∧ b0VGamma n q.1 ≤ q.2 ∧ q.2 ≤ V0}

/-- The change of chart `(u,v) ↦ (u,V)`, `V = -|v|^{1/(2n)}`. -/
noncomputable def toUV (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, b0Vchart n p.2)

/-! ### The chart `v ↦ V` -/

lemma chartExp_pos {n : ℕ} (hn : 1 ≤ n) : 0 < 1 / (2 * (n : ℝ)) := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply div_pos one_pos; linarith

lemma b0Vchart_neg {n : ℕ} {v : ℝ} (hv : v < 0) : b0Vchart n v < 0 := by
  have := Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) (1 / (2 * (n : ℝ)))
  unfold b0Vchart; linarith

lemma b0Vchart_lt_iff {n : ℕ} (hn : 1 ≤ n) {v v' : ℝ} (hv : v < 0) (hv' : v' < 0) :
    b0Vchart n v < b0Vchart n v' ↔ v < v' := by
  unfold b0Vchart
  rw [abs_of_neg hv, abs_of_neg hv', neg_lt_neg_iff,
    Real.rpow_lt_rpow_iff (by linarith) (by linarith) (chartExp_pos hn)]
  constructor <;> intro h <;> linarith

lemma b0Vchart_le_iff {n : ℕ} (hn : 1 ≤ n) {v v' : ℝ} (hv : v < 0) (hv' : v' < 0) :
    b0Vchart n v ≤ b0Vchart n v' ↔ v ≤ v' := by
  unfold b0Vchart
  rw [abs_of_neg hv, abs_of_neg hv', neg_le_neg_iff,
    Real.rpow_le_rpow_iff (by linarith) (by linarith) (chartExp_pos hn)]
  constructor <;> intro h <;> linarith

lemma b0vOfV_neg {n : ℕ} {V : ℝ} (hV : V < 0) : b0vOfV n V < 0 := by
  have := Real.rpow_pos_of_pos (abs_pos.mpr hV.ne) (2 * (n : ℝ))
  unfold b0vOfV; linarith

lemma b0Vchart_b0vOfV {n : ℕ} (hn : 1 ≤ n) {V : ℝ} (hV : V < 0) :
    b0Vchart n (b0vOfV n V) = V := by
  have hn' : (2 * (n : ℝ)) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  unfold b0Vchart b0vOfV
  rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg V) _), one_div,
    Real.rpow_rpow_inv (abs_nonneg V) hn', abs_of_neg hV, neg_neg]

/-- `v_𝒞(u) < 0` for `u < 0` and `Λ < 0`. -/
lemma b0vC_neg (n : ℕ) {Λ : ℝ} (hΛ : Λ < 0) {u : ℝ} (hu : u < 0) : b0vC n Λ u < 0 := by
  have hK := b0K_pos n hΛ
  have hx := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) (b0c n ^ 2 + 2)
  unfold b0vC
  have := mul_pos hK hx
  linarith [neg_mul (b0K n Λ) (|u| ^ (b0c n ^ 2 + 2))]

/-- The image of `𝒟` in the chart `(u,V)`. -/
lemma toUV_image_b0D {n : ℕ} (hn : 1 ≤ n) (uIn : ℝ) :
    toUV n '' b0D uIn = {q | uIn ≤ q.1 ∧ q.1 < 0 ∧ b0VGamma n q.1 ≤ q.2 ∧ q.2 < 0} := by
  ext q
  constructor
  · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
    have hp1 : p.1 < 0 := lt_of_le_of_lt h2 h3
    refine ⟨h1, hp1, ?_, b0Vchart_neg (n := n) h3⟩
    exact (b0Vchart_le_iff hn hp1 h3).2 h2
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(q.1, b0vOfV n q.2), ⟨h1, ?_, b0vOfV_neg h4⟩, ?_⟩
    · have : b0Vchart n q.1 ≤ b0Vchart n (b0vOfV n q.2) := by
        rw [b0Vchart_b0vOfV hn h4]; exact h3
      exact (b0Vchart_le_iff hn h2 (b0vOfV_neg h4)).1 this
    · simp [toUV, b0Vchart_b0vOfV hn h4]

/-! ### B0-REGIONS -/

section Regions

variable {n : ℕ} {Λ uIn : ℝ}

/-- B0-REGIONS, first clause: `ℛ^I ∪ ℛ^II = 𝒟 = {u_in ≤ u ≤ v < 0}` under (P1). -/
theorem regionI_union_regionII (hΛ : Λ < 0)
    (hP1 : ∀ u ∈ Ico uIn 0, b0vC n Λ u > u) :
    regionI n Λ uIn ∪ regionII n Λ uIn = b0D uIn := by
  ext p
  constructor
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h1, h3, lt_of_le_of_lt h4 (b0vC_neg n hΛ h2)⟩
    · exact ⟨h1, (lt_of_lt_of_le (hP1 p.1 ⟨h1, h2⟩) h3).le, h4⟩
  · rintro ⟨h1, h2, h3⟩
    have hp1 : p.1 < 0 := lt_of_le_of_lt h2 h3
    rcases le_total p.2 (b0vC n Λ p.1) with h | h
    · exact Or.inl ⟨h1, hp1, h2, h⟩
    · exact Or.inr ⟨h1, hp1, h, h3⟩

/-- B0-REGIONS: `ℛ^I` and `ℛ^II` meet exactly along the curve `𝒞` under (P1). -/
theorem regionI_inter_regionII (hΛ : Λ < 0)
    (hP1 : ∀ u ∈ Ico uIn 0, b0vC n Λ u > u) :
    regionI n Λ uIn ∩ regionII n Λ uIn = curveC n Λ uIn := by
  ext p
  constructor
  · rintro ⟨⟨h1, h2, _, h4⟩, ⟨_, _, h5, _⟩⟩
    exact ⟨h1, h2, le_antisymm h4 h5⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2, ?_, h3.le⟩, ⟨h1, h2, h3.ge, ?_⟩⟩
    · rw [h3]; exact (hP1 p.1 ⟨h1, h2⟩).le
    · rw [h3]; exact b0vC_neg n hΛ h2

/-- `V_𝒞` is strictly increasing in `u` on `u < 0`. -/
theorem b0VC_strictMonoOn (hn : 1 ≤ n) (hΛ : Λ < 0) : StrictMonoOn (b0VC n Λ) (Iio 0) := by
  intro u hu u' hu' huu'
  have hu0 : u < 0 := hu
  have hu0' : u' < 0 := hu'
  unfold b0VC
  rw [b0Vchart_lt_iff hn (b0vC_neg n hΛ hu0) (b0vC_neg n hΛ hu0')]
  have hK := b0K_pos n hΛ
  have habs : |u'| < |u| := by rw [abs_of_neg hu0, abs_of_neg hu0']; linarith
  have he : 0 < b0c n ^ 2 + 2 := by positivity
  have hpow := Real.rpow_lt_rpow (abs_nonneg u') habs he
  have := mul_lt_mul_of_pos_left hpow hK
  unfold b0vC
  linarith [neg_mul (b0K n Λ) (|u| ^ (b0c n ^ 2 + 2)),
    neg_mul (b0K n Λ) (|u'| ^ (b0c n ^ 2 + 2))]

/-- B0-REGIONS, product neighbourhoods: for `u₁ < 0` and `V₁ ∈ (V_𝒞(u₁), 0)`,
`[u_in, u₁] × [V₁, 0)` lies in `ℛ^II` (in the chart `(u,V)`). -/
theorem product_subset_regionII (hn : 1 ≤ n) (hΛ : Λ < 0) {u1 V1 : ℝ} (hu1 : u1 < 0)
    (hV1 : V1 ∈ Ioo (b0VC n Λ u1) 0) :
    Icc uIn u1 ×ˢ Ico V1 0 ⊆ toUV n '' regionII n Λ uIn := by
  rintro ⟨u, V⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  have hu : u < 0 := lt_of_le_of_lt h2 hu1
  refine ⟨(u, b0vOfV n V), ⟨h1, hu, ?_, b0vOfV_neg h4⟩, ?_⟩
  · have hmono : b0VC n Λ u ≤ b0VC n Λ u1 :=
      (b0VC_strictMonoOn hn hΛ).monotoneOn hu hu1 h2
    have : b0Vchart n (b0vC n Λ u) ≤ b0Vchart n (b0vOfV n V) := by
      rw [b0Vchart_b0vOfV hn h4]
      have := hV1.1
      unfold b0VC at hmono this
      linarith
    exact (b0Vchart_le_iff hn (b0vC_neg n hΛ hu) (b0vOfV_neg h4)).1 this
  · simp [toUV, b0Vchart_b0vOfV hn h4]

/-- B0-REGIONS: `ℛ^I ∪ ℛ^II ∪ ℛ_Ext = P_{V₀}` in the chart `(u,V)`. -/
theorem regions_union_eq_P (hn : 1 ≤ n) (hΛ : Λ < 0)
    (hP1 : ∀ u ∈ Ico uIn 0, b0vC n Λ u > u) {V0 : ℝ} (hV0 : 0 < V0) :
    toUV n '' (regionI n Λ uIn ∪ regionII n Λ uIn) ∪ regionExt uIn V0 = b0P n uIn V0 := by
  rw [regionI_union_regionII hΛ hP1, toUV_image_b0D hn]
  ext q
  constructor
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h1, h2, h3, by linarith⟩
    · have hG : b0VGamma n q.1 = b0Vchart n q.1 := rfl
      exact ⟨h1, h2, by linarith [b0Vchart_neg (n := n) h2], h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rcases lt_or_ge q.2 0 with h | h
    · exact Or.inl ⟨h1, h2, h3, h⟩
    · exact Or.inr ⟨h1, h2, h, h4⟩

/-- B0-REGIONS: `𝒟` (in `(u,V)`) and `ℛ_Ext` are disjoint. -/
theorem disjoint_D_regionExt (hn : 1 ≤ n) (V0 : ℝ) :
    Disjoint (toUV n '' b0D uIn) (regionExt uIn V0) := by
  rw [toUV_image_b0D hn, Set.disjoint_left]
  rintro q ⟨_, _, _, h⟩ ⟨_, _, h', _⟩
  linarith

/-- B0-REGIONS: the closure of `𝒟` (in `(u,V)`) meets `ℛ_Ext` exactly along `C₀⁻`. -/
theorem closure_D_inter_regionExt (hn : 1 ≤ n) {V0 : ℝ} (hV0 : 0 < V0) :
    closure (toUV n '' b0D uIn) ∩ regionExt uIn V0 = coneC0minus uIn := by
  rw [toUV_image_b0D hn]
  set S : Set (ℝ × ℝ) := {q | uIn ≤ q.1 ∧ q.1 < 0 ∧ b0VGamma n q.1 ≤ q.2 ∧ q.2 < 0} with hS
  ext q
  constructor
  · rintro ⟨hcl, h1, h2, h3, _⟩
    have hsub : S ⊆ {q : ℝ × ℝ | q.2 ≤ 0} := fun q hq => hq.2.2.2.le
    have hle : q.2 ≤ 0 :=
      closure_minimal hsub (isClosed_le continuous_snd continuous_const) hcl
    exact ⟨h1, h2, le_antisymm hle h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h1, h2, h3.ge, by rw [h3]; exact hV0.le⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    set a : ℝ := |q.1| ^ (1 / (2 * (n : ℝ))) with ha
    have ha0 : 0 < a := Real.rpow_pos_of_pos (abs_pos.mpr h2.ne) _
    set t : ℝ := min (ε / 2) a with ht
    have ht0 : 0 < t := lt_min (by linarith) ha0
    refine ⟨(q.1, -t), ⟨h1, h2, ?_, by linarith⟩, ?_⟩
    · show -(|q.1| ^ (1 / (2 * (n : ℝ)))) ≤ -t
      have : t ≤ a := min_le_right _ _
      linarith
    · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, h3]
      have : t ≤ ε / 2 := min_le_left _ _
      simp only [sub_self, abs_zero, zero_sub, neg_neg, abs_of_pos ht0]
      rw [max_lt_iff]
      constructor <;> linarith

end Regions

/-- Graph node B0-REGIONS: for `n ≥ 4`, `Λ < 0`,
`u_in < 0` satisfying (P1) (`|u_in| < K^{-1/(c²+1)}`) and `V₀ > 0`:
`𝒟 := ℛ^I ∪ ℛ^II = {u_in ≤ u ≤ v < 0}`; `ℛ^I ∪ ℛ^II ∪ ℛ_Ext = P_{V₀}` in `(u,V)`; the pieces
meet only along `𝒞` (`ℛ^I ∩ ℛ^II = 𝒞`) and `C₀⁻` (`𝒟 ∩ ℛ_Ext = ∅`,
`closure 𝒟 ∩ ℛ_Ext = C₀⁻` in `(u,V)`); `V_𝒞` is increasing, and
`[u_in, u₁] × [V₁, 0) ⊆ ℛ^II` for `u₁ < 0`, `V₁ ∈ (V_𝒞(u₁), 0)`. -/
theorem b0Regions (n : ℕ) (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) {uIn : ℝ} (huIn : uIn < 0)
    (hP1 : |uIn| < b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1)))) {V0 : ℝ} (hV0 : 0 < V0) :
    regionI n Λ uIn ∪ regionII n Λ uIn = b0D uIn ∧
      toUV n '' (regionI n Λ uIn ∪ regionII n Λ uIn) ∪ regionExt uIn V0 = b0P n uIn V0 ∧
      regionI n Λ uIn ∩ regionII n Λ uIn = curveC n Λ uIn ∧
      Disjoint (toUV n '' b0D uIn) (regionExt uIn V0) ∧
      closure (toUV n '' b0D uIn) ∩ regionExt uIn V0 = coneC0minus uIn ∧
      StrictMonoOn (b0VC n Λ) (Iio 0) ∧
      ∀ u1 : ℝ, u1 < 0 → ∀ V1 ∈ Ioo (b0VC n Λ u1) 0,
        Icc uIn u1 ×ˢ Ico V1 0 ⊆ toUV n '' regionII n Λ uIn := by
  have hn1 : 1 ≤ n := by omega
  have hP1' : ∀ u ∈ Ico uIn 0, b0vC n Λ u > u := (b0Par_P1 n hn hΛ huIn).2 hP1
  exact ⟨regionI_union_regionII hΛ hP1', regions_union_eq_P hn1 hΛ hP1' hV0,
    regionI_inter_regionII hΛ hP1', disjoint_D_regionExt hn1 V0,
    closure_D_inter_regionExt hn1 hV0, b0VC_strictMonoOn hn1 hΛ,
    fun _ hu1 _ hV1 => product_subset_regionII hn1 hΛ hu1 hV1⟩

end B0
end CriticalCollapse
