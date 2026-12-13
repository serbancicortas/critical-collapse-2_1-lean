module

public import CriticalCollapse.Proofs.Abel.SidewaysS
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# GT-CT-S2: `t`-commutation `∂_t S[g] = S[∂_τ g]` on the sideways triangle `Δ_J`

Source: L.88 (`Δ_J`), L.193–198 (`S`), L.224–226 (S2).
The data `g, ∂_τ g` live on the closed triangle `Δ_J` (derivatives within `Δ_J`); internally
they are extended to the plane (bounded, `C¹` in `τ`) without changing `S[g]` on `Δ_J`, and
`hasDerivAt_sideS_global` (dominated convergence) is applied.
-/

@[expose] public section

namespace CriticalCollapse.Abel

open Real Set MeasureTheory intervalIntegral Filter Topology

/-- The sideways triangle `Δ_J = {(ρ,t) : 0 ≤ ρ ≤ δ/2, t₀+ρ ≤ t ≤ t₀+δ−ρ}` for
`J = [t₀, t₀+δ]`. -/
def sideTriangle (t₀ δ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ δ / 2 ∧ t₀ + p.1 ≤ p.2 ∧ p.2 ≤ t₀ + δ - p.1}

/-- Linear-in-`arctan` continuation of `G` outside `[a,b]`. -/
noncomputable def arctanExt (G G' : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  G (max a (min x b)) + G' (max a (min x b)) * arctan (x - max a (min x b))

lemma hasDerivAt_lin (G G' : ℝ → ℝ) (c x : ℝ) :
    HasDerivAt (fun x => G c + G' c * arctan (x - c)) (G' c * (1 / (1 + (x - c) ^ 2))) x := by
  have := (((hasDerivAt_arctan (x - c)).comp x ((hasDerivAt_id x).sub_const c)).const_mul
    (G' c)).const_add (G c)
  refine this.congr_deriv ?_
  simp

lemma hasDerivAt_arctanExt {G G' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hG : ∀ τ ∈ Icc a b, HasDerivWithinAt G (G' τ) (Icc a b) τ) (τ : ℝ) :
    HasDerivAt (arctanExt G G' a b)
      (G' (max a (min τ b)) * (1 / (1 + (τ - max a (min τ b)) ^ 2))) τ := by
  have hleft : ∀ x ≤ a, max a (min x b) = a := fun x hx => by
    rw [min_eq_left (hx.trans hab), max_eq_left hx]
  have hright : ∀ x, b ≤ x → max a (min x b) = b := fun x hx => by
    rw [min_eq_right hx, max_eq_right hab]
  have hmid : ∀ x ∈ Icc a b, max a (min x b) = x := fun x hx => by
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hEa : ∀ x ≤ a, arctanExt G G' a b x = G a + G' a * arctan (x - a) := fun x hx => by
    simp only [arctanExt, hleft x hx]
  have hEb : ∀ x, b ≤ x → arctanExt G G' a b x = G b + G' b * arctan (x - b) := fun x hx => by
    simp only [arctanExt, hright x hx]
  have hEm : ∀ x ∈ Icc a b, arctanExt G G' a b x = G x := fun x hx => by
    simp only [arctanExt, hmid x hx, sub_self, arctan_zero, mul_zero, add_zero]
  rcases lt_or_ge τ a with hτa | hτa
  · rw [hleft τ hτa.le]
    exact (hasDerivAt_lin G G' a τ).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hτa) fun x hx => hEa x (le_of_lt hx))
  rcases lt_or_ge b τ with hbτ | hbτ
  · rw [hright τ hbτ.le]
    exact (hasDerivAt_lin G G' b τ).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hbτ) fun x hx => hEb x (le_of_lt hx))
  have hτm : τ ∈ Icc a b := ⟨hτa, hbτ⟩
  rw [hmid τ hτm, sub_self]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one, mul_one]
  rcases hab.lt_or_eq with hab' | hab'
  swap
  · -- degenerate interval: the extension is the linear-in-arctan function everywhere
    subst hab'
    have hτ : τ = a := le_antisymm hbτ hτa
    subst hτ
    have := hasDerivAt_lin G G' τ τ
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      div_one, mul_one] at this
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun x => by
      simp only [arctanExt]
      rcases le_total x τ with hx | hx
      · rw [hleft x hx]
      · rw [hright x hx])
  -- `G`-side derivative within `Icc a b`
  have hGτ := hG τ hτm
  rcases hτa.lt_or_eq with hτa' | hτa'
  · rcases hbτ.lt_or_eq with hbτ' | hbτ'
    · exact (hGτ.hasDerivAt (Icc_mem_nhds hτa' hbτ')).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds hτa' hbτ') fun x hx => hEm x ⟨hx.1.le, hx.2.le⟩)
    · -- τ = b
      rw [hbτ'] at hGτ hτm ⊢
      have h1 : HasDerivWithinAt (arctanExt G G' a b) (G' b) (Iic b) b :=
        (hGτ.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hab')).congr_of_eventuallyEq
          (eventually_of_mem (Icc_mem_nhdsLE hab') fun x hx => hEm x hx) (hEm b hτm)
      have h2 : HasDerivWithinAt (arctanExt G G' a b) (G' b) (Ici b) b := by
        have := (hasDerivAt_lin G G' b b).hasDerivWithinAt (s := Ici b)
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          div_one, mul_one] at this
        exact this.congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun x (hx : b ≤ x) => hEb x hx) (hEb b le_rfl)
      have := h1.union h2
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · -- τ = a
    rw [← hτa'] at hGτ hτm ⊢
    have h1 : HasDerivWithinAt (arctanExt G G' a b) (G' a) (Ici a) a :=
      (hGτ.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab')).congr_of_eventuallyEq
        (eventually_of_mem (Icc_mem_nhdsGE hab') fun x hx => hEm x hx) (hEm a hτm)
    have h2 : HasDerivWithinAt (arctanExt G G' a b) (G' a) (Iic a) a := by
      have := (hasDerivAt_lin G G' a a).hasDerivWithinAt (s := Iic a)
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        div_one, mul_one] at this
      exact this.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun x (hx : x ≤ a) => hEa x hx) (hEa a le_rfl)
    have := h2.union h1
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this


lemma sideTriangle_cone {t₀ δ ρ t σ s : ℝ} (hp : (ρ, t) ∈ sideTriangle t₀ δ) (hσ : σ ∈ Icc 0 ρ)
    (hs : |s| ≤ ρ - σ) : (σ, t - s) ∈ sideTriangle t₀ δ := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  refine ⟨hσ.1, by linarith [hσ.2], ?_, ?_⟩ <;> simp only <;> linarith

/-- `S[f]` on `Δ_J` only sees the values of `f` on `Δ_J` (`Π(ρ,t) ⊂ Δ_J`, L.89). -/
lemma sideS_congr {t₀ δ : ℝ} {f₁ f₂ : ℝ × ℝ → ℝ} (h : EqOn f₁ f₂ (sideTriangle t₀ δ))
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) : sideS f₁ p = sideS f₂ p := by
  obtain ⟨ρ, t⟩ := p
  have hρ : 0 ≤ ρ := hp.1
  refine intervalIntegral.integral_congr (fun σ hσ => ?_)
  rw [uIcc_of_le hρ] at hσ
  simp only
  congr 1
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  rw [uIcc_of_le (by linarith [hσ.2])] at hs
  rw [h (sideTriangle_cone hp hσ (abs_le.2 ⟨hs.1, hs.2⟩))]

lemma isCompact_sideTriangle (t₀ δ : ℝ) : IsCompact (sideTriangle t₀ δ) := by
  have he : sideTriangle t₀ δ = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p | p.1 ≤ δ / 2} ∩
      {p | t₀ + p.1 ≤ p.2} ∩ {p | p.2 ≤ t₀ + δ - p.1} := by
    ext p; simp [sideTriangle, and_assoc]
  have hcl : IsClosed (sideTriangle t₀ δ) := by
    rw [he]
    exact (((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter
      (isClosed_le (continuous_const.add continuous_fst) continuous_snd)).inter
      (isClosed_le continuous_snd (continuous_const.sub continuous_fst))
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := δ / 2)).prod
    (isCompact_Icc (a := t₀) (b := t₀ + δ))).of_isClosed_subset hcl
    (fun p hp => ?_)
  obtain ⟨h1, h2, h3, h4⟩ := hp
  exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩

lemma abs_arctan_le (x : ℝ) : |arctan x| ≤ π / 2 :=
  abs_le.2 ⟨(neg_pi_div_two_lt_arctan x).le, (arctan_lt_pi_div_two x).le⟩

/-- Graph node GT-CT-S2: if `g ∈ C⁰(Δ_J)` has a `τ`-derivative
`∂_τ g ∈ C⁰(Δ_J)` (taken within `Δ_J`), then `∂_t S[g] = S[∂_τ g]` on `Δ_J` (the `t`-derivative
taken within `Δ_J`, i.e. one-sided on the lateral edges). -/
theorem gtCtS2_tCommutation {t₀ δ : ℝ} {g g' : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (sideTriangle t₀ δ)) (hg' : ContinuousOn g' (sideTriangle t₀ δ))
    (hgτ : ∀ p ∈ sideTriangle t₀ δ, HasDerivWithinAt (fun τ => g (p.1, τ)) (g' p)
      {τ | (p.1, τ) ∈ sideTriangle t₀ δ} p.2) :
    ∀ p ∈ sideTriangle t₀ δ, HasDerivWithinAt (fun t => sideS g (p.1, t)) (sideS g' p)
      {t | (p.1, t) ∈ sideTriangle t₀ δ} p.2 := by
  intro p hp
  have hδ : 0 ≤ δ := by linarith [hp.1, hp.2.1]
  set T := sideTriangle t₀ δ with hT
  set c : ℝ → ℝ := fun σ => max 0 (min σ (δ / 2)) with hcdef
  have hc : ∀ σ, 0 ≤ c σ ∧ c σ ≤ δ / 2 := fun σ =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcσ : ∀ σ, 0 ≤ σ → σ ≤ δ / 2 → c σ = σ := fun σ h0 h1 => by
    simp only [hcdef, min_eq_left h1, max_eq_right h0]
  set A : ℝ → ℝ := fun σ => t₀ + c σ with hA
  set B : ℝ → ℝ := fun σ => t₀ + δ - c σ with hB
  have hAB : ∀ σ, A σ ≤ B σ := fun σ => by simp only [hA, hB]; linarith [(hc σ).2]
  set pr : ℝ × ℝ → ℝ := fun q => max (A q.1) (min q.2 (B q.1)) with hpr
  set Q : ℝ × ℝ → ℝ × ℝ := fun q => (c q.1, pr q) with hQdef
  have hQ : ∀ q, Q q ∈ T := fun q => by
    refine ⟨(hc q.1).1, (hc q.1).2, le_max_left _ _, ?_⟩
    exact max_le (hAB q.1) (min_le_right _ _)
  have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hprc : Continuous pr :=
    (continuous_const.add (hcc.comp continuous_fst)).max
      (continuous_snd.min (continuous_const.sub (hcc.comp continuous_fst)))
  have hQc : Continuous Q := (hcc.comp continuous_fst).prodMk hprc
  have hslice : ∀ σ, {τ | (c σ, τ) ∈ T} = Icc (A σ) (B σ) := fun σ => by
    ext τ
    simp only [hT, sideTriangle, mem_ofPred_eq, mem_Icc, hA, hB]
    exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨(hc σ).1, (hc σ).2, h.1, h.2⟩⟩
  -- the extension
  set gh : ℝ × ℝ → ℝ := fun q =>
    arctanExt (fun τ => g (c q.1, τ)) (fun τ => g' (c q.1, τ)) (A q.1) (B q.1) q.2 with hgh
  set gh' : ℝ × ℝ → ℝ := fun q => g' (Q q) * (1 / (1 + (q.2 - pr q) ^ 2)) with hgh'
  have hgQ : Continuous (g ∘ Q) := hg.comp_continuous hQc hQ
  have hg'Q : Continuous (g' ∘ Q) := hg'.comp_continuous hQc hQ
  have hghe : gh = fun q => (g ∘ Q) q + (g' ∘ Q) q * arctan (q.2 - pr q) := rfl
  have hghc : Continuous gh := by
    rw [hghe]
    exact hgQ.add (hg'Q.mul (continuous_arctan.comp (continuous_snd.sub hprc)))
  have hgh'c : Continuous gh' :=
    hg'Q.mul (continuous_const.div (continuous_const.add
      ((continuous_snd.sub hprc).pow 2)) fun q => by positivity)
  obtain ⟨Mg, hMg⟩ := (isCompact_sideTriangle t₀ δ).exists_bound_of_continuousOn hg
  obtain ⟨Mg', hMg'⟩ := (isCompact_sideTriangle t₀ δ).exists_bound_of_continuousOn hg'
  have hbound : ∀ q, |gh q| ≤ Mg + Mg' * (π / 2) := by
    intro q
    rw [hghe]
    simp only [Function.comp_apply]
    have h1 := hMg (Q q) (hQ q)
    have h2 := hMg' (Q q) (hQ q)
    rw [Real.norm_eq_abs] at h1 h2
    calc |g (Q q) + g' (Q q) * arctan (q.2 - pr q)|
        ≤ |g (Q q)| + |g' (Q q)| * |arctan (q.2 - pr q)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ Mg + Mg' * (π / 2) := by
          gcongr
          · exact le_trans (abs_nonneg _) h2
          · exact abs_arctan_le _
  have hbound' : ∀ q, |gh' q| ≤ Mg' := by
    intro q
    have h2 := hMg' (Q q) (hQ q)
    rw [Real.norm_eq_abs] at h2
    have hden : 0 < 1 + (q.2 - pr q) ^ 2 := by positivity
    have hfr : 1 / (1 + (q.2 - pr q) ^ 2) ≤ 1 := by
      rw [div_le_one hden]; nlinarith [sq_nonneg (q.2 - pr q)]
    simp only [hgh', abs_mul, abs_of_pos (one_div_pos.2 hden)]
    calc |g' (Q q)| * (1 / (1 + (q.2 - pr q) ^ 2)) ≤ Mg' * 1 :=
          mul_le_mul h2 hfr (by positivity) (le_trans (abs_nonneg _) h2)
      _ = Mg' := mul_one _
  have hderiv : ∀ σ τ, HasDerivAt (fun τ => gh (σ, τ)) (gh' (σ, τ)) τ := by
    intro σ τ
    have hG : ∀ x ∈ Icc (A σ) (B σ), HasDerivWithinAt (fun τ => g (c σ, τ))
        (g' (c σ, x)) (Icc (A σ) (B σ)) x := by
      intro x hx
      have hmem : (c σ, x) ∈ T := by rw [← hslice σ] at hx; exact hx
      have := hgτ (c σ, x) hmem
      rwa [hslice σ] at this
    exact hasDerivAt_arctanExt (hAB σ) hG τ
  -- agreement on `Δ_J`
  have hagree : EqOn gh g T := by
    intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := hq
    have hcq : c q.1 = q.1 := hcσ q.1 h1 h2
    have hpq : max (A q.1) (min q.2 (B q.1)) = q.2 := by
      simp only [hA, hB, hcq]
      rw [min_eq_left h4, max_eq_right h3]
    simp only [hgh, arctanExt, hpq, sub_self, arctan_zero, mul_zero, add_zero, hcq]
  have hagree' : EqOn gh' g' T := by
    intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := hq
    have hcq : c q.1 = q.1 := hcσ q.1 h1 h2
    have hpq : pr q = q.2 := by
      simp only [hpr, hA, hB, hcq]
      rw [min_eq_left h4, max_eq_right h3]
    simp only [hgh', hQdef, hpq, hcq, sub_self]
    norm_num
  have hmain := hasDerivAt_sideS_global hghc hgh'c hderiv hbound hbound' hp.1 p.2
  have hmain' := hmain.hasDerivWithinAt (s := {t | (p.1, t) ∈ T})
  rw [sideS_congr hagree' hp] at hmain'
  refine hmain'.congr (fun t ht => ?_) ?_
  · exact (sideS_congr hagree ht).symm
  · exact (sideS_congr hagree hp).symm

end CriticalCollapse.Abel
