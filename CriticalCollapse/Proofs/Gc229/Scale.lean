module

public import CriticalCollapse.Proofs.Cext206.NormalizedTwo
public import CriticalCollapse.Proofs.CextO2.ScaleLimit

@[expose] public section

/-!
# CTX-GC(d), level two: dilation of the centre-normalised `(ρ,t)` chart

Source: L.692 (CTX-GC(d)), whose forward direction derives the
normalised `Z₂` from the source equations (C3X-DS / C3X-H2, L.310-321). The
operator bounds (`Znorm186.wave_second_semi`, `radius_third_semi`) are proved on `Δ_J` with
width `δ ≤ 1`. The double-null system of `classUJ` is invariant under the
dilation `X ↦ (s⁻¹ r(s·), ω(s·), φ(s·))`, `Λ ↦ s²Λ`, which maps `Δ_{[t₀,t₀+δ]}` to
`Δ_{[t₀/s,(t₀+δ)/s]}`; every `Z`-seminorm of an order-`n` partial changes only by the factor
`|κ| s^{n+β}`. Taking `s = δ` removes the width restriction for finiteness statements.
All derivatives are within their closed domains.
-/

namespace CriticalCollapse.Gc229

open Set ZClass Loc4 Loc4b ReadyD179 Flat Znorm186
open scoped ENNReal

/-- Graph node CTX-GC(d), dilation calculus: if `S'` is the preimage of `S`
under `q ↦ s•q` (`s > 0`) and both have unique within-derivatives, then the within-`S'` partial
of `q ↦ κ g(s•q)` is `κ s (∂g)(s•q)` on `S'`. No differentiability of `g` is needed. -/
theorem pd_scale {s κ : ℝ} (hs : 0 < s) {S' S : Set (ℝ × ℝ)}
    (hpre : ∀ q, q ∈ S' ↔ s • q ∈ S) (hS' : UniqueDiffOn ℝ S') (hS : UniqueDiffOn ℝ S)
    (g : ℝ × ℝ → ℝ) (b : Bool) :
    EqOn (pd S' b (fun q => κ * g (s • q))) (fun q => (κ * s) * pd S b g (s • q)) S' := by
  intro p hp
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ × ℝ) (Units.mk0 s hs.ne')
  have he : ∀ q, e q = s • q := fun q => rfl
  have hSe : S' = e ⁻¹' S := Set.ext fun q => by rw [mem_preimage, he]; exact hpre q
  have hfun : (fun q => κ * g (s • q)) = (κ • g) ∘ e := by
    funext q; simp only [Function.comp_apply, he, Pi.smul_apply, smul_eq_mul]
  have hd : fderivWithin ℝ (fun q => κ * g (s • q)) S' p =
      (fderivWithin ℝ (κ • g) S (e p)).comp (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    rw [hfun, hSe]
    exact e.comp_right_fderivWithin (hSe ▸ hS' p hp)
  have hsp : s • p ∈ S := (hpre p).1 hp
  have hk : fderivWithin ℝ (κ • g) S (s • p) = κ • fderivWithin ℝ g S (s • p) :=
    fderivWithin_const_smul_field κ (hS _ hsp)
  rw [he] at hd
  rw [hk] at hd
  cases b
  · change fderivWithin ℝ (fun q => κ * g (s • q)) S' p (0, 1) = κ * s * partialV S g (s • p)
    rw [hd]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      he, smul_apply, smul_eq_mul]
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    simp only [partialV]; ring
  · change fderivWithin ℝ (fun q => κ * g (s • q)) S' p (1, 0) = κ * s * partialU S g (s • p)
    rw [hd]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      he, smul_apply, smul_eq_mul]
    rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    simp only [partialU]; ring

/-- Within-domain partials respect equality on the domain. -/
theorem pd_congr_on {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g S) (b : Bool) :
    EqOn (pd S b f) (pd S b g) S := by
  intro p hp
  cases b
  · exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) (fderivWithin_congr' h hp)
  · exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) (fderivWithin_congr' h hp)

/-- Graph node CTX-GC(d), dilation calculus at order two. -/
theorem pd2_scale {s κ : ℝ} (hs : 0 < s) {S' S : Set (ℝ × ℝ)}
    (hpre : ∀ q, q ∈ S' ↔ s • q ∈ S) (hS' : UniqueDiffOn ℝ S') (hS : UniqueDiffOn ℝ S)
    (g : ℝ × ℝ → ℝ) (a b : Bool) :
    EqOn (pd S' a (pd S' b (fun q => κ * g (s • q))))
      (fun q => (κ * s * s) * pd S a (pd S b g) (s • q)) S' := by
  intro p hp
  rw [pd_congr_on (pd_scale hs hpre hS' hS g b) a hp]
  exact pd_scale hs hpre hS' hS (pd S b g) a hp

/-- Graph node CTX-GC(d), dilation calculus for ordered coordinate words
(the words of `zTop n` word partial of `q ↦ κ g(s•q)` on the
preimage is `κ sⁿ` times the word partial of `g` at `s•q`. -/
theorem word_scale {s : ℝ} (hs : 0 < s) {S' S : Set (ℝ × ℝ)}
    (hpre : ∀ q, q ∈ S' ↔ s • q ∈ S) (hS' : UniqueDiffOn ℝ S') (hS : UniqueDiffOn ℝ S)
    (w : List Bool) : ∀ (g : ℝ × ℝ → ℝ) (κ : ℝ),
    EqOn (flatWordDerivative S' w (fun q => κ * g (s • q)))
      (fun q => (κ * s ^ w.length) * flatWordDerivative S w g (s • q)) S' := by
  induction w with
  | nil =>
    intro g κ p _
    simp [flatWordDerivative]
  | cons b w ih =>
    intro g κ p hp
    have h1 : EqOn (pd S' b (fun q => κ * g (s • q))) (fun q => (κ * s) * pd S b g (s • q)) S' :=
      pd_scale hs hpre hS' hS g b
    cases b
    · show flatWordDerivative S' w (flatDt S' (fun q => κ * g (s • q))) p =
        (κ * s ^ (w.length + 1)) * flatWordDerivative S w (flatDt S g) (s • p)
      have h1' : EqOn (flatDt S' (fun q => κ * g (s • q))) (fun q => (κ * s) * flatDt S g (s • q)) S' :=
        h1
      rw [flatWord_congr h1' w hp, ih (flatDt S g) (κ * s) hp]
      ring
    · show flatWordDerivative S' w (flatDρ S' (fun q => κ * g (s • q))) p =
        (κ * s ^ (w.length + 1)) * flatWordDerivative S w (flatDρ S g) (s • p)
      have h1' : EqOn (flatDρ S' (fun q => κ * g (s • q))) (fun q => (κ * s) * flatDρ S g (s • q)) S' :=
        h1
      rw [flatWord_congr h1' w hp, ih (flatDρ S g) (κ * s) hp]
      ring

/-- Graph node CTX-GC(d), dilation of the combined seminorm `⟨·⟩`
: `⟨κ g(s·)⟩_{S'} ≤ |κ| s^β ⟨g⟩_S` when `s•S' ⊆ S`, `β = α − 1/2`
(the weighted admissibility `|x−y| ≤ ρ(x)/2` is dilation invariant). -/
theorem zSemi_scale {α s κ : ℝ} (hs : 0 < s) {S' S : Set (ℝ × ℝ)}
    (hmem : ∀ q ∈ S', s • q ∈ S) (g : ℝ × ℝ → ℝ) :
    zSemi α S' (fun q => κ * g (s • q)) ≤
      ENNReal.ofReal (|κ| * s ^ (α - 1/2)) * zSemi α S g := by
  have hsb : 0 < s ^ (α - 1/2) := Real.rpow_pos_of_pos hs _
  unfold zSemi
  rw [mul_add]
  refine add_le_add ?_ ?_
  · unfold ZClass.holderSemi
    refine iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => ?_
    have hsxy : s • x ≠ s • y := fun h => hxy (smul_right_injective (ℝ × ℝ) hs.ne' h)
    have hz := zDist_pos hxy
    have h2 : 0 < zDist x y ^ (α - 1/2) := Real.rpow_pos_of_pos hz _
    have key : |κ * g (s • x) - κ * g (s • y)| / zDist x y ^ (α - 1/2) =
        (|κ| * s ^ (α - 1/2)) * (|g (s • x) - g (s • y)| / zDist (s • x) (s • y) ^ (α - 1/2)) := by
      rw [CextO2.zDist_smul hs.le, Real.mul_rpow hs.le (zDist_nonneg x y), ← mul_sub, abs_mul]
      field_simp
    rw [key, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul le_rfl (le_iSup₂_of_le (s • x) (hmem x hx)
      (le_iSup₂_of_le (s • y) (hmem y hy) (le_iSup_of_le hsxy le_rfl))) (by positivity)
      (by positivity)
  · unfold weightedSemi
    refine iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun hxy => ?_
    obtain ⟨hz, hzx⟩ := hxy
    have hx1 : 0 < x.1 := by linarith
    have hcond : 0 < zDist (s • x) (s • y) ∧ zDist (s • x) (s • y) ≤ (s • x).1 / 2 := by
      rw [CextO2.zDist_smul hs.le]
      simp only [Prod.smul_fst, smul_eq_mul]
      have := mul_le_mul_of_nonneg_left hzx hs.le
      constructor
      · positivity
      · linarith
    have h2 : 0 < zDist x y ^ α := Real.rpow_pos_of_pos hz _
    have h3 : 0 < s ^ (1/2 : ℝ) := Real.rpow_pos_of_pos hs _
    have h4 : 0 < s ^ α := Real.rpow_pos_of_pos hs _
    have key : x.1 ^ (1/2 : ℝ) * |κ * g (s • x) - κ * g (s • y)| / zDist x y ^ α =
        (|κ| * s ^ (α - 1/2)) *
          ((s • x).1 ^ (1/2 : ℝ) * |g (s • x) - g (s • y)| / zDist (s • x) (s • y) ^ α) := by
      rw [CextO2.zDist_smul hs.le, Real.mul_rpow hs.le (zDist_nonneg x y)]
      simp only [Prod.smul_fst, smul_eq_mul]
      rw [Real.mul_rpow hs.le hx1.le, ← mul_sub, abs_mul, Real.rpow_sub hs]
      field_simp
    rw [key, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul le_rfl (le_iSup₂_of_le (s • x) (hmem x hx)
      (le_iSup₂_of_le (s • y) (hmem y hy) (le_iSup_of_le hcond le_rfl))) (by positivity)
      (by positivity)

/-- Graph node CTX-GC(d), dilation of the order-`n` size `⟨·⟩_n`
(`zTop ⟨κ g(s·)⟩_{n,S'} ≤ |κ sⁿ| s^β ⟨g⟩_{n,S}`. -/
theorem zTop_scale (n : ℕ) {α s : ℝ} (hs : 0 < s) {S' S : Set (ℝ × ℝ)}
    (hpre : ∀ q, q ∈ S' ↔ s • q ∈ S) (hS' : UniqueDiffOn ℝ S') (hS : UniqueDiffOn ℝ S)
    (g : ℝ × ℝ → ℝ) (κ : ℝ) :
    zTop n α S' (fun q => κ * g (s • q)) ≤
      ENNReal.ofReal (|κ * s ^ n| * s ^ (α - 1/2)) * zTop n α S g := by
  unfold zTop
  refine iSup_le fun w => ?_
  have h := word_scale hs hpre hS' hS (List.ofFn w) g κ
  rw [List.length_ofFn] at h
  rw [C3Ab3Full.zSemi_congr h]
  exact (zSemi_scale hs (fun q hq => (hpre q).1 hq) _).trans (mul_le_mul le_rfl
    (le_iSup (fun w : Fin n → Bool => zSemi α S (flatWordDerivative S (List.ofFn w) g)) w)
    (by positivity) (by positivity))

/--: the dilation `q ↦ s•q`, `s > 0`, maps `Δ_{[t,t+δ]}` onto
`Δ_{[st,st+sδ]}`. -/
theorem deltaJ_smul_iff {s : ℝ} (hs : 0 < s) (t δ : ℝ) (q : ℝ × ℝ) :
    q ∈ deltaJ t δ ↔ s • q ∈ deltaJ (s * t) (s * δ) := by
  simp only [deltaJ, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by positivity, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

end CriticalCollapse.Gc229
