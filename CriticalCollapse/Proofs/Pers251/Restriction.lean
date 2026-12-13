module

public import CriticalCollapse.Proofs.Pers251.Assembly

@[expose] public section

/-!
# GT-CT-PERS-L#J-open, obligation (O4): restriction of a `𝒰_J` solution to a narrower triangle

Source: L.792 ("with `ε ≤ ε₀′`"): the CTX-VC solution on
`Δ(u₁, u₁+δ″)` is used on the narrower `Δ(u₁, u₁+δ′)`, `0 < δ′ ≤ δ″`. Membership in `Loc4.classUJ` and the size `Z₂`
both use derivatives within `Δ_J`. On the narrower uniquely differentiable triangle these agree with
the derivatives within the larger one (`Model2.partialU_subset`), so membership restricts and `Z₂` does
not increase.
-/

namespace CriticalCollapse.Pers251

open Set DoubleNull Model2 Loc4 ReadyD179 Flat ZClass CextO2
open scoped ENNReal

/-- `Δ_J` is monotone in the width. -/
theorem gtCtPersL_jOpen_deltaJ_mono {u₁ δ' δ'' : ℝ} (h : δ' ≤ δ'') :
    deltaJ u₁ δ' ⊆ deltaJ u₁ δ'' :=
  fun p hp => ⟨hp.1, by linarith [hp.2.1], hp.2.2.1, by linarith [hp.2.2.2]⟩

/-- Within-domain coordinate words of a `C^n` field agree on a uniquely differentiable subset
for words of length `≤ n`. -/
theorem gtCtPersL_jOpen_flatWord_subset {D Q : Set (ℝ × ℝ)} (hQD : Q ⊆ D)
    (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D) :
    ∀ (w : List Bool) (n : ℕ) (f : ℝ × ℝ → ℝ), w.length ≤ n → ContDiffOn ℝ n f D →
      EqOn (flatWordDerivative Q w f) (flatWordDerivative D w f) Q := by
  intro w
  induction w with
  | nil => intro n f _ _ q _; rfl
  | cons b w ih =>
    intro n f hlen hf
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
      simp only [List.length_cons] at hlen
      omega⟩
    have hlen' : w.length ≤ m := by
      simp only [List.length_cons] at hlen
      omega
    have hf1 : ContDiffOn ℝ 1 f D := hf.of_le (by exact_mod_cast (by omega : 1 ≤ m + 1))
    have hdiff : ∀ q ∈ D, DifferentiableWithinAt ℝ f D q :=
      fun q hq => hf1.differentiableOn one_ne_zero q hq
    cases b with
    | true =>
      simp only [flatWordDerivative]
      have e : EqOn (flatDρ Q f) (flatDρ D f) Q := fun q hq => by
        show partialU Q f q = partialU D f q
        exact partialU_subset hQD hQ hq (hdiff q (hQD hq))
      have h2 := ih m (flatDρ D f) hlen' (contDiffOn_partialU (n := m) (by exact_mod_cast hf) hD)
      exact (Znorm186.flatWord_congr e w).trans h2
    | false =>
      simp only [flatWordDerivative]
      have e : EqOn (flatDt Q f) (flatDt D f) Q := fun q hq => by
        show partialV Q f q = partialV D f q
        exact partialV_subset hQD hQ hq (hdiff q (hQD hq))
      have h2 := ih m (flatDt D f) hlen' (contDiffOn_partialV (n := m) (by exact_mod_cast hf) hD)
      exact (Znorm186.flatWord_congr e w).trans h2

/-- The word maximum `⟨f⟩_j` does not increase under restriction to a uniquely differentiable
subset, for `C^n` fields and `j ≤ n`. -/
theorem gtCtPersL_jOpen_zTop_mono {D Q : Set (ℝ × ℝ)} (hQD : Q ⊆ D)
    (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D) {j n : ℕ} (hjn : j ≤ n)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) (α : ℝ) :
    zTop j α Q f ≤ zTop j α D f := by
  unfold zTop
  refine iSup_mono fun w => ?_
  exact zSemi_mono_congr hQD
    (gtCtPersL_jOpen_flatWord_subset hQD hQ hD (List.ofFn w) n f (by simp [hjn]) hf) α

/-- GT-CT-PERS-L#J-open, obligation (O4b): `Z₂` of a `𝒰_J` solution
does not increase when the triangle is narrowed. -/
theorem gtCtPersL_jOpen_zTwo_mono_width {Λ α u₁ δ' δ'' : ℝ} {G : ℝ → ℝ} {Y : GtCt14.Triple}
    (hδ' : 0 < δ') (h : δ' ≤ δ'') (hY : Y ∈ classUJ Λ G u₁ δ'') :
    zTwo α (deltaJ u₁ δ') Y ≤ zTwo α (deltaJ u₁ δ'') Y := by
  have hQD := gtCtPersL_jOpen_deltaJ_mono (u₁ := u₁) h
  have hQ := uniqueDiffOn_deltaJ u₁ hδ'
  have hD := uniqueDiffOn_deltaJ u₁ (hδ'.trans_le h)
  have hr : ContDiffOn ℝ 3 Y.1 (deltaJ u₁ δ'') := hY.1
  have hω : ContDiffOn ℝ 2 Y.2.1 (deltaJ u₁ δ'') := hY.2.1
  have hφ : ContDiffOn ℝ 2 Y.2.2 (deltaJ u₁ δ'') := hY.2.2.1
  unfold zTwo
  exact add_le_add (add_le_add (gtCtPersL_jOpen_zTop_mono hQD hQ hD le_rfl hr α)
    (gtCtPersL_jOpen_zTop_mono hQD hQ hD le_rfl hω α))
    (gtCtPersL_jOpen_zTop_mono hQD hQ hD le_rfl hφ α)

/-- GT-CT-PERS-L#J-open, obligation (O4a): a `𝒰_J` solution on
`Δ(u₁,u₁+δ″)` is a `𝒰_J` solution on `Δ(u₁,u₁+δ′)`, `0 < δ′ ≤ δ″`, with the same centre datum. -/
theorem gtCtPersL_jOpen_classUJ_restrict {Λ u₁ δ' δ'' : ℝ} {G : ℝ → ℝ} {Y : GtCt14.Triple}
    (hδ' : 0 < δ') (h : δ' ≤ δ'') (hY : Y ∈ classUJ Λ G u₁ δ'') :
    Y ∈ classUJ Λ G u₁ δ' := by
  have hQD := gtCtPersL_jOpen_deltaJ_mono (u₁ := u₁) h
  have hQ := uniqueDiffOn_deltaJ u₁ hδ'
  have hD := uniqueDiffOn_deltaJ u₁ (hδ'.trans_le h)
  simp only [classUJ, Set.mem_ofPred_eq] at hY ⊢
  obtain ⟨hr, hω, hφ, hpos, he1, he2, he3, hcen⟩ := hY
  have hr2 : ContDiffOn ℝ 2 Y.1 (deltaJ u₁ δ'') := hr.of_le (by norm_num)
  have hd : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f (deltaJ u₁ δ'') →
      ∀ q ∈ deltaJ u₁ δ'', DifferentiableWithinAt ℝ f (deltaJ u₁ δ'') q :=
    fun hf q hq => hf.differentiableOn (by norm_num) q hq
  have eU : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f (deltaJ u₁ δ'') →
      EqOn (partialU (deltaJ u₁ δ') f) (partialU (deltaJ u₁ δ'') f) (deltaJ u₁ δ') :=
    fun hf q hq => partialU_subset hQD hQ hq (hd hf q (hQD hq))
  have eV : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f (deltaJ u₁ δ'') →
      EqOn (partialV (deltaJ u₁ δ') f) (partialV (deltaJ u₁ δ'') f) (deltaJ u₁ δ') :=
    fun hf q hq => partialV_subset hQD hQ hq (hd hf q (hQD hq))
  have eUU : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f (deltaJ u₁ δ'') → ∀ q ∈ deltaJ u₁ δ',
      partialU (deltaJ u₁ δ') (partialU (deltaJ u₁ δ') f) q =
        partialU (deltaJ u₁ δ'') (partialU (deltaJ u₁ δ'') f) q := by
    intro f hf q hq
    rw [partialU_congr (eU hf) hq]
    exact partialU_subset hQD hQ hq
      ((contDiffOn_partialU (n := 1) (hf.of_le (by norm_num)) hD).differentiableOn (by norm_num) q (hQD hq))
  have eVV : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f (deltaJ u₁ δ'') → ∀ q ∈ deltaJ u₁ δ',
      partialV (deltaJ u₁ δ') (partialV (deltaJ u₁ δ') f) q =
        partialV (deltaJ u₁ δ'') (partialV (deltaJ u₁ δ'') f) q := by
    intro f hf q hq
    rw [partialV_congr (eV hf) hq]
    exact partialV_subset hQD hQ hq
      ((contDiffOn_partialV (n := 1) (hf.of_le (by norm_num)) hD).differentiableOn (by norm_num) q (hQD hq))
  refine ⟨hr.mono hQD, hω.mono hQD, hφ.mono hQD, fun p hp => hpos p ⟨hQD hp.1, hp.2⟩,
    ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [eUU hφ p hp.1, eVV hφ p hp.1, eU hr2 hp.1, eU hφ hp.1, eV hr2 hp.1, eV hφ hp.1]
    exact he1 p ⟨hQD hp.1, hp.2⟩
  · intro p hp
    rw [eUU hr2 p hp, eVV hr2 p hp]
    exact he2 p (hQD hp)
  · intro p hp
    rw [eUU hω p hp, eVV hω p hp, eV hφ hp, eU hφ hp]
    exact he3 p (hQD hp)
  · intro p hp
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcen p ⟨hQD hp.1, hp.2⟩
    refine ⟨c1, ?_, c3, ?_, c5, ?_⟩
    · rw [eU hr2 hp.1]; exact c2
    · rw [eU hω hp.1]; exact c4
    · rw [eU hφ hp.1]; exact c6

/-- GT-CT-PERS-L#J-open, with (O2) and (O4) discharged:
`J` is open given (O1) (datum in `𝒴`) and (O3) (`Ψ‴ ∈ C^β` on the restart triangle). -/
theorem gtCtPersL_jOpen_of_obligations_O1_O3 {Λ R a α K M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 < a)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : CentreExt.centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : BdBondi.LowerBounds K (BdBondi.lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M) (haR : a ≤ 2*R)
    (hdatum : ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      ∀ u₁ b : ℝ, 0 ≤ u₁ → u₁ < τ → τ < b → b < a →
        YClass.MemY α (r (u₁,b)) (areaRadiusDatum r φ u₁ b))
    (hG3 : ∀ u₁ ℓ : ℝ, 0 < ℓ → CentreExt.centreTriangle u₁ (u₁+ℓ) ⊆ BdBondi.lowerRegion a D →
      Ctx202.zTwoCn α Ω r φ u₁ ℓ < ⊤ →
      holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
        (iteratedDerivWithin 3 (CtxGs187.coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) < ⊤) :
    ∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
      ∃ s ∈ Ioo τ a, truncatedTopTwo α s Ω r φ < ⊤ :=
  gtCtPersL_jOpen_of_obligations_O1_O3_O4 hΛ ha hdev hfill hb hd hNorm hα hM haR hdatum hG3
    (fun _ _ _ _ _ hδ' h hY => gtCtPersL_jOpen_classUJ_restrict hδ' h hY)
    (fun _ _ _ _ _ hδ' h hY => gtCtPersL_jOpen_zTwo_mono_width hδ' h hY)

end CriticalCollapse.Pers251
