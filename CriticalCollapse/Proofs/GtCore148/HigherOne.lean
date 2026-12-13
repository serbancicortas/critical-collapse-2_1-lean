module

public import CriticalCollapse.Proofs.GtCore148.HigherStepOne

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set GtMisc DoubleNull GGGou2

/-- Graph node GT-22#higher-order-induction:
the full j=1 induction case under the original node setting, including k=2.
All scalar/lapse derivatives through order two and radius derivatives through
order three are bounded on S. The constant is assembled from the landed
firstOrderConstant, compact edge second-jet bounds and the two uniform
Gronwall coefficients in gt22_induction_one_of_firstOrder; no interior top-jet
bound is a premise. The cases j>=2 remain separate proof obligations. -/
theorem gt22_induction_one {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ r₀ : ℝ}
    {φd : ℝ → ℝ} {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ) (hΛ : Λ < 0)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂)
    (hr₀ : 0 < r₀) (hr : ∀ p ∈ S, r₀ ≤ r p) :
    ∃ B > 0,
      (∀ w : List Bool, w.length ≤ 2 → ∀ p ∈ S,
        |wordPartial D w φ p| ≤ B ∧ |wordPartial D w (fun q => Real.log (Ω q)) p| ≤ B) ∧
      (∀ w : List Bool, w.length ≤ 3 → ∀ p ∈ S, |wordPartial D w r p| ≤ B) := by
  obtain ⟨E,hE,c,hc,HE,hC,hb⟩ := gt22_firstOrder_constantScope hdev hΛ H hu hv hr₀ hr
  let C := firstOrderConstant Λ r₀ (u₂-u₁) (v₂-v₁) E c
  have hs := hdev.2.2.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1)
  have hω2 : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    (hs.2.2.1.of_le (by exact_mod_cast hs.1)).log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have contU {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) :
      ContinuousOn (partialU D (partialU D f)) D := by
    simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using
      (contDiffOn_iterate_partialU hs.2.1 2 0 (by simpa using hf)).continuousOn
  have contV {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D) :
      ContinuousOn (partialV D (partialV D f)) D := by
    simpa only [Function.iterate_succ_apply,Function.iterate_zero_apply] using
      (Calc.contDiffOn_iterate_partialV hs.2.1 2 0 (by simpa using hf)).continuousOn
  obtain ⟨Aφ,hAφ,heφ⟩ := gt22_edgeBound H ((contU hφ2).abs.sup (contV hφ2).abs)
  obtain ⟨Aω,hAω,heω⟩ := gt22_edgeBound H ((contU hω2).abs.sup (contV hω2).abs)
  have edgeφ : ∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
      |partialU D (partialU D φ) p| ≤ Aφ ∧ |partialV D (partialV D φ) p| ≤ Aφ := by
    intro p hp
    have he := (le_abs_self _).trans (heφ p hp)
    exact ⟨(le_max_left _ _).trans he,(le_max_right _ _).trans he⟩
  have edgeω : ∀ p ∈ dataEdges u₁ u₂ v₁ v₂,
      |partialU D (partialU D (fun q => Real.log (Ω q))) p| ≤ Aω ∧
      |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ Aω := by
    intro p hp
    have he := (le_abs_self _).trans (heω p hp)
    exact ⟨(le_max_left _ _).trans he,(le_max_right _ _).trans he⟩
  obtain ⟨Mu,hMu,Mv,hMv,hstep⟩ := gt22_induction_one_of_firstOrder Λ r₀ C hr₀ hC.le
  have hjet := hstep k rIn u₁ u₂ v₁ v₂ φd D S Ω r φ hdev H hu hv hr hb
    Aφ hAφ.le Aω hAω.le edgeφ edgeω
  dsimp only at hjet
  let U := u₂-u₁
  let V := v₂-v₁
  let P := C/(2*r₀)*C
  let T := (Aφ+V*Mu)*Real.exp (Mu*V)+(Aφ+U*Mv)*Real.exp (Mv*U)+P
  let W := Aω+(U+V)*(T*C+C*P+|Λ|/2*C^2)+(C^2+|Λ|/2*C)
  let Z := (C+|Λ|/2*C^2)+(W*C+C^2+C^3+2*C^2*T)+(|Λ|/2*C*(C^2+C))
  let B := 1+|C+T|+|C+W|+|Z|
  have hB : 0 < B := by dsimp [B]; positivity
  have hφB : C+T ≤ B := by dsimp [B]; linarith [le_abs_self (C+T),abs_nonneg (C+W),abs_nonneg Z]
  have hωB : C+W ≤ B := by dsimp [B]; linarith [le_abs_self (C+W),abs_nonneg (C+T),abs_nonneg Z]
  have hrB : Z ≤ B := by dsimp [B]; linarith [le_abs_self Z,abs_nonneg (C+T),abs_nonneg (C+W)]
  exact ⟨B,hB,fun w hw p hp => ⟨((hjet.1 w hw p hp).1).trans hφB,
    ((hjet.1 w hw p hp).2).trans hωB⟩,fun w hw p hp => (hjet.2 w hw p hp).trans hrB⟩

end CriticalCollapse.GtCore148
