module

public import Mathlib
public import CriticalCollapse.Proofs.LocBnc149.BallCore

@[expose] public section

namespace CriticalCollapse.ReadyC178

open Set Loc4 Loc4b GtCt14 SmallSet2.Unique Abel D1K0

/-- Sub-interval triangles: `J' = [a, a+s] ⊆ J = [t₀, t₀+δ]` gives `Δ_{J'} ⊆ Δ_J`
. -/
theorem deltaJ_mono {t₀ δ a s : ℝ} (h : Icc a (a + s) ⊆ Icc t₀ (t₀ + δ)) (hs : 0 ≤ s) :
    deltaJ a s ⊆ deltaJ t₀ δ := by
  have h1 : t₀ ≤ a := (h ⟨le_rfl, by linarith⟩).1
  have h2 : a + s ≤ t₀ + δ := (h ⟨by linarith, le_rfl⟩).2
  rintro ⟨ρ, t⟩ ⟨hρ, hρs, ht1, ht2⟩
  refine ⟨hρ, ?_, ?_, ?_⟩ <;> simp only at * <;> linarith

lemma deltaJ_ray {a s : ℝ} {p : ℝ × ℝ} (hp : p ∈ deltaJ a s) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ((x * p.1, p.2) : ℝ × ℝ) ∈ deltaJ a s := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨hx0, hx1⟩ := hx
  have := mul_le_of_le_one_left h1 hx1
  have := mul_nonneg hx0 h1
  refine ⟨by simpa using mul_nonneg hx0 h1, ?_, ?_, ?_⟩ <;> simp only at * <;> linarith

lemma eqOn_partialU' {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) :
    EqOn (partialU D f) (partialU D g) D := fun _ hp => partialU_congr h hp

lemma eqOn_partialV' {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) :
    EqOn (partialV D f) (partialV D g) D := fun _ hp => partialV_congr h hp

lemma eqOn_pd {D : Set (ℝ × ℝ)} (b : Bool) {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) :
    EqOn (pd D b f) (pd D b g) D := by
  cases b
  · exact eqOn_partialV' h
  · exact eqOn_partialU' h

lemma loc4R_congr {a s : ℝ} {r r' : ℝ × ℝ → ℝ} (h : EqOn r r' (deltaJ a s)) :
    EqOn (loc4R a s r) (loc4R a s r') (deltaJ a s) := by
  intro p hp
  unfold loc4R
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [uIcc_of_le zero_le_one] at hx
  exact partialU_congr h (deltaJ_ray hp hx)

/-- `Φ` on `Δ_{J'}` only reads its argument on `Δ_{J'}` (`A, D, S` see only the sideways past). -/
theorem gtCt14Map_congr {Λ a s : ℝ} (F : ℝ → ℝ) {X Y : Triple}
    (h1 : EqOn X.1 Y.1 (deltaJ a s)) (h2 : EqOn X.2.1 Y.2.1 (deltaJ a s))
    (h3 : EqOn X.2.2 Y.2.2 (deltaJ a s)) :
    EqOn (gtCt14Map Λ a s F X).1 (gtCt14Map Λ a s F Y).1 (deltaJ a s) ∧
    EqOn (gtCt14Map Λ a s F X).2.1 (gtCt14Map Λ a s F Y).2.1 (deltaJ a s) ∧
    EqOn (gtCt14Map Λ a s F X).2.2 (gtCt14Map Λ a s F Y).2.2 (deltaJ a s) := by
  have hrad : EqOn (radiusSource Λ X) (radiusSource Λ Y) (deltaJ a s) := by
    intro p hp
    simp only [radiusSource, h1 hp, h2 hp]
  have hlap : EqOn (lapseSource Λ a s X) (lapseSource Λ a s Y) (deltaJ a s) := by
    intro p hp
    simp only [lapseSource, h2 hp, partialV_congr h3 hp, partialU_congr h3 hp]
  have hsc : EqOn (scalarSource a s X) (scalarSource a s Y) (deltaJ a s) := by
    intro p hp
    have hR := loc4R_congr h1
    simp only [scalarSource, hR hp, partialU_congr hR hp, partialV_congr hR hp,
      partialU_congr h3 hp, partialV_congr h3 hp]
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · simp only [gtCt14Map]
    rw [sideD_congr_on (t₀ := a) (δ := s) hrad.symm hp]
  · simp only [gtCt14Map]
    exact (sideD_congr_on (t₀ := a) (δ := s) hlap.symm hp).symm
  · simp only [gtCt14Map]
    rw [sideS_congr (t₀ := a) (δ := s) hsc hp]

/-- The ball `𝔅` only depends on the triple's values on `Δ_J`. -/
theorem gtCt14Ball_congr {Λ a s M : ℝ} {F : ℝ → ℝ} {X Y : Triple}
    (hY : Y ∈ gtCt14Ball Λ a s F M)
    (h1 : EqOn X.1 Y.1 (deltaJ a s)) (h2 : EqOn X.2.1 Y.2.1 (deltaJ a s))
    (h3 : EqOn X.2.2 Y.2.2 (deltaJ a s)) : X ∈ gtCt14Ball Λ a s F M := by
  obtain ⟨⟨hr, hω, hφ⟩, hΓ, hB1, hB2, hB3⟩ := hY
  have e1 := eqOn_partialU' h1
  have e1' := eqOn_partialU' e1
  have e2 := eqOn_partialU' h2
  have e3 := eqOn_partialU' h3
  refine ⟨⟨hr.congr h1, hω.congr h2, hφ.congr h3⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hΓ t ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h1 ht]; exact g1
    · rw [e1 ht]; exact g2
    · rw [eqOn_partialU' e1 ht]; exact g3
    · rw [eqOn_partialU' e1' ht]; exact g4
    · rw [h2 ht]; exact g5
    · rw [e2 ht]; exact g6
    · rw [eqOn_partialU' e2 ht]; exact g7
    · rw [h3 ht]; exact g8
    · rw [e3 ht]; exact g9
    · rw [eqOn_partialU' e3 ht]; exact g10
  · intro p hp d₁ d₂ d₃
    rw [eqOn_pd d₁ (eqOn_pd d₂ (eqOn_pd d₃ h1)) hp]
    exact hB1 p hp d₁ d₂ d₃
  · intro p hp d₁ d₂
    rw [eqOn_pd d₁ (eqOn_pd d₂ h2) hp]
    exact hB2 p hp d₁ d₂
  · intro p hp d₁ d₂
    rw [eqOn_pd d₁ (eqOn_pd d₂ h3) hp]
    exact hB3 p hp d₁ d₂

end CriticalCollapse.ReadyC178
