module

public import CriticalCollapse.Proofs.NonColl.SeamContainedTransport

@[expose] public section

namespace CriticalCollapse.NonColl

open Set DoubleNull

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, localization).
Restricting a classical open side to a smaller domain with unique
within-domain derivatives preserves all four C23 forcing functions.
Thus a bound on an active slice of the full open side also applies
when the same slice is used in a smaller seam neighbourhood. -/
theorem seamC3S1_restrictC23Forcing
    {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {S T : Set (ℝ × ℝ)}
    (hST : S ⊆ T) (hS : UniqueDiffOn ℝ S) (hSol : IsDoubleNullSolution 3 Λ T Ω r φ) :
    let G₂ := fun (D : Set (ℝ × ℝ)) p =>
      let U := partialU D
      let V := partialV D
      (-3 * V r p * U (V φ) p - U (V r) p * V φ p - V (V r) p * U φ p) /
        (2 * Real.sqrt (r p))
    let N₂ := fun (D : Set (ℝ × ℝ)) p =>
      let U := partialU D
      let V := partialV D
      show ℝ from -(U φ p * V (V φ) p + U (V φ) p * V φ p) + Λ / 2 * V Ω p
    let G₃ := fun (D : Set (ℝ × ℝ)) p =>
      let U := partialU D
      let V := partialV D
      let M := U (V φ)
      let H := U (V r)
      (-5 * V r p * V M p - 4 * V (V r) p * M p - 2 * H p * V (V φ) p -
        V H p * V φ p - V (V (V r)) p * U φ p) / (2 * Real.sqrt (r p))
    let N₃ := fun (D : Set (ℝ × ℝ)) p =>
      let U := partialU D
      let V := partialV D
      show ℝ from -(U φ p * V (V (V φ)) p + 2 * U (V φ) p * V (V φ) p +
        V (U (V φ)) p * V φ p) + Λ / 2 * V (V Ω) p
    EqOn (G₂ S) (G₂ T) S ∧ EqOn (N₂ S) (N₂ T) S ∧
      EqOn (G₃ S) (G₃ T) S ∧ EqOn (N₃ S) (N₃ T) S := by
  intro G₂ N₂ G₃ N₃
  have hU {f g : ℝ × ℝ → ℝ} (heq : EqOn f g S) (hg : ContDiffOn ℝ 1 g T) :
      EqOn (partialU S f) (partialU T g) S := by
    intro p hp
    rw [partialU_congr heq hp]
    unfold partialU
    rw [fderivWithin_subset hST (hS p hp)
      (hg.differentiableOn one_ne_zero p (hST hp))]
  have hV {f g : ℝ × ℝ → ℝ} (heq : EqOn f g S) (hg : ContDiffOn ℝ 1 g T) :
      EqOn (partialV S f) (partialV T g) S := by
    intro p hp
    rw [partialV_congr heq hp]
    unfold partialV
    rw [fderivWithin_subset hST (hS p hp)
      (hg.differentiableOn one_ne_zero p (hST hp))]
  obtain ⟨_,hT,hΩ,hr,hφ,_⟩ := hSol
  have hrV := contDiffOn_partialV (n := 3) hr hT
  have hrVV := contDiffOn_partialV (n := 2) hrV hT
  have hrUV := contDiffOn_partialU (n := 2) hrV hT
  have hφV := contDiffOn_partialV (n := 2) hφ hT
  have hφVV := contDiffOn_partialV (n := 1) hφV hT
  have hφUV := contDiffOn_partialU (n := 1) hφV hT
  have hΩV := contDiffOn_partialV (n := 2) hΩ hT
  have selfEq (f : ℝ × ℝ → ℝ) : EqOn f f S := fun _ _ => rfl
  have er := hV (selfEq r) (hr.of_le (by norm_num))
  have er₂ := hV er (hrV.of_le (by norm_num))
  have er₃ := hV er₂ (hrVV.of_le (by norm_num))
  have erUV := hU er (hrV.of_le (by norm_num))
  have erVUV := hV erUV (hrUV.of_le (by norm_num))
  have eφU := hU (selfEq φ) (hφ.of_le (by norm_num))
  have eφ := hV (selfEq φ) (hφ.of_le (by norm_num))
  have eφ₂ := hV eφ (hφV.of_le (by norm_num))
  have eφ₃ := hV eφ₂ hφVV
  have eφUV := hU eφ (hφV.of_le (by norm_num))
  have eφVUV := hV eφUV hφUV
  have eΩ := hV (selfEq Ω) (hΩ.of_le (by norm_num))
  have eΩ₂ := hV eΩ (hΩV.of_le (by norm_num))
  refine ⟨?_,?_,?_,?_⟩ <;> intro p hp
  · dsimp only [G₂]
    rw [er hp,eφUV hp,erUV hp,eφ hp,er₂ hp,eφU hp]
  · dsimp only [N₂]
    rw [eφU hp,eφ₂ hp,eφUV hp,eφ hp,eΩ hp]
  · dsimp only [G₃]
    rw [er hp,eφVUV hp,er₂ hp,eφUV hp,erUV hp,eφ₂ hp,erVUV hp,eφ hp,er₃ hp,eφU hp]
  · dsimp only [N₃]
    rw [eφU hp,eφ₃ hp,eφUV hp,eφ₂ hp,eφVUV hp,eφ hp,eΩ₂ hp]

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, indicator localization).
Two sources equal along the active slice give exactly the same
indicator-weighted function on the entire incoming interval. -/
theorem seamC3S1_restrictActiveSlice
    {S : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {x y w : ℝ}
    (heq : EqOn f g S) (hSlice : ∀ s ∈ Ioc x y, (s,w) ∈ S) :
    (Ioc x y).indicator (fun t => f (t,w)) =
      (Ioc x y).indicator (fun t => g (t,w)) := by
  funext s
  by_cases hs : s ∈ Ioc x y
  · simpa only [indicator_of_mem hs] using heq (hSlice s hs)
  · simp only [indicator_of_notMem hs]

end CriticalCollapse.NonColl
