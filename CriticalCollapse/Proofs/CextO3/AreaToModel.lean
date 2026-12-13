module

public import CriticalCollapse.Proofs.CextO.ForwardGauge

@[expose] public section

namespace CriticalCollapse.CextO3

open Set CextO

/-- Graph node C3-D1, area-to-model derivative bridge
: the third derivative of
`v ↦ d(v/2)` has the exact factor `1/8`, with within-interval derivatives
at both endpoints. -/
theorem thirdWithin_scale_half {R : ℝ} {d : ℝ → ℝ} (hR : 0 < R)
    (hd : ContDiffOn ℝ 3 d (Icc 0 R)) {v : ℝ} (hv : v ∈ Icc 0 (2*R)) :
    iteratedDerivWithin 3 (fun v => d (v/2)) (Icc 0 (2*R)) v =
      (1/8:ℝ) * iteratedDerivWithin 3 d (Icc 0 R) (v/2) := by
  let g := fun v => d (v/2)
  have hmap : MapsTo (fun v : ℝ => v/2) (Icc 0 (2*R)) (Icc 0 R) :=
    fun _ hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hg : ContDiffOn ℝ 3 g (Icc 0 (2*R)) := hd.comp (by fun_prop) hmap
  have he : EqOn d (fun ρ => g (2*ρ)) (Icc 0 R) := by
    intro ρ _
    dsimp [g]
    congr 1
    ring
  have hx : v/2 ∈ Icc (0:ℝ) R := hmap hv
  have hh := (iteratedDerivWithin_congr he hx).trans (CextO.thirdWithin_scale_two hR hg hx)
  dsimp [g] at hh ⊢
  have hv2 : 2*(v/2)=v := by ring
  rw [hv2] at hh
  linarith

/-- Graph node C3-D1, source area-radius Holder data imply the exact
model-gauge `C^{3,alpha}` clause on the closed cone interval. The constant is
specific to this datum and radius. -/
theorem modelHolder_of_area {R α K : ℝ} {d : ℝ → ℝ} (hR : 0 < R)
    (hd : ContDiffOn ℝ 3 d (Icc 0 R))
    (hHol : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      |iteratedDerivWithin 3 d (Icc 0 R) x -
        iteratedDerivWithin 3 d (Icc 0 R) y| ≤ K*|x-y|^α) :
    ContDiffOn ℝ 3 (fun v => d (v/2)) (Icc 0 (2*R)) ∧
      ∀ x ∈ Icc 0 (2*R), ∀ y ∈ Icc 0 (2*R),
        |iteratedDerivWithin 3 (fun v => d (v/2)) (Icc 0 (2*R)) x -
          iteratedDerivWithin 3 (fun v => d (v/2)) (Icc 0 (2*R)) y| ≤
          (K/8*(1/2:ℝ)^α)*|x-y|^α := by
  have hmap : MapsTo (fun v : ℝ => v/2) (Icc 0 (2*R)) (Icc 0 R) :=
    fun _ hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  refine ⟨hd.comp (by fun_prop) hmap, ?_⟩
  intro x hx y hy
  rw [thirdWithin_scale_half hR hd hx,thirdWithin_scale_half hR hd hy,
    ← mul_sub, abs_mul, show |(1/8:ℝ)|=1/8 by norm_num]
  calc
    (1/8:ℝ)*|iteratedDerivWithin 3 d (Icc 0 R) (x/2) -
        iteratedDerivWithin 3 d (Icc 0 R) (y/2)|
      ≤ (1/8:ℝ)*(K*|x/2-y/2|^α) :=
        mul_le_mul_of_nonneg_left (hHol (x/2) (hmap hx) (y/2) (hmap hy))
          (by norm_num)
    _ = (K/8*(1/2:ℝ)^α)*|x-y|^α := by
      rw [show x/2-y/2=(1/2:ℝ)*(x-y) by ring, abs_mul,
        show |(1/2:ℝ)|=1/2 by norm_num,
        Real.mul_rpow (by norm_num) (abs_nonneg (x-y))]
      ring

/-- Graph node C3-D1, conditional actual-family model datum conclusion
. The remaining premise is the
area-radius `C^{3,alpha_n}` output of H4-AREA for this precise `C_eps^+`
datum, with its epsilon-specific Holder constant. -/
theorem c3D1_of_area_input {n : ℕ} {rbg φbg : ℝ × ℝ → ℝ} {V0 ε : ℝ}
    (hR : 0 < forwardRadius rbg V0 ε)
    (hd : ContDiffOn ℝ 3 (forwardDatum n rbg φbg V0 ε)
      (Icc 0 (forwardRadius rbg V0 ε)))
    (hHol : ∃ K : ℝ, ∀ x ∈ Icc 0 (forwardRadius rbg V0 ε),
      ∀ y ∈ Icc 0 (forwardRadius rbg V0 ε),
      |iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε)
          (Icc 0 (forwardRadius rbg V0 ε)) x -
        iteratedDerivWithin 3 (forwardDatum n rbg φbg V0 ε)
          (Icc 0 (forwardRadius rbg V0 ε)) y| ≤
        K*|x-y|^forwardHolderExponent n) :
    ContDiffOn ℝ 3 (fun v => forwardDatum n rbg φbg V0 ε (v/2))
      (Icc 0 (2*forwardRadius rbg V0 ε)) ∧
    ∃ C : ℝ, ∀ x ∈ Icc 0 (2*forwardRadius rbg V0 ε),
      ∀ y ∈ Icc 0 (2*forwardRadius rbg V0 ε),
      |iteratedDerivWithin 3 (fun v => forwardDatum n rbg φbg V0 ε (v/2))
          (Icc 0 (2*forwardRadius rbg V0 ε)) x -
        iteratedDerivWithin 3 (fun v => forwardDatum n rbg φbg V0 ε (v/2))
          (Icc 0 (2*forwardRadius rbg V0 ε)) y| ≤
        C*|x-y|^forwardHolderExponent n := by
  obtain ⟨K,hK⟩ := hHol
  obtain ⟨hc,hh⟩ := modelHolder_of_area hR hd hK
  exact ⟨hc,⟨K/8*(1/2:ℝ)^forwardHolderExponent n,hh⟩⟩

end CriticalCollapse.CextO3
