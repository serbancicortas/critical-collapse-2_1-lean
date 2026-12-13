module

public import CriticalCollapse.Proofs.RiiX2.R42B

@[expose] public section

namespace CriticalCollapse.RiiX2

open Set Filter

/-- Graph node RII-R42B (RII-MAIN-GAPS §2.2 L.68): at the allowed
endpoint v=v_C(u_in), the scalar closed interval is a singleton. Its
chosen within-domain derivative is zero for every function. -/
theorem riiR42b_singletonDerivative (F : ℝ → ℝ) (s : ℝ) :
    derivWithin F (Icc s s) s = 0 := by
  rw [Icc_self]
  apply derivWithin_zero_of_not_accPt
  intro h
  exact (finite_singleton s).not_infinite (Set.Infinite.of_accPt h)

/-- Graph node RII-R42B (RII-MAIN-GAPS §2.2 L.68 and §2.3 L.93): a
concrete obstruction to reading the full endpoint log identity as a literal
scalar derivWithin equality. At n=4, Λ=-4, u_in=-1 and v=v_C(-1),
f=1 and I=-161/64 satisfy scalar GF, but the two log-identity sides are
0 and -1. The manuscript's full-domain partial derivative may have a
different meaning; the scalar contract does not specify that extension. -/
theorem riiR42b_singletonCounterexample :
    curveU 4 (7 / 8) (-curveK 4 (7 / 8)) = -1 ∧
    ContDiffOn ℝ 1 (fun _ : ℝ => (1 : ℝ)) (Icc (-1 : ℝ) (-1)) ∧
    ContinuousOn (fun _ : ℝ => (-161 / 64 : ℝ)) (Icc (-1 : ℝ) (-1)) ∧
    (∀ u ∈ Icc (-1 : ℝ) (-1),
      derivWithin (fun _ : ℝ => (1 : ℝ)) (Icc (-1 : ℝ) (-1)) u =
        gfCoefficient (7 / 8) (regionAlpha (7 / 8))
          (fun _ => -161 / 64) (fun _ => 1) u * 1) ∧
    derivWithin (fun t => Real.log (sourceG 4 (7 / 8) (fun _ => -161 / 64)
      (-curveK 4 (7 / 8)) t)) (Icc (-1 : ℝ) (-1)) (-1) ≠
      (-4 : ℝ) / 4 * 1 * curveGamma 4 (regionAlpha (7 / 8)) (-1) * |(-1 : ℝ)| := by
  have hK : 0 < curveK 4 (7 / 8) := curveK_pos (by norm_num)
  refine ⟨?_, contDiffOn_const, continuousOn_const, ?_, ?_⟩
  · simp [curveU, abs_neg, abs_of_pos hK, ne_of_gt hK]
  · intro u hu
    have he : u = -1 := le_antisymm hu.2 hu.1
    subst u
    rw [riiR42b_singletonDerivative]
    norm_num [gfCoefficient, regionAlpha]
  · rw [riiR42b_singletonDerivative]
    norm_num [curveGamma]

/-- Graph node RII-R42B (§2.2 L.68–70): the literal within-domain GF
under the source C¹ assumption supplies the HasDerivWithinAt premise used
by the proved general-solution formula, even on a singleton. Thus the
formula needs no extra derivative-existence premise. -/
theorem riiR42b_GF_of_derivWithin {q α a s : ℝ} {I f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a s))
    (hGF : ∀ u ∈ Icc a s, derivWithin f (Icc a s) u =
      gfCoefficient q α I f u * f u) :
    ∀ u ∈ Icc a s, HasDerivWithinAt f
      (gfCoefficient q α I f u * f u) (Icc a s) u := by
  intro u hu
  rw [← hGF u hu]
  exact (hf.differentiableOn (by norm_num) u hu).hasDerivWithinAt

/-- Graph node RII-R42B (§2.2 L.68 and §2.3 L.93): the scalar singleton
obstruction persists at every negative curve endpoint, so shrinking u_in
does not repair it. Constant f=1 and I=-(q+α)/|u_in| satisfy literal GF;
the chosen log derivative remains zero and its claimed value is negative. -/
theorem riiR42b_singletonObstruction {Λ q v : ℝ}
    (hΛ : Λ < 0) (hv : v < 0) :
    let s := curveU |Λ| q v
    (∀ u ∈ Icc s s,
      derivWithin (fun _ : ℝ => (1 : ℝ)) (Icc s s) u =
        gfCoefficient q (regionAlpha q) (fun _ => -(q + regionAlpha q) / |s|)
          (fun _ => 1) u * 1) ∧
    derivWithin (fun t => Real.log (sourceG |Λ| q
      (fun _ => -(q + regionAlpha q) / |s|) v t)) (Icc s s) s ≠
      Λ / 4 * 1 * curveGamma |Λ| (regionAlpha q) s * |s| := by
  dsimp only
  have hL : 0 < |Λ| := abs_pos.mpr (ne_of_lt hΛ)
  have hs := curveU_neg (q := q) hL hv
  have habs : 0 < |curveU |Λ| q v| := abs_pos.mpr (ne_of_lt hs)
  refine ⟨?_, ?_⟩
  · intro u hu
    have he : u = curveU |Λ| q v := le_antisymm hu.2 hu.1
    subst u
    rw [riiR42b_singletonDerivative]
    unfold gfCoefficient
    simp only [sub_self, zero_mul, mul_one]
    field_simp
    ring
  · rw [riiR42b_singletonDerivative]
    have hγ : 0 < curveGamma |Λ| (regionAlpha q) (curveU |Λ| q v) :=
      mul_pos (div_pos (by norm_num) hL) (Real.rpow_pos_of_pos habs _)
    have hneg : Λ / 4 * 1 * curveGamma |Λ| (regionAlpha q) (curveU |Λ| q v) *
        |curveU |Λ| q v| < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hγ) habs
    exact ne_of_gt hneg

end CriticalCollapse.RiiX2
