module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FrozenDefinitions
public import CriticalCollapse.Proofs.Rrx294.StripPointwise

@[expose] public section

namespace CriticalCollapse.Cond

open Set Rrx294

/-- The landed strip estimates in the renormalized coordinate imply the
mixed physical and renormalized weights printed in Step 4. -/
theorem regionIIEpsilonPart2_frozenPointwise
    {n : ℕ} (hn : 4 ≤ n) {uIn uEps VEps c CG CJ C : ℝ}
    (hCG : 0 < CG) (hGC : CG ≤ C) (hJC : CJ ≤ C)
    {tildeV : ℝ → ℝ} {Ω2Tε rTε φTε : ℝ × ℝ → ℝ}
    (hW : ∀ V ∈ Icc VEps 0, |tildeV V| ≤ |V|)
    (hMap : MapsTo tildeV (Icc VEps 0) (Icc (tildeV VEps) 0)) :
    let N : ℝ := n
    let S2V := strip2 uIn uEps VEps
    let S2T := strip2 uIn uEps (tildeV VEps)
    (∀ p ∈ S2T,
      let u := p.1
      let W := p.2
      let q := p
      let γTε := lapseGamma S2T Ω2Tε rTε
      let lΩTε : ℝ × ℝ → ℝ := fun q' => Real.log (Ω2Tε q')
      CG⁻¹ * (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1)) ≤ partialV S2T rTε q ∧
      partialV S2T rTε q ≤ CG * (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1)) ∧
      CG⁻¹ * (|u| ^ (c ^ 2) / (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1))) ≤ γTε q ∧
      γTε q ≤ CG * (|u| ^ (c ^ 2) / (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1))) ∧
      CG⁻¹ * |u| ^ (c ^ 2) ≤ Ω2Tε q ∧ Ω2Tε q ≤ CG * |u| ^ (c ^ 2) ∧
      |partialV S2T φTε q| ≤ CG * (|u| ^ (c ^ 2 + 1) + |W| ^ (N - 1) * |u| ^ (-(1 / 2) : ℝ)) ∧
      |partialV S2T lΩTε q| ≤
        CG * (|u| ^ (c ^ 2 + 1) + |W| ^ (N - 1 - N / (c ^ 2 + 2))) ∧
      |partialV S2T (partialV S2T rTε) q| ≤
        CG * (|u| ^ (2 * c ^ 2 + 3) + |u| ^ (c ^ 2 + 2) * |W| ^ (N - 1 - N / (c ^ 2 + 2)) +
          |W| ^ (2 * N - 2)) ∧
      |partialV S2T (partialV S2T φTε) q| ≤
        CG * (|u| ^ (2 * c ^ 2 + 2) + |W| ^ (N - 2) * |u| ^ (-(1 / 2) : ℝ)) ∧
      |partialV S2T (partialV S2T lΩTε) q| ≤
        CG * (|u| ^ (2 * c ^ 2 + 2) + |W| ^ (N - 2 - N / (c ^ 2 + 2))) ∧
      |partialV S2T (partialV S2T (partialV S2T rTε)) q| ≤
        CG * (|u| ^ (3 * c ^ 2 + 4) + |u| ^ (c ^ 2 + 2) * |W| ^ (N - 2 - N / (c ^ 2 + 2)) +
          |W| ^ (2 * N - 3)) ∧
      |partialV S2T (partialV S2T (partialV S2T φTε)) q| ≤
        CG * (|u| ^ (3 * c ^ 2 + 3) + |W| ^ (N - 3) * |u| ^ (-(1 / 2) : ℝ) +
          |W| ^ (N - 2 - N / (c ^ 2 + 2)) * |u| ^ (c ^ 2 + 1))) →
    (∀ p ∈ S2T,
      let u := p.1
      let W := p.2
      let q := p
      let lΩTε : ℝ × ℝ → ℝ := fun q' => Real.log (Ω2Tε q')
      |partialV S2T (partialV S2T (partialV S2T lΩTε)) q| ≤
        CJ * |uEps| ^ (-(1 / (4 * N - 2))) *
          (|u| ^ (3 * c ^ 2 + 3) + |W| ^ (N - 2 - N / (c ^ 2 + 2)) +
            |W| ^ (N - 3) * |uEps| ^ (-(1 / 2) : ℝ)) ∧
      |partialV S2T (partialV S2T (partialV S2T (partialV S2T rTε))) q| ≤
        CJ * |uEps| ^ (-(1 / (4 * N - 2))) *
          (|u| ^ (4 * c ^ 2 + 5) +
            |u| ^ (c ^ 2 + 2) * |W| ^ (N - 2 - N / (c ^ 2 + 2)) +
            |W| ^ (N - 3) +
            (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1)) * |W| ^ (N - 3) *
              |uEps| ^ (-(1 / 2) : ℝ))) →
    (∀ p ∈ S2V,
            let u := p.1
            let V := p.2
            let W := tildeV V
            let q : ℝ × ℝ := (u, W)
            let γTε := lapseGamma S2T Ω2Tε rTε
            let lΩTε : ℝ × ℝ → ℝ := fun q' => Real.log (Ω2Tε q')
            C⁻¹ * (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1)) ≤ partialV S2T rTε q ∧
            partialV S2T rTε q ≤ C * (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1)) ∧
            C⁻¹ * (|u| ^ (c ^ 2) / (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1))) ≤ γTε q ∧
            γTε q ≤ C * (|u| ^ (c ^ 2) / (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1))) ∧
            C⁻¹ * |u| ^ (c ^ 2) ≤ Ω2Tε q ∧ Ω2Tε q ≤ C * |u| ^ (c ^ 2) ∧
            |partialV S2T φTε q| ≤ C * (|u| ^ (c ^ 2 + 1) + |W| ^ (N - 1) * |u| ^ (-(1 / 2) : ℝ)) ∧
            |partialV S2T lΩTε q| ≤
              C * (|u| ^ (c ^ 2 + 1) + |W| ^ (N - 1 - N / (c ^ 2 + 2))) ∧
            |partialV S2T (partialV S2T rTε) q| ≤
              C * (|u| ^ (2 * c ^ 2 + 3) + |u| ^ (c ^ 2 + 2) * |W| ^ (N - 1 - N / (c ^ 2 + 2)) +
                |W| ^ (2 * N - 2)) ∧
            |partialV S2T (partialV S2T φTε) q| ≤
              C * (|u| ^ (2 * c ^ 2 + 2) + |V| ^ (N - 2) * |u| ^ (-(1 / 2) : ℝ)) ∧
            |partialV S2T (partialV S2T lΩTε) q| ≤
              C * (|u| ^ (2 * c ^ 2 + 2) + |V| ^ (N - 2 - N / (c ^ 2 + 2))) ∧
            |partialV S2T (partialV S2T (partialV S2T rTε)) q| ≤
              C * (|u| ^ (3 * c ^ 2 + 4) + |u| ^ (c ^ 2 + 2) * |V| ^ (N - 2 - N / (c ^ 2 + 2)) +
                |V| ^ (2 * N - 3)) ∧
            |partialV S2T (partialV S2T (partialV S2T φTε)) q| ≤
              C * (|u| ^ (3 * c ^ 2 + 3) + |V| ^ (N - 3) * |u| ^ (-(1 / 2) : ℝ) +
                |V| ^ (N - 2 - N / (c ^ 2 + 2)) * |u| ^ (c ^ 2 + 1)) ∧
            |partialV S2T (partialV S2T (partialV S2T lΩTε)) q| ≤
              C * |uEps| ^ (-(1 / (4 * N - 2))) *
                (|u| ^ (3 * c ^ 2 + 3) + |W| ^ (N - 2 - N / (c ^ 2 + 2)) +
                  |W| ^ (N - 3) * |uEps| ^ (-(1 / 2) : ℝ)) ∧
            |partialV S2T (partialV S2T (partialV S2T (partialV S2T rTε))) q| ≤
              C * |uEps| ^ (-(1 / (4 * N - 2))) *
                (|u| ^ (4 * c ^ 2 + 5) +
                  |u| ^ (c ^ 2 + 2) * |W| ^ (N - 2 - N / (c ^ 2 + 2)) +
                  |W| ^ (N - 3) +
                  (|u| ^ (c ^ 2 + 2) + |W| ^ (2 * N - 1)) * |W| ^ (N - 3) *
                    |uEps| ^ (-(1 / 2) : ℝ))) := by
  intro N S2V S2T hGeo hJ p hp u V W q γTε lΩTε
  have hWV := hW V hp.2.2
  have hMem : q ∈ S2T := by
    change uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ tildeV VEps ≤ tildeV p.2 ∧ tildeV p.2 ≤ 0
    exact ⟨hp.1,hp.2.1,hMap hp.2.2⟩
  have hn' : (4 : ℝ) ≤ N := by
    change (4 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hDen : 0 < c ^ 2 + 2 := by positivity
  have hRatio : N / (c ^ 2 + 2) ≤ N / 2 := by
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
    nlinarith only [sq_nonneg c]
  have hp₁ : 0 ≤ N - 2 := by linarith
  have hp₂ : 0 ≤ N - 2 - N / (c ^ 2 + 2) := by linarith
  have hp₃ : 0 ≤ 2 * N - 3 := by linarith
  have hp₄ : 0 ≤ N - 3 := by linarith
  have hC : 0 < C := hCG.trans_le hGC
  have hInv : C⁻¹ ≤ CG⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hCG hGC
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩ := hGeo q hMem
  obtain ⟨j1,j2⟩ := hJ q hMem
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right hInv (by positivity)).trans g1
  · exact g2.trans (mul_le_mul_of_nonneg_right hGC (by positivity))
  · exact (mul_le_mul_of_nonneg_right hInv (by positivity)).trans g3
  · exact g4.trans (mul_le_mul_of_nonneg_right hGC (by positivity))
  · exact (mul_le_mul_of_nonneg_right hInv (by positivity)).trans g5
  · exact g6.trans (mul_le_mul_of_nonneg_right hGC (by positivity))
  · exact g7.trans (mul_le_mul_of_nonneg_right hGC (by positivity))
  · exact g8.trans (mul_le_mul_of_nonneg_right hGC (by positivity))
  · exact g9.trans (mul_le_mul_of_nonneg_right hGC (by positivity))
  · refine g10.trans ?_
    gcongr
  · refine g11.trans ?_
    gcongr
  · refine g12.trans ?_
    gcongr
  · refine g13.trans ?_
    gcongr
  · exact j1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hJC (by positivity)) (by positivity))
  · exact j2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hJC (by positivity)) (by positivity))

end CriticalCollapse.Cond

#print axioms CriticalCollapse.Cond.regionIIEpsilonPart2_frozenPointwise
