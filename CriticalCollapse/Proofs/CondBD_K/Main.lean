module

public import CriticalCollapse.Proofs.Skel.BD_K
public import CriticalCollapse.Proofs.Skel.RIIE1_BD
import CriticalCollapse.Proofs.BdFam.KFamilies
import CriticalCollapse.Proofs.BdSmall2.BdSmall

public section

namespace CriticalCollapse.Cond

open B0 Elem NCData

set_option linter.unusedVariables false in
/-- The fixed BD-K contract includes the RIIE1-BD estimate at the paired seam as
a local premise. The global predecessor argument is retained for instantiation. -/
theorem BD_K_of_skel (h_RIIE1_BD : Skel.RIIE1_BD) : Skel.BD_K := by
  intro n hn Λ hΛ η hη KV hKV κ₂ hκ₂ C₄ hC₄ C₆ hC₆ C₈ hC₈ c E
    ε hε uIn huIn V₀ _ Ωb rb φb DB Dv Ω r φ I vε Vε χ Wε
    D₁ D₂ Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ hWε hWidth hRatio f f₂ diff
    hSeam hDec hSlope hAtZero u hu
  have hε16 : ε ≤ 1 / 16 := hε.2.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := hε16.trans (by norm_num)
  have hcut1 : ε ≤ BdSmall2.epsBarSup (1 / (2 * (n : ℝ))) (KV ^ (1 / 2 : ℝ)) :=
    (hε.2.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcut2 : ε ≤ BdSmall2.epsBarSup (η / (200 * (n : ℝ))) (C₈ * KV) :=
    (hε.2.trans (min_le_right _ _)).trans (min_le_right _ _)
  have huε : uEps ε < 0 := uEps_neg hε.1
  have hu0 : u < 0 := hu.2.trans_lt huε
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_neg hu0]
    linarith only [hu.1, huIn.1]
  have hcε : cEps c ε ≠ 0 := by
    change (1 - ε) * b0c n ≠ 0
    exact mul_ne_zero (by linarith only [hε16]) (b0Par_c_pos n hn).ne'
  have hVε : Vε ≤ 0 := (b0Vchart_neg (vCurveEps_neg c Λ ε _ hΛ hcε huε)).le
  have hPaired (q : BdFam.KFamily) :
      |diff q u Vε Wε| ≤
        C₄ * ε * |u| ^ (-q.weight - η) + C₄ * ε * |Vε| * |u| ^ (-10 : ℝ) := by
    obtain ⟨hb, he, hbound⟩ := hSeam u hu q
    unfold diff
    rw [hb, he]
    convert hbound using 1
    ring
  exact BdFam.bdK_of_inputs hn hu0 hu1 hVε hWε hε.1 hε1 hη.1 hη.2
    hKV hκ₂ hC₄.le hC₆ hC₈ hWidth hRatio (hDec u hu) (hSlope u hu)
    (hAtZero u hu) hPaired hcut1 hcut2

end CriticalCollapse.Cond
