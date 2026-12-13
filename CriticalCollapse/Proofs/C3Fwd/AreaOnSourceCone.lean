module

public import CriticalCollapse.Proofs.C3Fwd.AreaTraceTransfer
public import CriticalCollapse.Proofs.C3Fwd.ExactC3
public import CriticalCollapse.Proofs.MgEndA.RadiusBase
public import CriticalCollapse.Proofs.Reg41b.Geometry

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set B0 Elem CextO MeasureTheory
open scoped ENNReal

/-- H4-AREA chart transfer (H4-CHECK L250–273) on the actual
characteristic cone. The two trace estimates are used on their own
within-interval domains. The full source solution and exterior-radius
positivity give the common positive area chart and the smooth part
containing the centre. -/
theorem h4Area_transfer_on_source_cone {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 ε κ : ℝ} (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
    (hε : 0 < ε) (hu : uEps ε ∈ Ico uIn 0)
    (hshape : uEps ε < b0vC n Λ (uEps ε))
    {Ω r φ : ℝ × ℝ → ℝ}
    (hB0Sol :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (MgEndA.paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2)
    (hB0Extpos : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2))
    (hLeft : let a := b0VC n Λ (uEps ε)
      ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ Ico a 0,
        |iteratedDerivWithin 4 (fun W => φ (uEps ε,W)) (Icc a 0) V| ≤
          C*(1+|V|^(forwardHolderExponent n-1)))
    (hRight : ContDiffOn ℝ 4 (fun V => φ (uEps ε,V)) (Icc 0 V0)) :
    let R := forwardRadius r V0 ε
    let d := forwardDatum n r φ V0 ε
    let J := Icc 0 R
    MemIntervalW4p 2 R d ∧
    (∀ j : ℕ, j ≤ 4 → IntegrableOn (fun ρ => (1+ρ^2)^j*(iteratedDerivWithin j d J ρ)^2*ρ) J) ∧
    (ContDiffOn ℝ 3 d J ∧ ∃ K : ℝ, ∀ x ∈ J, ∀ y ∈ J,
      |iteratedDerivWithin 3 d J x-iteratedDerivWithin 3 d J y| ≤ K*|x-y|^forwardHolderExponent n) ∧
    (n=4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ forwardConeInterval n V0 ε,
      |iteratedDerivWithin 4 (fun W => φ (uEps ε,W)) (forwardConeInterval n V0 ε) V| ≤
        C*(1+|V|^(-(9/23:ℝ)))) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) d (Ico 0 (r (uEps ε,0))) ∧
    (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 → MemLp (iteratedDerivWithin 4 d J)
      (ENNReal.ofReal p) (volume.restrict J)) := by
  let u := uEps ε
  let I := Ico (b0VGamma n u) 0
  let g := fun V : ℝ => (u,-(-V)^(2*n))
  have hn1 : 1 ≤ n := by omega
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by dsimp only [g]; fun_prop
  have hgV : ∀ V ∈ I, -(-V)^(2*n) = b0vOfV n V := by
    intro V hV
    simp only [b0vOfV,abs_of_neg hV.2]
    rw [show 2*(n:ℝ) = ((2*n:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hgmap : MapsTo g I (b0D uIn) := by
    intro V hV
    change uIn ≤ u ∧ u ≤ -(-V)^(2*n) ∧ -(-V)^(2*n) < 0
    rw [hgV V hV]
    refine ⟨hu.1,?_,b0vOfV_neg hV.2⟩
    apply (b0Vchart_le_iff hn1 hu.2 (b0vOfV_neg hV.2)).1
    rw [b0Vchart_b0vOfV hn1 hV.2]
    exact hV.1
  have hinv (V) (hV : V ∈ I) : toUV n (g V) = (u,V) := by
    refine Prod.ext rfl ?_
    change b0Vchart n (-(-V)^(2*n)) = V
    rw [hgV V hV,b0Vchart_b0vOfV hn1 hV.2]
  have hrs : ContDiffOn ℝ (⊤ : ℕ∞) (fun V => r (u,V)) I :=
    ((contDiffOn_infty.mpr (fun k => (hB0Sol.2.1 k).2.1)).comp hg.contDiffOn hgmap).congr
      (fun V hV => congrArg r (hinv V hV).symm)
  have hφs : ContDiffOn ℝ (⊤ : ℕ∞) (fun V => φ (u,V)) I :=
    ((contDiffOn_infty.mpr (fun k => (hB0Sol.2.1 k).2.2)).comp hg.contDiffOn hgmap).congr
      (fun V hV => congrArg φ (hinv V hV).symm)
  have hrad := MgEndA.mgAppData_radiusV_of_inputs hn hΛ huIn hV0 hB0Sol hB0Extpos hε hu
  have hmap : MapsTo (fun V => (u,V)) (forwardConeInterval n V0 ε) (b0P n uIn V0) :=
    fun _ hV => ⟨hu.1,hu.2,hV.1,hV.2⟩
  have hφ := hB0Sol.1.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hRight4 := hRight.continuousOn_iteratedDerivWithin (m := 4)
    (by norm_num) (uniqueDiffOn_Icc hV0)
  have hRightBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ Ioc 0 V0,
      |iteratedDerivWithin 4 (fun W => φ (u,W)) (Icc 0 V0) V| ≤ C := by
    obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hRight4.norm
    exact ⟨max C 0,le_max_right _ _,fun V hv => (hC ⟨V,⟨hv.1.le,hv.2⟩,rfl⟩).trans
      (le_max_left _ _)⟩
  have hAxis : b0VGamma n u ≤ b0VC n Λ u :=
    (b0Vchart_le_iff hn1 hu.2 (b0vC_neg n hΛ hu.2)).2 hshape.le
  obtain ⟨h3,hHolder,hAC,hLp,_,hWeight,hp,h4,hSmooth⟩ :=
    h4Area_of_trace_inputs hε hV0 hrad.2.1 hrad.2.2.2.1
      (fun V hV => (hrad.2.2.1 V hV).2) hφ hRight (b0VC n Λ u)
      (b0Vchart_neg (b0vC_neg n hΛ hu.2)) hAxis hLeft hRightBound hrs hφs
  refine ⟨⟨hAC,?_⟩,hWeight,⟨h3,hHolder⟩,h4,hSmooth,fun _ => hp⟩
  simpa only [ENNReal.ofReal_ofNat] using hLp

end CriticalCollapse.C3Fwd
