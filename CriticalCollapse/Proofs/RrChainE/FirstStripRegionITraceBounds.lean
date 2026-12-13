module

public import CriticalCollapse.Proofs.RrChainE.FirstStripMatchingPartials
public import CriticalCollapse.Proofs.RrChainE.FirstStripEnergyDomain

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set B0 Elem NCData RiiEps

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.6).
Transfer the scalar trace estimates in physical Region I coordinates
to the two inverse matching traces used in the first-strip energies. -/
theorem rr64c1_regionITraceBounds {n : ℕ} (hn : 4 ≤ n) {Λ eta : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    let a := c^2
    let theta := eta/(40*(n : ℝ))
    let d := 1+(a+1)/2-a*(a+1)
    ∃ U > 0, ∀ {uIn eps : ℝ}, uIn ∈ Ico (-U) 0 →
      0 < eps → eps ≤ 1/16 → eps < eps1 uIn → uIn < sourceConeCutoff eps →
      let v := vCurveEps c Λ eps
      let I := regionIEps uIn (uEps eps) c Λ eps
      let T := {p : ℝ × ℝ | p.1 ∈ Icc uIn (uEps eps) ∧
        v p.1 ≤ p.2 ∧ p.2 ≤ v (uEps eps)}
      let D := firstStripSourceDomain n Λ uIn eps
      let F := fun p : ℝ × ℝ => (p.1,b0vOfV n p.2)
      let t := fun x => -|v x|^(1/(2*(n : ℝ)))
      ∀ {phi phiE : ℝ × ℝ → ℝ} {CD Cp Cu : ℝ},
        DifferentiableOn ℝ phi (I ∪ T) → DifferentiableOn ℝ phiE (I ∪ T) →
        (∀ x ∈ Icc uIn (uEps eps),
          let q := (x,v x)
          let f := RiEps.scalarDifference phi phiE eps
          |partialU I f q| ≤ Cu*eps*|x|^(d-4*theta) ∧
          |partialV I f q| ≤ CD*eps*(|x|^(a+1)*|v x|^(-a)*|x/v x|^theta+
            |x|^(d-4*theta)) ∧
          |partialV I phiE q| ≤ Cp*|v x|^(-1/2 : ℝ)*|x|^(-1/2 : ℝ)) →
        ∀ p ∈ D,
          let b := Function.invFunOn t (Icc uIn (sourceConeCutoff eps)) p.2
          let s := Function.invFunOn t (Icc p.1 b)
          let J := fun y : ℝ => 2*(n : ℝ)*|y|^(2*(n : ℝ)*a)
          let pe := fun y => partialV D (phiE ∘ F) (s y,y)/J y
          let p₀ := fun y => partialV D (phi ∘ F) (s y,y)/J y
          let Q := fun q => partialU D (phiE ∘ F) q-(1-eps)*partialU D (phi ∘ F) q
          (∀ y ∈ Icc (t p.1) p.2,
            let w := |y|^(2*(n : ℝ))
            |pe y-(1-eps)*p₀ y| ≤ CD*eps*(|s y|^(a+1)*w^(-a)*(|s y|/w)^theta+
              |s y|^((3-a-2*a^2)/2-4*theta)) ∧
            |pe y| ≤ Cp*w^(-1/2 : ℝ)*|s y|^(-1/2 : ℝ)) ∧
          ∀ x ∈ Icc p.1 b, |Q (x,t x)| ≤ Cu*eps*|x|^(d-4*theta) := by
  intro c a theta d
  obtain ⟨U,hU,H⟩ := rr64c1_matchingDifferences hn hΛ
  refine ⟨U,hU,?_⟩
  intro uIn eps hu he he₁ heRange hIn v I T D F t phi phiE CD Cp Cu hf hfE hTrace
    p hp b s J pe p₀ Q
  have heLt := he₁.trans_lt (show (1/16 : ℝ) < 1 by norm_num)
  have hEnd : sourceConeCutoff eps < 0 := uEps_neg he
  obtain ⟨hub,hbEnd,hAt,_,_,_⟩ := rr64c1_energyDomain hn hΛ he heLt hIn p hp
  change t b = p.2 at hAt
  have hn₀ : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hcE : cEps c eps ≠ 0 :=
    mul_ne_zero (sub_pos.mpr heLt).ne' (b0Par_c_pos n hn).ne'
  have hbNeg := hbEnd.trans_lt hEnd
  have hxI : Icc p.1 b ⊆ Icc uIn (uEps eps) := Icc_subset_Icc hp.1 hbEnd
  have hZero : DifferentiableOn ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) (I ∪ T) := by
    fun_prop
  have hTransfer := H hu he he₁ heRange hZero hZero hf hfE
  refine ⟨?_,?_⟩
  · intro y hy w
    have hy' : y ∈ Icc (t p.1) (t b) := hAt.symm ▸ hy
    obtain ⟨htc,_,_,hs,_,_,_,_⟩ := rr64c1_matchingGeometry (n := n) hΛ hcE hn₀ hub hbNeg
    have hMono : MonotoneOn t (Icc p.1 b) := by
      intro x _ z hz hxz
      exact (rr64c1_matchingGeometry (n := n) hΛ hcE hn₀ hxz (hz.2.trans_lt hbNeg)).2.2.1
    have hyImage : y ∈ t '' Icc p.1 b := by
      rwa [htc.continuousOn.image_Icc_of_monotoneOn hub hMono]
    have hSy : t (s y) = y := Function.invFunOn_eq hyImage
    have hW : w = |v (s y)| := by
      dsimp only [w]
      conv_lhs => rw [← hSy]
      change |(-|v (s y)|^(1/(2*(n : ℝ))))|^(2*(n : ℝ)) = _
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ (by positivity), Real.rpow_one]
    obtain ⟨_,_,_,_,_,hDiff,hSlope⟩ := hTransfer (s y) (hxI (hs hy'))
    change partialV D (phiE ∘ F) (s y,t (s y))/J (t (s y)) -
      (1-eps)*(partialV D (phi ∘ F) (s y,t (s y))/J (t (s y))) = _ at hDiff
    change partialV D (phiE ∘ F) (s y,t (s y))/J (t (s y)) = _ at hSlope
    rw [hSy] at hDiff hSlope
    obtain ⟨_,hD,hP⟩ := hTrace (s y) (hxI (hs hy'))
    have hd : d = (3-a-2*a^2)/2 := by dsimp only [d]; ring
    rw [hW,← abs_div,← hd]
    exact ⟨by simpa only [pe,p₀,hDiff] using hD,by simpa only [pe,hSlope] using hP⟩
  · intro x hx
    obtain ⟨_,_,_,_,hDiff,_,_⟩ := hTransfer x (hxI hx)
    change Q (x,t x) = _ at hDiff
    rw [hDiff]
    exact (hTrace x (hxI hx)).1

end CriticalCollapse.RrChainE
