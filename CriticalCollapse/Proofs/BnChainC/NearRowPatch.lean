module

public import CriticalCollapse.Proofs.BnChainC.SecondInterpolation
public import CriticalCollapse.Proofs.BnChainC.DirectionalClosure

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set Bnc181 GGGou2

/-- Graph nodes BNC-D and BN-05f (BNCD-CLOSE §1.3): patch xi-heavy rows supplied only off N with
the top near-centre words. Intermediate second rows are derived from
first and third jets by a segment of length delta/2 inside N. The
positive width is shrunk once before epsilon is selected. -/
theorem bn05f_patch_xi_rows
    {a δ C A : ℝ} {J : Set ℝ} {c X : ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hA : 0 ≤ A)
    (hD : ∀ ε ∈ J, UniqueDiffOn ℝ (bnc04Domain a (c ε) (X ε)))
    (hcl : ∀ ε ∈ J, bnc04Domain a (c ε) (X ε) ⊆ closure (interior (bnc04Domain a (c ε) (X ε))))
    (hf : ∀ ε ∈ J, ContDiffOn ℝ 3 (f ε) (bnc04Domain a (c ε) (X ε)))
    (hwidth : ∀ ε ∈ J, c ε+δ ≤ X ε)
    (hfirst : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      |f ε p| ≤ C ∧ |partialU (bnc04Domain a (c ε) (X ε)) (f ε) p| ≤ C ∧
      |partialV (bnc04Domain a (c ε) (X ε)) (f ε) p| ≤ C)
    (haway : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), δ/2 ≤ p.2-p.1 →
      ∀ i ≤ 1, ∀ j, i+j ≤ 3 →
        |((partialU (bnc04Domain a (c ε) (X ε)))^[i]
          ((partialV (bnc04Domain a (c ε) (X ε)))^[j] (f ε))) p| ≤ C)
    (hnear : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), p.2-p.1 ≤ δ →
      ∀ w : List Bool, w.length=3 →
        |wordPartial (bnc04Domain a (c ε) (X ε)) w (f ε) p| ≤ A) :
    ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), ∀ i ≤ 1, ∀ j, i+j ≤ 3 →
      |((partialU (bnc04Domain a (c ε) (X ε)))^[i]
        ((partialV (bnc04Domain a (c ε) (X ε)))^[j] (f ε))) p| ≤
          max C (max A (2*C/(δ/2)+A*(δ/2))) := by
  intro ε hε p hp i hi j hij
  by_cases ha : δ/2 ≤ p.2-p.1
  · exact (haway ε hε p hp ha i hi j hij).trans (le_max_left _ _)
  have hpnear : p.2-p.1 ≤ δ := by linarith
  let D := bnc04Domain a (c ε) (X ε)
  have hseg : MapsTo (fun t : ℝ => (p.1,t)) (Icc p.2 (p.2+δ/2)) D := by
    intro t ht
    exact ⟨hp.1,hp.2.1,hp.2.2.1.trans ht.1,by linarith [ht.2,hp.2.1,hwidth ε hε]⟩
  have hsegNear (t : ℝ) (ht : t ∈ Icc p.2 (p.2+δ/2)) : t-p.1 ≤ δ := by linarith [ht.2]
  have hseconds : |partialV D (partialV D (f ε)) p| ≤ 2*C/(δ/2)+A*(δ/2) ∧
      |partialU D (partialV D (f ε)) p| ≤ 2*C/(δ/2)+A*(δ/2) := by
    constructor
    · exact bn05f_vertical_intermediate_jet (hD ε hε) (by linarith) hA (hf ε hε) hseg
        (fun t ht => (hfirst ε hε _ (hseg ht)).2.2)
        (fun t ht => hnear ε hε _ (hseg ht) (hsegNear t ht) [false,false,false] rfl)
    · have he := wordPartial_eq_canonical (hD ε hε) (hcl ε hε) [false,true]
        (hf ε hε) (by simp) hp
      have he' : partialV D (partialU D (f ε)) p=partialU D (partialV D (f ε)) p := by
        simpa [wordPartial,Function.iterate_succ_apply,D] using he
      rw [← he']
      exact bn05f_mixed_intermediate_jet (hD ε hε) (by linarith) hA (hf ε hε) hseg
        (fun t ht => (hfirst ε hε _ (hseg ht)).2.1)
        (fun t ht => hnear ε hε _ (hseg ht) (hsegNear t ht) [false,false,true] rfl)
  have hC' : C ≤ max C (max A (2*C/(δ/2)+A*(δ/2))) := le_max_left _ _
  have hA' : A ≤ max C (max A (2*C/(δ/2)+A*(δ/2))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hB' : 2*C/(δ/2)+A*(δ/2) ≤ max C (max A (2*C/(δ/2)+A*(δ/2))) :=
    (le_max_right _ _).trans (le_max_right _ _)
  interval_cases i
  · have hj : j ≤ 3 := by omega
    interval_cases j
    · exact (hfirst ε hε p hp).1.trans hC'
    · exact (hfirst ε hε p hp).2.2.trans hC'
    · exact hseconds.1.trans hB'
    · exact (hnear ε hε p hp hpnear [false,false,false] rfl).trans hA'
  · have hj : j ≤ 2 := by omega
    interval_cases j
    · exact (hfirst ε hε p hp).2.1.trans hC'
    · exact hseconds.2.trans hB'
    · exact (hnear ε hε p hp hpnear [true,false,false] rfl).trans hA'

end CriticalCollapse.BnChainC
