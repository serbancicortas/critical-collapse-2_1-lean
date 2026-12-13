module

public import CriticalCollapse.Proofs.BnChainC.DirectionalClosure

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set Bnc181 GGGou2

/-- Graph node BNC-08#step-4: assemble
scalar transport, all eight third scalar words, the squared-lapse
second row and the third logarithmic lapse transport on the actual
closed polygons. Only lower rows, the xi-heavy third rows and the
near-centre starting rows enter; every constant precedes epsilon. -/
theorem bnc08_step4_on_polygon
    {Λ a δ m C A L : ℝ} {J : Set ℝ} {c X : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hleft : ∀ ε ∈ J, a < c ε) (hright : ∀ ε ∈ J, c ε < X ε)
    (hspan : ∀ ε ∈ J, X ε-a ≤ L)
    (hs : ∀ ε ∈ J, IsDoubleNullSolution 3 Λ (bnc04Domain a (c ε) (X ε)) (Ω ε) (r ε) (φ ε))
    (hrad : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), m*(p.2-p.1) ≤ r ε p)
    (hR : ∀ ε ∈ J, ∀ w : List Bool, w.length ≤ 3 →
      ∀ p ∈ bnc04Domain a (c ε) (X ε), |wordPartial (bnc04Domain a (c ε) (X ε)) w (r ε) p| ≤ C)
    (hP : ∀ ε ∈ J, ∀ w : List Bool, w.length ≤ 2 →
      ∀ p ∈ bnc04Domain a (c ε) (X ε), |wordPartial (bnc04Domain a (c ε) (X ε)) w (φ ε) p| ≤ C)
    (hXi : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), ∀ i ≤ 1, ∀ j, i+j ≤ 3 →
      |((partialU (bnc04Domain a (c ε) (X ε)))^[i]
        ((partialV (bnc04Domain a (c ε) (X ε)))^[j] (φ ε))) p| ≤ C)
    (hLow : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      |Ω ε p| ≤ C ∧ |partialU (bnc04Domain a (c ε) (X ε)) (fun q => Real.log (Ω ε q)) p| ≤ C ∧
      |partialU (bnc04Domain a (c ε) (X ε))
        (partialU (bnc04Domain a (c ε) (X ε)) (fun q => Real.log (Ω ε q))) p| ≤ C)
    (hnear : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), p.2-p.1 ≤ δ →
      |wordPartial (bnc04Domain a (c ε) (X ε)) [true,true,false] (φ ε) p| ≤ A ∧
      |wordPartial (bnc04Domain a (c ε) (X ε)) [true,true,true] (φ ε) p| ≤ A ∧
      |wordPartial (bnc04Domain a (c ε) (X ε)) [true,true,true] (fun q => Real.log (Ω ε q)) p| ≤ A) :
    ∃ B > 0, ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      (∀ w : List Bool, w.length ≤ 3 →
        |wordPartial (bnc04Domain a (c ε) (X ε)) w (φ ε) p| ≤ B) ∧
      |wordPartial (bnc04Domain a (c ε) (X ε)) [true,true,true]
        (fun q => Real.log (Ω ε q)) p| ≤ B := by
  have scalar := bnc08_third_scalar_on_polygon hδ hm hC hA hleft hspan hs hrad hR hP
    (fun ε hε p hp hn => (hnear ε hε p hp hn).2.1)
  have mixed := bnc08_scalar_uuv_on_polygon hδ hm hC hA hs hrad
    (fun ε hε w hw => hR ε hε w (hw.trans (by norm_num))) hP
    (fun ε hε p hp hn => (hnear ε hε p hp hn).1)
  let T := max C (max (max A (3*C^2/(m*δ)))
    (max A (gronwallBound A ((max C (3*C^2/(m*δ)))/(2*(m*δ)))
      (13*(max C (3*C^2/(m*δ)))^2/(2*(m*δ))) L)))
  have hCT : C ≤ T := le_max_left _ _
  have hMT : max A (3*C^2/(m*δ)) ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hST : max A (gronwallBound A ((max C (3*C^2/(m*δ)))/(2*(m*δ)))
      (13*(max C (3*C^2/(m*δ)))^2/(2*(m*δ))) L) ≤ T :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hT : 0 ≤ T := hC.trans hCT
  have allP : ∀ ε ∈ J, ∀ w : List Bool, w.length ≤ 3 →
      ∀ p ∈ bnc04Domain a (c ε) (X ε), |wordPartial (bnc04Domain a (c ε) (X ε)) w (φ ε) p| ≤ T := by
    intro ε hε
    apply bn05f_words_of_canonical (hs ε hε).2.1
      (BnChainB.bncdU1_polygon_geometry (hleft ε hε) (hright ε hε)).1 (hs ε hε).2.2.2.2.1
    intro i j hij p hp
    by_cases hi : i ≤ 1
    · exact (hXi ε hε p hp i hi j hij).trans hCT
    by_cases hi2 : i=2
    · subst i
      have hj : j ≤ 1 := by omega
      interval_cases j
      · exact (hP ε hε [true,true] (by simp) p hp).trans hCT
      · exact (mixed.2 ε hε p hp).trans hMT
    · have hi3 : i=3 := by omega
      have hj0 : j=0 := by omega
      subst i; subst j
      exact (scalar.2 ε hε p hp).trans hST
  let M := max T (C^3+C^2)
  have hTM : T ≤ M := le_max_left _ _
  have hM : 0 ≤ M := hT.trans hTM
  have lapse := bnc08_third_lapse_on_polygon hδ hm hM hA hleft hspan hs hrad
    (fun ε hε w hw p hp => (allP ε hε w hw p hp).trans hTM)
    (fun ε hε p hp => (bnc08_lapse_uu_bound hC (hs ε hε) hp
      (hLow ε hε p hp).1 (hLow ε hε p hp).2.1 (hLow ε hε p hp).2.2).trans (le_max_right _ _))
    (fun ε hε p hp hn => (hnear ε hε p hp hn).2.2)
  let W := max A (A+(4*M^2+|Λ|/2*M)*L)
  let B := 1+T+W
  have hW : 0 ≤ W := lapse.1
  have hTB : T ≤ B := by dsimp [B]; linarith
  have hWB : W ≤ B := by dsimp [B]; linarith
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro ε hε p hp
  exact ⟨fun w hw => (allP ε hε w hw p hp).trans hTB,
    (lapse.2 ε hε p hp).trans hWB⟩

end CriticalCollapse.BnChainC
