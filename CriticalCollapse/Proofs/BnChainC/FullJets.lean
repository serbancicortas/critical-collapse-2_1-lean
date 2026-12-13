module

public import CriticalCollapse.Proofs.BnChainC.CanonicalCompletion
public import CriticalCollapse.Proofs.BnChainC.Step4Assembly
public import CriticalCollapse.Proofs.BnChainC.LapseBoundTransfer

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set Bnc181 CentreExt GGGou2

/-- Graph nodes BNC-08#steps-1-3, BNC-08#step-4 and BN-05f
: complete analytic closure on the actual
closed source polygons. The original xi-heavy rows and near-centre
rows imply every ordered jet through order three of all three fields.
The radius mixed row, all lower words, both scalar transports, both
lapse transports and the log-to-lapse conversion are derived here.
These analytic input rows still require actual graph instantiation. -/
theorem bn05f_all_jets_on_polygon
    {Λ a δ m C A L : ℝ} {J : Set ℝ} {c X : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (hC : 0 ≤ C) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hleft : ∀ ε ∈ J, a < c ε) (hright : ∀ ε ∈ J, c ε < X ε)
    (hspan : ∀ ε ∈ J, X ε-a ≤ L)
    (hs : ∀ ε ∈ J, IsDoubleNullSolution 3 Λ (bnc04Domain a (c ε) (X ε)) (Ω ε) (r ε) (φ ε))
    (hnorm : ∀ ε ∈ J, Model2.IsCenterNormalized (centreTriangle a (c ε)) (r ε))
    (hΩ : ∀ ε ∈ J, ∀ t ∈ Icc a (c ε), Ω ε (t,t)=1)
    (hrad : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), m*(p.2-p.1) ≤ r ε p)
    (hXi : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
      ∀ i ≤ 1, ∀ j, i+j ≤ 3 →
        |((partialU (bnc04Domain a (c ε) (X ε)))^[i]
          ((partialV (bnc04Domain a (c ε) (X ε)))^[j] f)) p| ≤ C)
    (hnear : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), p.2-p.1 ≤ δ →
      |wordPartial (bnc04Domain a (c ε) (X ε)) [true,true] (φ ε) p| ≤ A ∧
      (∀ w : List Bool, w.length=3 →
        |wordPartial (bnc04Domain a (c ε) (X ε)) w (φ ε) p| ≤ A ∧
        |wordPartial (bnc04Domain a (c ε) (X ε)) w (fun q => Real.log (Ω ε q)) p| ≤ A)) :
    ∃ B > 0, ∀ ε ∈ J, ∀ w : List Bool, w.length ≤ 3 →
      ∀ p ∈ bnc04Domain a (c ε) (X ε),
        |wordPartial (bnc04Domain a (c ε) (X ε)) w (Ω ε) p| ≤ B ∧
        |wordPartial (bnc04Domain a (c ε) (X ε)) w (r ε) p| ≤ B ∧
        |wordPartial (bnc04Domain a (c ε) (X ε)) w (φ ε) p| ≤ B := by
  have lower := bnc08_steps13_on_polygon hδ hm hC hA hL hleft hright hspan hs hnorm hΩ hrad
    (fun ε hε p hp => by
      have H := hXi ε hε p hp
      exact ⟨H (r ε) (by simp) 0 (by omega) 0 (by omega),
        H (r ε) (by simp) 1 (by omega) 0 (by omega),H (r ε) (by simp) 0 (by omega) 1 (by omega),
        H (φ ε) (by simp) 1 (by omega) 0 (by omega),H (φ ε) (by simp) 0 (by omega) 1 (by omega),
        H (fun q => Real.log (Ω ε q)) (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inl True.intro)))
          1 (by omega) 0 (by omega),H (φ ε) (by simp) 1 (by omega) 1 (by omega),
        H (r ε) (by simp) 1 (by omega) 1 (by omega),H (Ω ε) (by simp) 1 (by omega) 0 (by omega)⟩)
    (fun ε hε p hp hn => (hnear ε hε p hp hn).1)
  obtain ⟨U,hU,lower⟩ := lower
  let R := max C (max U (max ((|Λ|)*C^2) U))
  have hCR : C ≤ R := le_max_left _ _
  have hUR : U ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRR : 0 ≤ R := hC.trans hCR
  have allR : ∀ ε ∈ J, ∀ w : List Bool, w.length ≤ 3 →
      ∀ p ∈ bnc04Domain a (c ε) (X ε), |wordPartial (bnc04Domain a (c ε) (X ε)) w (r ε) p| ≤ R := by
    intro ε hε
    exact bn05f_canonical_completion (hs ε hε).2.1
      (BnChainB.bncdU1_polygon_geometry (hleft ε hε) (hright ε hε)).1
      ((hs ε hε).2.2.2.1.of_le (by norm_num))
      (fun p hp => hXi ε hε p hp (r ε) (by simp))
      (fun p hp => (lower ε hε p hp).1)
      (fun p hp => bnc08_radius_uuv_bound hC (hs ε hε) hp
        (hXi ε hε p hp (r ε) (by simp) 0 (by omega) 0 (by omega))
        (hXi ε hε p hp (Ω ε) (by simp) 0 (by omega) 0 (by omega))
        (hXi ε hε p hp (r ε) (by simp) 1 (by omega) 0 (by omega))
        (hXi ε hε p hp (Ω ε) (by simp) 1 (by omega) 0 (by omega)))
      (fun p hp => (lower ε hε p hp).2.1)
  have allP2 : ∀ ε ∈ J, ∀ w : List Bool, w.length ≤ 2 →
      ∀ p ∈ bnc04Domain a (c ε) (X ε), |wordPartial (bnc04Domain a (c ε) (X ε)) w (φ ε) p| ≤ R := by
    intro ε hε w hw p hp
    exact (bn05f_second_completion (hs ε hε).2.1
      (BnChainB.bncdU1_polygon_geometry (hleft ε hε) (hright ε hε)).1
      (hs ε hε).2.2.2.2.1
      (fun p hp i hi j hij => hXi ε hε p hp (φ ε) (by simp) i hi j (by omega))
      (fun p hp => (lower ε hε p hp).2.2.1) w hw p hp).trans (max_le hCR hUR)
  obtain ⟨T,hT,top⟩ := bnc08_step4_on_polygon hδ hm hRR hA hleft hright hspan hs hrad allR allP2
    (fun ε hε p hp i hi j hij => (hXi ε hε p hp (φ ε) (by simp) i hi j hij).trans hCR)
    (fun ε hε p hp => ⟨
      (hXi ε hε p hp (Ω ε) (by simp) 0 (by omega) 0 (by omega)).trans hCR,
      (hXi ε hε p hp (fun q => Real.log (Ω ε q)) (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inl True.intro))) 1 (by omega) 0 (by omega)).trans hCR,
      (lower ε hε p hp).2.2.2.trans hUR⟩)
    (fun ε hε p hp hn => ⟨(hnear ε hε p hp hn).2 _ rfl |>.1,
      (hnear ε hε p hp hn).2 _ rfl |>.1,(hnear ε hε p hp hn).2 _ rfl |>.2⟩)
  let V := 2*R^2+|Λ|/2*R
  let W := max C (max U (max V T))
  have hW : 0 ≤ W := hC.trans (le_max_left _ _)
  have allW : ∀ ε ∈ J, ∀ w : List Bool, w.length ≤ 3 →
      ∀ p ∈ bnc04Domain a (c ε) (X ε),
        |wordPartial (bnc04Domain a (c ε) (X ε)) w (fun q => Real.log (Ω ε q)) p| ≤ W := by
    intro ε hε
    exact bn05f_canonical_completion (hs ε hε).2.1
      (BnChainB.bncdU1_polygon_geometry (hleft ε hε) (hright ε hε)).1
      ((hs ε hε).2.2.1.log (fun p hp => ((hs ε hε).2.2.2.2.2.1 p hp).ne'))
      (fun p hp => hXi ε hε p hp (fun q => Real.log (Ω ε q)) (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inl True.intro))))
      (fun p hp => (lower ε hε p hp).2.2.2)
      (fun p hp => bnc08_lapse_uuv_bound hRR (hs ε hε) hp
        (allP2 ε hε [true] (by simp) p hp) (allP2 ε hε [false] (by simp) p hp)
        (allP2 ε hε [true,true] (by simp) p hp) (allP2 ε hε [true,false] (by simp) p hp)
        ((hXi ε hε p hp (Ω ε) (by simp) 1 (by omega) 0 (by omega)).trans hCR))
      (fun p hp => (top ε hε p hp).2)
  obtain ⟨N,hN,lapse⟩ := bn05f_log_to_lapse W C hW hC
  let B := 1+N+R+T
  have hNB : N ≤ B := by dsimp [B]; linarith
  have hRB : R ≤ B := by dsimp [B]; linarith
  have hTB : T ≤ B := by dsimp [B]; linarith
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro ε hε w hw p hp
  exact ⟨(lapse _ _ (hs ε hε).2.1 (hs ε hε).2.2.1
    (fun q hq => ⟨(hs ε hε).2.2.2.2.2.1 q hq,
      (le_abs_self _).trans (hXi ε hε q hq (Ω ε) (by simp) 0 (by omega) 0 (by omega))⟩)
    (allW ε hε) w hw p hp).trans hNB,
    (allR ε hε w hw p hp).trans hRB,((top ε hε p hp).1 w hw).trans hTB⟩

end CriticalCollapse.BnChainC
