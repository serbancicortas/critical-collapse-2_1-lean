module

public import CriticalCollapse.Proofs.BnChainC.SeamTransport
public import CriticalCollapse.Proofs.GtMisc.Translation

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set DoubleNull

/-- Graph node BNC09-10: translating only
the ingoing coordinate preserves the frozen equations and all
within-domain derivatives, by GT-32. -/
theorem bnc0910_translate_solution {k : ℕ} {Λ c : ℝ}
    {D E : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hE : (fun p : ℝ × ℝ => (p.1,c+p.2)) '' D = E)
    (hs : IsDoubleNullSolution k Λ E Ω r φ) :
    IsDoubleNullSolution k Λ D
      (fun p => Ω (p.1,c+p.2)) (fun p => r (p.1,c+p.2))
      (fun p => φ (p.1,c+p.2)) := by
  let R : IsNullReparam (k+1) (fun x : ℝ => (0:ℝ)+x) (fun x => x-0)
      (fun x => c+x) (fun x => x-c) univ univ univ univ D E :=
    ⟨GtMisc.gt19_translation_diffeo _ 0,GtMisc.gt19_translation_diffeo _ c,
      fun _ _ => ⟨mem_univ _,mem_univ _⟩,by simpa only [zero_add] using hE.symm⟩
  have hder (s x : ℝ) : derivWithin (fun x => s+x) univ x=1 := by simp
  simpa only [zero_add] using
    (isDoubleNullSolution_reparam_iff R (fun _ _ => rfl) (fun _ _ => rfl)
      (fun p _ => by rw [hder,hder]; simp)).mp hs

/-- Graph node BNC09-10: transport and
pasting at the actual ray v=c, including the incoming endpoint.
The translation is removed in the conclusion. -/
theorem bnc0910_rectangle
    {Λ a b t α β σ c : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hat : a ≤ t) (htb : t < b)
    (hσ : 0 < σ) (hασ : α < c-σ) (hσβ : c+σ < β)
    (hL : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Ioc α c) Ω r φ)
    (hR : IsDoubleNullSolution 3 Λ (Icc a b ×ˢ Ico c β) Ω r φ)
    (hrL : ∀ p ∈ Icc a b ×ˢ Ioc α c, 0 < r p)
    (hrR : ∀ p ∈ Icc a b ×ˢ Ico c β, 0 < r p)
    (hΩN : ContDiffOn ℝ 3 Ω (Icc t b ×ˢ Icc (c-σ) (c+σ)))
    (hrN : ContDiffOn ℝ 4 r (Icc t b ×ˢ Icc (c-σ) (c+σ)))
    (hφN : ContDiffOn ℝ 3 φ (Icc t b ×ˢ Icc (c-σ) (c+σ)))
    (hΩposN : ∀ p ∈ Icc t b ×ˢ Icc (c-σ) (c+σ), 0 < Ω p) :
    ContDiffOn ℝ 3 φ (Icc a b ×ˢ Ioo α β) ∧
      ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) (Icc a b ×ˢ Ioo α β) ∧
      ContDiffOn ℝ 4 r (Icc a b ×ˢ Ioo α β) ∧
      ContDiffOn ℝ 3 Ω (Icc a b ×ˢ Ioo α β) := by
  have imageL : (fun p : ℝ × ℝ => (p.1,c+p.2)) ''
      (Icc a b ×ˢ Ioc (α-c) 0) = Icc a b ×ˢ Ioc α c := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hq.1,by constructor <;> linarith [hq.2.1,hq.2.2]⟩
    · intro hp
      refine ⟨(p.1,p.2-c),⟨hp.1,?_,?_⟩,?_⟩
      · linarith [hp.2.1]
      · linarith [hp.2.2]
      · exact Prod.ext rfl (by dsimp; ring)
  have imageR : (fun p : ℝ × ℝ => (p.1,c+p.2)) ''
      (Icc a b ×ˢ Ico 0 (β-c)) = Icc a b ×ˢ Ico c β := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hq.1,by constructor <;> linarith [hq.2.1,hq.2.2]⟩
    · intro hp
      refine ⟨(p.1,p.2-c),⟨hp.1,?_,?_⟩,?_⟩
      · linarith [hp.2.1]
      · linarith [hp.2.2]
      · exact Prod.ext rfl (by dsimp; ring)
  have hmapN : MapsTo (fun p : ℝ × ℝ => (p.1,c+p.2))
      (Icc t b ×ˢ Icc (-σ) σ) (Icc t b ×ˢ Icc (c-σ) (c+σ)) := by
    intro p hp
    exact ⟨hp.1,by constructor <;> linarith [hp.2.1,hp.2.2]⟩
  have smooth (n : ℕ) : ContDiff ℝ n (fun p : ℝ × ℝ => (p.1,c+p.2)) := by fun_prop
  have res := bnc0910_of_corner_neighbourhood hab hat htb hσ
    (show α-c < -σ by linarith) (show σ < β-c by linarith)
    (bnc0910_translate_solution imageL hL) (bnc0910_translate_solution imageR hR)
    (fun p hp => hrL _ (imageL ▸ mem_image_of_mem _ hp))
    (fun p hp => hrR _ (imageR ▸ mem_image_of_mem _ hp))
    (hΩN.comp (smooth 3).contDiffOn hmapN)
    (hrN.comp (smooth 4).contDiffOn hmapN)
    (hφN.comp (smooth 3).contDiffOn hmapN)
    (fun p hp => hΩposN _ (hmapN hp))
  have hmap : MapsTo (fun p : ℝ × ℝ => (p.1,p.2-c))
      (Icc a b ×ˢ Ioo α β) (Icc a b ×ˢ Ioo (α-c) (β-c)) := by
    intro p hp
    exact ⟨hp.1,by constructor <;> linarith [hp.2.1,hp.2.2]⟩
  have invsmooth (n : ℕ) : ContDiff ℝ n (fun p : ℝ × ℝ => (p.1,p.2-c)) := by fun_prop
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Function.comp_def,add_sub_cancel] using res.1.comp (invsmooth 3).contDiffOn hmap
  · simpa only [Function.comp_def,add_sub_cancel] using res.2.1.comp (invsmooth 3).contDiffOn hmap
  · simpa only [Function.comp_def,add_sub_cancel] using res.2.2.1.comp (invsmooth 4).contDiffOn hmap
  · simpa only [Function.comp_def,add_sub_cancel] using res.2.2.2.comp (invsmooth 3).contDiffOn hmap

end CriticalCollapse.BnChainC
