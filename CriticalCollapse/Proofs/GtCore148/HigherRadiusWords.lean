module

public import CriticalCollapse.Proofs.GtCore148.HigherRadius
public import CriticalCollapse.Proofs.GGGou2.FormalRelations

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set GtMisc DoubleNull GGGou2

/-- Graph node GT-22#higher-order-induction:
after the pure scalar/lapse second jets are bounded, every radius derivative
word through order three is bounded, in the original within-development
operators. The displayed polynomial contains only the induction constants. -/
theorem gt22_radiusThird_all_bounds {k : ℕ} {Λ rIn C T W : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω r φ) (hsub : S ⊆ D)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hW : 0 ≤ W) (hb : FirstOrderBound D S C Ω r φ)
    (hphi : ∀ p ∈ S, |partialU D (partialU D φ) p| ≤ T ∧ |partialV D (partialV D φ) p| ≤ T)
    (homega : ∀ p ∈ S,
      |partialU D (partialU D (fun q => Real.log (Ω q))) p| ≤ W ∧
      |partialV D (partialV D (fun q => Real.log (Ω q))) p| ≤ W) :
    ∀ w : List Bool, w.length ≤ 3 → ∀ p ∈ S,
      |wordPartial D w r p| ≤
        (C+|Λ|/2*C^2)+(W*C+C^2+C^3+2*C^2*T)+(|Λ|/2*C*(C^2+C)) := by
  let B₀ := C+|Λ|/2*C^2
  let Bp := W*C+C^2+C^3+2*C^2*T
  let Bm := |Λ|/2*C*(C^2+C)
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hBp : 0 ≤ Bp := by dsimp [Bp]; positivity
  have hBm : 0 ≤ Bm := by dsimp [Bm]; positivity
  have h0 : B₀ ≤ B₀+Bp+Bm := by linarith
  have hpB : Bp ≤ B₀+Bp+Bm := by linarith
  have hmB : Bm ≤ B₀+Bp+Bm := by linarith
  have hbase := (gt22_induction_base_of_firstOrder hdev hsub hC hb).2
  have hpure := gt22_radiusThird_pure_bounds hdev hsub hC hW hb hphi homega
  have hmixed := gt22_radiusThird_mixed_bounds hdev hsub hC hb
  have hs := hdev.2.2.2.2.2.1
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by
    exact_mod_cast (show 3 ≤ k+1 by have hk := hs.1; omega))
  have hrV2 : ContDiffOn ℝ 2 (partialV D r) D := contDiffOn_partialV hr3 hs.2.1
  have hcl : D ⊆ closure (interior D) := fun _ hp => mem_closure_interior_of_isDevelopment hdev hp
  intro w hw p hp
  change |wordPartial D w r p| ≤ B₀+Bp+Bm
  by_cases hw2 : w.length ≤ 2
  · exact (hbase w hw2 p hp).trans h0
  have hpp := hpure p hp
  have hmp := hmixed p hp
  have hmv : |partialU D (partialV D (partialV D r)) p| ≤ Bm := by
    rw [partialU_partialV_comm hrV2 hs.2.1 (hsub hp) (hcl (hsub hp))]
    exact hmp.2
  cases w with
  | nil => simp at hw2
  | cons a w =>
    cases w with
    | nil => simp at hw2
    | cons b w =>
      cases w with
      | nil => simp at hw2
      | cons c w =>
        have hw0 : w=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hw; omega)
        subst w
        rw [wordPartial_eq_canonical hs.2.1 hcl [a,b,c] hr3 (by simp) (hsub hp)]
        cases a <;> cases b <;> cases c <;>
          norm_num [Function.iterate_succ_apply,Function.iterate_zero_apply]
        all_goals first
          | exact hpp.1.trans hpB
          | exact hpp.2.trans hpB
          | exact hmp.1.trans hmB
          | exact hmv.trans hmB

/-- Graph node GT-22#higher-order-induction:
first-order and pure/mixed second-jet bounds cover every derivative word of
length at most two. This is the explicit word bookkeeping for H2. -/
theorem gt22_secondWord_bound {D S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {C T : ℝ}
    (hC : 0 ≤ C) (hT : 0 ≤ T)
    (h0 : ∀ p ∈ S, |f p| ≤ C)
    (h1 : ∀ p ∈ S, |partialU D f p| ≤ C ∧ |partialV D f p| ≤ C)
    (h2 : ∀ p ∈ S, |partialU D (partialU D f) p| ≤ T ∧
      |partialU D (partialV D f) p| ≤ T ∧ |partialV D (partialU D f) p| ≤ T ∧
      |partialV D (partialV D f) p| ≤ T) :
    ∀ w : List Bool, w.length ≤ 2 → ∀ p ∈ S, |wordPartial D w f p| ≤ C+T := by
  intro w hw p hp
  have hC' : C ≤ C+T := by linarith
  have hT' : T ≤ C+T := by linarith
  cases w with
  | nil => exact (h0 p hp).trans hC'
  | cons d w =>
    cases w with
    | nil => cases d <;> simp only [wordPartial]
             · exact (h1 p hp).2.trans hC'
             · exact (h1 p hp).1.trans hC'
    | cons e w =>
      have hw0 : w=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hw; omega)
      subst w
      cases d <;> cases e <;> simp only [wordPartial]
      · exact (h2 p hp).2.2.2.trans hT'
      · exact (h2 p hp).2.2.1.trans hT'
      · exact (h2 p hp).2.1.trans hT'
      · exact (h2 p hp).1.trans hT'

end CriticalCollapse.GtCore148
