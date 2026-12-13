module

public import CriticalCollapse.Proofs.NonColl.SeamJets
public import CriticalCollapse.Proofs.Loc4.Leibniz
public import CriticalCollapse.Proofs.Geom.BPast

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Geom Loc4

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(GT-CONT §2.9, common chart): the full mixed domain is exactly the
Region I/Region II interior together with the exterior old-V interval
[0,V0], whose common-chart coordinate is xi=V+kappa. The common
comparison cutoff does not occur in this identity. -/
theorem mainNoncollapsing_fullNaturalUnion
    {uIn uEps κ V₀ : ℝ} {ξCurve : ℝ → ℝ}
    (hV : 0 ≤ V₀)
    (hcurve : ∀ u ∈ Icc uIn uEps, u ≤ ξCurve u ∧ ξCurve u ≤ κ) :
    kM uIn uEps (V₀+κ) =
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ p.1 ≤ p.2 ∧ p.2 ≤ ξCurve p.1} ∪
      {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ ξCurve p.1 ≤ p.2 ∧ p.2 ≤ κ} ∪
      (fun p : ℝ × ℝ => (p.1,p.2+κ)) '' (Icc uIn uEps ×ˢ Icc 0 V₀) := by
  ext p
  constructor
  · intro hp
    by_cases hκ : p.2 ≤ κ
    · left
      rcases le_total p.2 (ξCurve p.1) with hc | hc
      · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,hc⟩
      · exact Or.inr ⟨hp.1,hp.2.1,hc,hκ⟩
    · right
      refine ⟨(p.1,p.2-κ),⟨⟨hp.1,hp.2.1⟩,?_,?_⟩,?_⟩
      · exact sub_nonneg.mpr (le_of_not_ge hκ)
      · linarith [hp.2.2.2]
      · ext <;> dsimp <;> ring
  · rintro ((hp | hp) | ⟨q,hq,rfl⟩)
    · exact ⟨hp.1,hp.2.1,hp.2.2.1,
        hp.2.2.2.trans ((hcurve p.1 ⟨hp.1,hp.2.1⟩).2.trans (by linarith))⟩
    · exact ⟨hp.1,hp.2.1,(hcurve p.1 ⟨hp.1,hp.2.1⟩).1.trans hp.2.2.1,
        hp.2.2.2.trans (by linarith)⟩
    · refine ⟨hq.1.1,hq.1.2,?_,?_⟩
      · linarith [(hcurve q.1 hq.1).1,(hcurve q.1 hq.1).2,hq.2.1]
      · linarith [hq.2.2]

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE §6.1): restriction of a regular field to a closed side
preserves every available iterated directional derivative, including
the boundary. This uses only unique within-domain derivatives. -/
theorem mainNoncollapsing_iteratedDirectionRestrict
    {D Q : Set (ℝ × ℝ)} (hQD : Q ⊆ D)
    (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D)
    (e : ℝ × ℝ) (j : ℕ) :
    ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ j f D →
      EqOn ((dirD Q e)^[j] f) ((dirD D e)^[j] f) Q := by
  induction j with
  | zero => intro f _ p _; rfl
  | succ j ih =>
    intro f hf p hp
    have hf1 : ContDiffOn ℝ 1 f D := hf.of_le (by exact_mod_cast Nat.succ_pos j)
    have heq : EqOn (dirD Q e f) (dirD D e f) Q := by
      intro q hq
      unfold dirD
      rw [fderivWithin_subset hQD (hQ q hq)
        (hf1.differentiableOn (by norm_num) q (hQD hq))]
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact (iterate_dirD_congr j heq hp).trans (ih (contDiffOn_dirD hD hf) hp)

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE §6.1): every actual mixed jet of a common Ck field equals
the corresponding within-domain jet on each closed side. This is the
interface compatibility consequence of route M, without an additional
jet-matching hypothesis. -/
theorem mainNoncollapsing_mixedJetRestrict
    {D Q : Set (ℝ × ℝ)} (hQD : Q ⊆ D)
    (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D)
    (i j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (i+j : ℕ) f D) :
    EqOn ((partialU Q)^[i] ((partialV Q)^[j] f))
      ((partialU D)^[i] ((partialV D)^[j] f)) Q := by
  have hj : ContDiffOn ℝ j f D := hf.of_le (by exact_mod_cast Nat.le_add_left j i)
  have hnormal := mainNoncollapsing_iteratedDirectionRestrict hQD hQ hD (0,1) j hj
  have hreg := Calc.contDiffOn_iterate_partialV hD j i hf
  intro p hp
  exact (GGGou2.iterate_partialU_congr i hnormal hp).trans
    (mainNoncollapsing_iteratedDirectionRestrict hQD hQ hD (1,0) i hreg hp)

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE §6.1): two closed regional restrictions of the common
solution have all compatible scalar/lapse jets through order three and
radius jets through order four. In particular this applies to both null
interfaces once the DM6 chart identifications have been instantiated. -/
theorem mainNoncollapsing_interfaceJets
    {D Q R : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hQD : Q ⊆ D) (hRD : R ⊆ D)
    (hQ : UniqueDiffOn ℝ Q) (hR : UniqueDiffOn ℝ R) :
    (∀ i j, i+j ≤ 3 → ∀ p ∈ Q ∩ R,
      ((partialU Q)^[i] ((partialV Q)^[j] Ω)) p =
        ((partialU R)^[i] ((partialV R)^[j] Ω)) p) ∧
    (∀ i j, i+j ≤ 3 → ∀ p ∈ Q ∩ R,
      ((partialU Q)^[i] ((partialV Q)^[j] φ)) p =
        ((partialU R)^[i] ((partialV R)^[j] φ)) p) ∧
    (∀ i j, i+j ≤ 4 → ∀ p ∈ Q ∩ R,
      ((partialU Q)^[i] ((partialV Q)^[j] r)) p =
        ((partialU R)^[i] ((partialV R)^[j] r)) p) := by
  have hmatch (k : ℕ) (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ k f D) :
      ∀ i j, i+j ≤ k → ∀ p ∈ Q ∩ R,
        ((partialU Q)^[i] ((partialV Q)^[j] f)) p =
          ((partialU R)^[i] ((partialV R)^[j] f)) p := by
    intro i j hij p hp
    have hreg : ContDiffOn ℝ (i+j : ℕ) f D := hf.of_le (by exact_mod_cast hij)
    exact (mainNoncollapsing_mixedJetRestrict hQD hQ hs.2.1 i j hreg hp.1).trans
      (mainNoncollapsing_mixedJetRestrict hRD hR hs.2.1 i j hreg hp.2).symm
  exact ⟨hmatch 3 Ω hs.2.2.1,hmatch 3 φ hs.2.2.2.2.1,hmatch 4 r hs.2.2.2.1⟩

end CriticalCollapse.NonColl
