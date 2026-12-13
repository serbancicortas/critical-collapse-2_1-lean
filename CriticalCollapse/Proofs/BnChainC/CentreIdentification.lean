module

public import CriticalCollapse.Proofs.Bnc181.CentreRect
public import CriticalCollapse.Proofs.Gcc258.BncRoot
public import CriticalCollapse.Proofs.GtMisc.Translation

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set CentreExt Gcc258 Loc4 Loc4b GtCt14 Bnc238 SmallSet2.Unique

/-- Graph node BNC09-01B, covering step:
the source minimum gives a full-width centre triangle through every
point of the closed left strip, including both ends and the centre. -/
theorem bnc0901B_cover {lo hi δ : ℝ} (hwidth : δ ≤ hi-lo)
    {p : ℝ × ℝ} (hp : p ∈ centreTriangle lo hi) (hstrip : p.2-p.1 ≤ δ) :
    lo ≤ min p.1 (hi-δ) ∧ min p.1 (hi-δ)+δ ≤ hi ∧
      p ∈ centreTriangle (min p.1 (hi-δ)) (min p.1 (hi-δ)+δ) ∧
      centreTriangle (min p.1 (hi-δ)) (min p.1 (hi-δ)+δ) ⊆ centreTriangle lo hi := by
  have ha : lo ≤ min p.1 (hi-δ) := le_min hp.1 (by linarith)
  have hb : min p.1 (hi-δ)+δ ≤ hi := by linarith [min_le_right p.1 (hi-δ)]
  refine ⟨ha, hb, ⟨min_le_left _ _, hp.2.1, ?_⟩, ?_⟩
  · rcases le_total p.1 (hi-δ) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith [hp.2.2]
  · intro q hq
    exact ⟨ha.trans hq.1, hq.2.1, hq.2.2.trans hb⟩

/-- Graph node BNC09-01B, identification on an arbitrary admissible
subtriangle: the actual C² centre solution
equals the canonical Sigma solution. Its C³/C⁴ regularity is a
conclusion of the proved Sigma theorem and uniqueness. All solution
and centre premises here are the node's stated source hypotheses. -/
theorem bnc0901B_triangle {Λ lo hi a δ A2 : ℝ} {F : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (ha : lo ≤ a) (hb : a+δ ≤ hi)
    (hwidth : δ ≤ delta14' (4*(1+|Λ|+A2^2)))
    (hF : ContDiffOn ℝ 3 F (Icc a (a+δ))) (hn2 : fC2Norm a δ F ≤ A2)
    (hs : IsDoubleNullSolution 2 Λ (centreTriangle lo hi) Ω r φ)
    (hpos : ∀ p ∈ centreTriangle lo hi, p.1 < p.2 → 0 < r p)
    (hcen : ∀ t ∈ Icc lo hi, r (t,t)=0 ∧
      partialV (centreTriangle lo hi) r (t,t)=1/2 ∧ Ω (t,t)=1 ∧ φ (t,t)=F t) :
    let X := bncSigma Λ F a δ
    EqOn Ω (fun p => Real.exp (toNullField X.2.1 p)) (centreTriangle a (a+δ)) ∧
      EqOn r (toNullField X.1) (centreTriangle a (a+δ)) ∧
      EqOn φ (toNullField X.2.2) (centreTriangle a (a+δ)) ∧
      ContDiffOn ℝ 3 φ (centreTriangle a (a+δ)) ∧
      ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) (centreTriangle a (a+δ)) ∧
      ContDiffOn ℝ 4 r (centreTriangle a (a+δ)) := by
  intro X
  obtain ⟨hX, hf, hw, hr⟩ := bnc0901S_sigma_spec hΛ hδ hwidth hF hn2
  have hsub : centreTriangle a (a+δ) ⊆ centreTriangle lo hi := by
    intro p hp
    exact ⟨ha.trans hp.1, hp.2.1, hp.2.2.trans hb⟩
  have hT := uniqueDiffOn_centreTriangle (show a < a+δ by linarith)
  have hB := Model2.isDoubleNullSolution_mono hs hsub hT
  have hS := gtContC_nullSolution (k := 3) (by norm_num) hΛ hδ hX hr hw hf
  have hc := LocexFrozen208.nullCentreData hδ hX
  have he := Bnc181.bnc04_centreTriangle_eq hΛ (show a < a+δ by linarith)
    hB (GtMisc.gt19_solution_two hS)
    (fun p hp => hpos p (hsub hp))
    (fun p hp hlt => by
      apply hX.2.2.2.1 (rhoTMap p)
      refine ⟨gtCt14Uniqueness_nullMaps hp, ?_⟩
      change ¬ (p.2-p.1)/2 = 0
      linarith)
    (fun t ht => (hcen t ⟨ha.trans ht.1, ht.2.trans hb⟩).1)
    (fun t ht => (hc t ht).1)
    (fun t ht => by
      have htT : (t,t) ∈ centreTriangle a (a+δ) := ⟨ht.1, le_rfl, ht.2⟩
      rw [Model2.partialV_subset hsub hT htT
        (hs.2.2.2.1.differentiableOn (by norm_num) _ (hsub htT))]
      exact (hcen t ⟨ha.trans ht.1, ht.2.trans hb⟩).2.1)
    (fun t ht => by
      have hp : (t,t) ∈ centreTriangle a (a+δ) := ⟨ht.1, le_rfl, ht.2⟩
      have hreg := gtCt14Uniqueness_nullRegular hr
      have hd := hreg.differentiableOn (by norm_num) (t,t) hp
      have hdiag : UniqueDiffWithinAt ℝ
          {s : ℝ | ((s,s) : ℝ × ℝ) ∈ centreTriangle a (a+δ)} t := by
        rw [Bnc181.centreTriangle_diag]
        exact uniqueDiffOn_Icc (by linarith) t ht
      have htan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
        (c := 0) hd (fun s hs => (hc s ⟨hs.1, hs.2.2⟩).1) hdiag (hT _ hp) hp
      linarith [(hc t ht).2.1])
    (fun t ht => (hcen t ⟨ha.trans ht.1, ht.2.trans hb⟩).2.2.1)
    (fun t ht => by
      have H : toNullField X.2.1 (t,t) = 0 := by
        simpa only [Real.log_exp] using (hc t ht).2.2.1
      change Real.exp (toNullField X.2.1 (t,t)) = 1
      rw [H, Real.exp_zero])
    (fun t ht => ((hcen t ⟨ha.trans ht.1, ht.2.trans hb⟩).2.2.2).trans
      (hc t ht).2.2.2.2.1.symm)
  have hlog : EqOn (fun p => Real.log (Ω p)) (toNullField X.2.1)
      (centreTriangle a (a+δ)) := by
    intro p hp
    change Real.log (Ω p) = _
    rw [he.1 hp, Real.log_exp]
  exact ⟨he.1, he.2.1, he.2.2,
    (gtCt14Uniqueness_nullRegular hf).congr he.2.2,
    (gtCt14Uniqueness_nullRegular hw).congr hlog,
    (gtCt14Uniqueness_nullRegular hr).congr he.2.1⟩

end CriticalCollapse.BnChainC
