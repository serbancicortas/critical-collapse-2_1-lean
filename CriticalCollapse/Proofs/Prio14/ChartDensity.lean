module

public import CriticalCollapse.Proofs.MiscBGB.ChartDomain

@[expose] public section
namespace CriticalCollapse.Prio14
open Set

/-- Graph node S2-K20, source endpoint density (arXiv v1 L.1289-1301).
The closed Region II power-chart domain is contained in the closure
of its negative part, including the initial corner of the zero edge. -/
theorem regionIIV_cone_subset_closure {n : ℕ} (hn : 1 ≤ n)
    {c Lambda uIn : ℝ} (hLambda : Lambda < 0) :
    regionIIV n c Lambda uIn ∪ coneC0Minus uIn ⊆
      closure (regionIIV n c Lambda uIn) := by
  intro p hp
  rcases hp with hp | hp
  · exact subset_closure hp
  · let a := coordV n (vCurve c Lambda p.1)
    have ha : a < 0 := by
      apply SmallB151.coordV_neg
      unfold vCurve
      have hL : 0 < |Lambda| := abs_pos.mpr hLambda.ne
      have hU : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
      exact neg_neg_of_pos (by positivity)
    have hsub : (fun t : ℝ => (p.1,t)) '' Ico a 0 ⊆ regionIIV n c Lambda uIn := by
      rintro q ⟨t,ht,rfl⟩
      exact (SmallB151.regionIIV_iff hn c Lambda uIn _).2 ⟨hp.1,hp.2.1,ht.1,ht.2⟩
    have hcl : (0 : ℝ) ∈ closure (Ico a 0) := by
      rw [closure_Ico ha.ne]
      exact ⟨ha.le,le_rfl⟩
    have hh := closure_mono hsub (mem_closure_image
      (by fun_prop : ContinuousAt (fun t : ℝ => (p.1,t)) 0) hcl)
    exact (Prod.ext rfl hp.2.2.symm : (p.1,(0 : ℝ)) = p) ▸ hh

/-- Graph node S2-K20, nonzero closed outgoing radius Jacobian
(arXiv v1 L.1745,L1821). A positive quantitative lower bound on negative
Region II extends to its zero edge by classical continuity in the full
closed derivative domain. -/
theorem regionIIV_closed_outgoing_positive {n : ℕ} (hn : 1 ≤ n)
    {c Lambda uIn C a : ℝ} {O r phi : ℝ × ℝ → ℝ}
    (hLambda : Lambda < 0) (hC : 0 < C)
    (hs : IsDoubleNullSolution 3 Lambda
      (regionIIV n c Lambda uIn ∪ coneC0Minus uIn) O r phi)
    (hlow : ∀ p ∈ regionIIV n c Lambda uIn,
      C⁻¹ * |p.1| ^ a ≤
        partialV (regionIIV n c Lambda uIn ∪ coneC0Minus uIn) r p) :
    ∀ p ∈ regionIIV n c Lambda uIn ∪ coneC0Minus uIn,
      0 < partialV (regionIIV n c Lambda uIn ∪ coneC0Minus uIn) r p := by
  intro p hp
  have hu : p.1 < 0 := by
    rcases hp with hp | hp
    · exact ((SmallB151.regionIIV_iff hn c Lambda uIn p).1 hp).2.1
    · exact hp.2.1
  have hcont := (DoubleNull.contDiffOn_partialV (n := 0)
    (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).continuousOn p hp
  have hh := ContinuousWithinAt.closure_le
    (regionIIV_cone_subset_closure hn hLambda hp)
    ((continuousWithinAt_const.mul
      ((continuous_fst.continuousAt.abs).rpow_const
        (Or.inl (abs_ne_zero.mpr hu.ne))).continuousWithinAt))
    (hcont.mono subset_union_left) hlow
  exact (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) a)).trans_le hh

end CriticalCollapse.Prio14
