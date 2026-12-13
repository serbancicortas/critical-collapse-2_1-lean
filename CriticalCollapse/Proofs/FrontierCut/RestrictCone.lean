module

public import CriticalCollapse.Proofs.CovRootA.ConeSliceRestriction
public import CriticalCollapse.Proofs.B0ChainA.Recovery.B0ChainA.Hyp51Source
public import CriticalCollapse.Proofs.P51x289.Restriction
public import CriticalCollapse.Proofs.P51x289.Background

@[expose] public section

namespace CriticalCollapse.FrontierCut

open Set B0 P51x289 CovRootA

/-- Graph node COV-RESTRICT-BG(d) (COVERING L.103, L.107–110). Restrict the
original Prop. 5.1 cone background, with the same coefficient, fields, and
within-domain derivatives, including the highest mixed slice derivatives. -/
theorem covRestrictCone {n : ℕ} (hn : 4 ≤ n) {Λ κ CH uIn0 u1 : ℝ} (hΛ : Λ < 0)
    (hu1 : u1 ∈ Ico uIn0 0) (B : ExteriorBackground 3 n Λ κ CH uIn0)
    (hDom : B.domain = toUV n '' B0.regionII n Λ uIn0 ∪ coneC0minus uIn0) :
    ∃ B₁ : ExteriorBackground 3 n Λ κ CH u1,
      B₁.domain = toUV n '' B0.regionII n Λ u1 ∪ coneC0minus u1 ∧
      B₁.lapse = B.lapse ∧ B₁.radius = B.radius ∧ B₁.scalar = B.scalar := by
  let Q := toUV n '' B0.regionII n Λ u1 ∪ coneC0minus u1
  have hI : Ico u1 0 ⊆ Ico uIn0 0 := fun t ht => ⟨hu1.1.trans ht.1, ht.2⟩
  have hTrace (t : ℝ) (ht : t ∈ Ico u1 0) : (t, 0) ∈ Q := Or.inr ⟨ht.1, ht.2, rfl⟩
  have hSub : Q ⊆ B.domain := by
    rw [hDom]
    exact union_subset_union (image_mono (by rw [regionII_restrict hu1.1]; exact inter_subset_left))
      (by rw [coneC0minus_restrict hu1.1]; exact inter_subset_left)
  have hCut : ∀ p ∈ B.domain, u1 ≤ p.1 → p ∈ Q := by
    rw [hDom]
    intro p hp hpu
    rcases hp with ⟨q,hq,rfl⟩ | hp
    · exact Or.inl ⟨q,⟨hpu,hq.2⟩,rfl⟩
    · exact Or.inr ⟨hpu,hp.2⟩
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_regionIIClosure hn hΛ
  have hLog := B.solution.2.2.1.log (fun p hp => (B.solution.2.2.2.2.2.1 p hp).ne')
  have hU {N : ℕ} (hN : 1 ≤ N) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ N f B.domain)
      {u : ℝ} (hu : u ∈ Ico u1 0) : partialU Q f (u,0) = partialU B.domain f (u,0) :=
    Model2.partialU_subset hSub hQ (hTrace u hu) (hf.differentiableOn (by exact_mod_cast (show N ≠ 0 by omega)) _ (B.cone u (hI hu)))
  have hV {N j : ℕ} (hj : j ≤ N) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ N f B.domain) :
      EqOn ((partialV Q)^[j] f) ((partialV B.domain)^[j] f) Q :=
    iteratePartialV_subset hSub B.solution.2.1 hQ j (hf.of_le (by exact_mod_cast hj))
  have hSlice {N j : ℕ} (hj : j ≤ N) {f : ℝ × ℝ → ℝ}
      (hf : ContDiffOn ℝ N f B.domain) {u a : ℝ} (hu : u ∈ Ico u1 0)
      (hd : HasDerivWithinAt (fun t => ((partialV B.domain)^[j] f) (t,0)) a (Ico uIn0 0) u) :
      HasDerivWithinAt (fun t => ((partialV Q)^[j] f) (t,0)) a (Ico u1 0) u :=
    (hd.mono hI).congr_of_mem (fun t ht => hV hj hf (hTrace t ht)) hu
  have hMixed {N j : ℕ} (hj : j ≤ N) {f : ℝ × ℝ → ℝ}
      (hf : ContDiffOn ℝ N f B.domain) {u : ℝ} (hu : u ∈ Ico u1 0)
      (hd : HasDerivWithinAt (fun t => ((partialV B.domain)^[j] f) (t,0))
        (Cm232.mixedV (Ico uIn0 0) B.domain j f (u,0)) (Ico uIn0 0) u) :
      Cm232.mixedV (Ico u1 0) Q j f (u,0) = Cm232.mixedV (Ico uIn0 0) B.domain j f (u,0) :=
    (hSlice hj hf hu hd).derivWithin (uniqueDiffOn_Ico u1 0 u hu)
  have hMixedLow {N j : ℕ} (hj : j + 1 ≤ N) {f : ℝ × ℝ → ℝ}
      (hf : ContDiffOn ℝ N f B.domain) {u : ℝ} (hu : u ∈ Ico u1 0) :
      Cm232.mixedV (Ico u1 0) Q j f (u,0) = Cm232.mixedV (Ico uIn0 0) B.domain j f (u,0) := by
    have hJet := Calc.contDiffOn_iterate_partialV B.solution.2.1 j 1
      (hf.of_le (by exact_mod_cast (show 1 + j ≤ N by omega)))
    have hLine : HasDerivWithinAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) (Ico uIn0 0) u :=
      (hasDerivWithinAt_id u _).prodMk (hasDerivWithinAt_const u _ 0)
    have hd := (hJet.differentiableOn one_ne_zero _ (B.cone u (hI hu))).hasFDerivWithinAt.comp_hasDerivWithinAt
      u hLine B.cone
    have he := hd.derivWithin (uniqueDiffOn_Ico uIn0 0 u (hI hu))
    apply hMixed (by omega : j ≤ N) hf hu
    unfold Cm232.mixedV
    exact hd.congr_deriv he.symm
  let B₁ : ExteriorBackground 3 n Λ κ CH u1 := {
    domain := Q
    lapse := B.lapse
    radius := B.radius
    scalar := B.scalar
    past := hSub.trans B.past
    cone := hTrace
    collar := by
      intro t ht
      obtain ⟨δ, hδ, hBox⟩ := B.collar t (hI ht)
      exact ⟨δ, hδ, fun p hp => hCut p (hBox ⟨⟨hu1.1.trans hp.1.1, hp.1.2⟩, hp.2⟩) hp.1.1⟩
    solution := Model2.isDoubleNullSolution_mono B.solution hSub hQ
    h1 := fun u hu => B.h1 u (hI hu)
    h2 := by
      intro u hu
      rw [hU (by decide : 1 ≤ 3) B.solution.2.2.2.2.1 hu]
      exact B.h2 u (hI hu)
    h3 := by
      intro u hu j hj hj3
      rw [hV hj3 B.solution.2.2.2.2.1 (hTrace u hu)]
      exact B.h3 u (hI hu) j hj hj3
    h4 := by
      intro u hu j hj hj3
      have he := if hjTop : j = 3 then by
        subst j
        exact hMixed (by decide : 3 ≤ 3) B.solution.2.2.2.2.1 hu (B.scalar_top u (hI hu))
      else hMixedLow (show j + 1 ≤ 3 by omega) B.solution.2.2.2.2.1 hu
      rw [he]
      exact B.h4 u (hI hu) j hj hj3
    h5 := fun u hu => B.h5 u (hI hu)
    h6 := by
      intro u hu
      rw [hU (by decide : 1 ≤ 4) B.solution.2.2.2.1 hu]
      exact B.h6 u (hI hu)
    h7 := by
      intro u hu
      have he := hV (by decide : 1 ≤ 4) B.solution.2.2.2.1 (hTrace u hu)
      rw [Function.iterate_one] at he
      rw [he]
      exact B.h7 u (hI hu)
    h8 := by
      intro u hu i hi
      rw [hV hi B.solution.2.2.2.1 (hTrace u hu)]
      exact B.h8 u (hI hu) i hi
    h9 := by
      intro u hu i hi
      have he := if hiTop : i = 4 then by
        subst i
        exact hMixed (by decide : 4 ≤ 4) B.solution.2.2.2.1 hu (B.radius_top u (hI hu))
      else hMixedLow (show i + 1 ≤ 4 by omega) B.solution.2.2.2.1 hu
      rw [he]
      exact B.h9 u (hI hu) i hi
    h10 := fun u hu => B.h10 u (hI hu)
    h11 := by
      intro u hu
      rw [hU (by decide : 1 ≤ 3) B.solution.2.2.1 hu]
      exact B.h11 u (hI hu)
    h12 := by
      intro u hu j hj hj3
      rw [hV hj3 hLog (hTrace u hu)]
      exact B.h12 u (hI hu) j hj hj3
    h13 := by
      intro u hu j hj hj3
      have he := if hjTop : j = 3 then by
        subst j
        exact hMixed (by decide : 3 ≤ 3) hLog hu (B.lapse_top u (hI hu))
      else hMixedLow (show j + 1 ≤ 3 by omega) hLog hu
      rw [he]
      exact B.h13 u (hI hu) j hj hj3
    scalar_top := by
      intro u hu
      rw [hMixed (by decide : 3 ≤ 3) B.solution.2.2.2.2.1 hu (B.scalar_top u (hI hu))]
      exact hSlice (by decide : 3 ≤ 3) B.solution.2.2.2.2.1 hu (B.scalar_top u (hI hu))
    lapse_top := by
      intro u hu
      rw [hMixed (by decide : 3 ≤ 3) hLog hu (B.lapse_top u (hI hu))]
      exact hSlice (by decide : 3 ≤ 3) hLog hu (B.lapse_top u (hI hu))
    radius_top := by
      intro u hu
      rw [hMixed (by decide : 4 ≤ 4) B.solution.2.2.2.1 hu (B.radius_top u (hI hu))]
      exact hSlice (by decide : 4 ≤ 4) B.solution.2.2.2.1 hu (B.radius_top u (hI hu)) }
  exact ⟨B₁, rfl, rfl, rfl, rfl⟩

end CriticalCollapse.FrontierCut
