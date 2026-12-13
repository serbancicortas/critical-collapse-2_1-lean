module

public import CriticalCollapse.Proofs.BnChainA.NativeRegionalRestriction
public import CriticalCollapse.Proofs.BnChainA.CoveredLowerLapse

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set Geom LocRi191 BnChainB DoubleNull

/-- BNASM-B2. A solution of the full native
exterior rectangle agrees with the mixed development wherever the latter
has reached. At a point beyond both data edges, uniqueness applies on
the closed backward rectangle of that point. On either edge, agreement
is the prescribed trace itself. -/
theorem bnasmB2_native_exterior_overlap {Λ uIn a X lo hi : ℝ}
    {A : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM uIn a X) (dataM uIn a X) centerLine A Ωd rd φd)
    {χ χi : ℝ → ℝ}
    (hχ : IsIncrDiffeoOn 4 χ χi (Icc lo hi) (Icc (χ lo) (χ hi)))
    (hseam : a < χ lo)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (kR uIn a lo hi) Ω r φ)
    (hpos : ∀ q ∈ kR uIn a lo hi, 0 < r q)
    (htrace : ∀ q ∈ dataR uIn a lo hi, (q.1,χ q.2) ∈ d.domain →
      Ω q = paperChartLapse (Icc lo hi) χ d.lapse q ∧
      r q = paperChartField χ d.radius q ∧ φ q = paperChartField χ d.scalar q) :
    ∀ q ∈ kR uIn a lo hi, (q.1,χ q.2) ∈ d.domain →
      Ω q = paperChartLapse (Icc lo hi) χ d.lapse q ∧
      r q = paperChartField χ d.radius q ∧ φ q = paperChartField χ d.scalar q := by
  intro q hq hqd
  rcases hq.1.2.eq_or_lt with hqa | hqa
  · exact htrace q (Or.inl ⟨hqa,hq.2⟩) hqd
  rcases hq.2.1.eq_or_lt with hql | hql
  · exact htrace q (Or.inr ⟨hq.1,hql.symm⟩) hqd
  let Q := kR q.1 a lo q.2
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hqa).prod (uniqueDiffOn_Icc hql)
  have hsub : Q ⊆ kR uIn a lo hi := fun _ hp =>
    ⟨⟨hq.1.1.trans hp.1.1,hp.1.2⟩,⟨hp.2.1,hp.2.2.trans hq.2.2⟩⟩
  have hlo : lo ∈ Icc lo hi := ⟨le_rfl,hq.2.1.trans hq.2.2⟩
  have hχsub : kR q.1 a (χ lo) (χ q.2) ⊆ d.domain :=
    (bnasmB2_contained_rectangle d hqd hqa hseam (hχ.strictMonoOn hlo hq.2 hql)).1
  have htr : ∀ p ∈ dataR q.1 a lo q.2,
      Ω p = paperChartLapse (Icc lo hi) χ d.lapse p ∧
      r p = paperChartField χ d.radius p ∧ φ p = paperChartField χ d.scalar p := by
    intro p hp
    have hpQ : p ∈ Q := by
      rcases hp with ⟨hp₁,hp₂⟩ | ⟨hp₁,hp₂⟩
      · exact ⟨⟨hqa.le.trans_eq hp₁.symm,hp₁.le⟩,hp₂⟩
      · exact ⟨hp₁,⟨hp₂.ge,hp₂.le.trans hql.le⟩⟩
    have hpJ := (hsub hpQ).2
    exact htrace p
      (hp.elim (fun h => Or.inl ⟨h.1,hpJ⟩) (fun h => Or.inr ⟨(hsub hpQ).1,h.2⟩))
      (hχsub ⟨hpQ.1, hχ.strictMonoOn.monotoneOn hlo hpJ hpQ.2.1,
        hχ.strictMonoOn.monotoneOn hpJ hq.2 hpQ.2.2⟩)
  obtain ⟨hΩ,hr,hφ,_,_⟩ := bnasm_native_contained_identification d hql hχ hlo hq.2
    hqa hseam hqd (Model2.isDoubleNullSolution_mono hsol hsub hQ)
    (fun _ hp => hpos _ (hsub hp)) htr q ⟨⟨le_rfl,hqa.le⟩,⟨hql.le,le_rfl⟩⟩
  exact ⟨hΩ,hr,hφ⟩

/-- BNASM-B2. Given the attained zero-interface
corner and a native exterior reference with the two actual traces,
the single fixed-epsilon coefficient bounds the off-collar retained
polygon and the entire attained portion of the exterior. -/
theorem bnasmB2_of_native_exterior_reference {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn a V0 vStar Xsharp : ℝ} (hV0 : 0 < V0) (hStar : vStar < 0)
    {A : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ} {W : ℝ → ℝ}
    (hW : IsIncrDiffeoOn 4 W (Function.invFunOn W (Icc 0 V0))
      (Icc 0 V0) (Icc (W 0) (W V0))) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc (0 : ℝ) V0
    let Jw := Icc (W 0) (W V0)
    let χ := H ∘ Function.invFunOn W J
    ∀ (d : BackwardDevelopment 3 Λ (kM uIn a (H V0)) (dataM uIn a (H V0))
      centerLine A Ωd rd φd),
    a < H 0 → (uIn,H 0) ∈ d.domain →
    ∀ {Ω r φ : ℝ × ℝ → ℝ},
    IsDoubleNullSolution 3 Λ (kR uIn a (W 0) (W V0)) Ω r φ →
    (∀ q ∈ kR uIn a (W 0) (W V0), 0 < r q) →
    (∀ q ∈ dataR uIn a (W 0) (W V0), (q.1,χ q.2) ∈ d.domain →
      Ω q = paperChartLapse Jw χ d.lapse q ∧
      r q = paperChartField χ d.radius q ∧ φ q = paperChartField χ d.scalar q) →
    ∀ N : Set (ℝ × ℝ),
    ∃ M : ℝ, (∀ p ∈ (d.domain ∩ kM uIn a Xsharp) \ N, d.lapse p ≤ M) ∧
      (∀ p ∈ d.domain ∩ (kM uIn a (H V0) ∩ {p | H 0 ≤ p.2}), d.lapse p ≤ M) := by
  intro H J Jw χ d hseam hcorner Ω r φ hsol hpos htr N
  have h0 : (0 : ℝ) ∈ J := ⟨le_rfl,hV0.le⟩
  have hV : V0 ∈ J := ⟨hV0.le,le_rfl⟩
  have hχ0 : χ (W 0) = H 0 := congrArg H (hW.leftInvOn h0)
  have hχV : χ (W V0) = H V0 := congrArg H (hW.leftInvOn hV)
  have hχ := bnc01_diffeomorphism_comp hW.symm (bnc01_common_compact_charts hn hStar hV0).1
  change IsIncrDiffeoOn 4 χ _ Jw (Icc (H 0) (H V0)) at hχ
  rw [← hχ0,← hχV] at hχ
  have hid := bnasmB2_native_exterior_overlap d hχ (hχ0.symm ▸ hseam) hsol hpos htr
  have hcompact : IsCompact (kR uIn a (W 0) (W V0)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := hcompact.bddAbove_image hsol.2.2.1.continuousOn
  refine bnasmB2_native_exterior_of_covered_lower_polygon hn hV0 hStar hW d hcorner B ?_ N
  intro p hp hpd
  have hq : (p.1,W p.2) ∈ kR uIn a (W 0) (W V0) := ⟨hp.1,hW.mapsTo hp.2⟩
  have hχp : χ (W p.2) = H p.2 := congrArg H (hW.leftInvOn hp.2)
  have hEq := (hid _ hq (hχp.symm ▸ hpd)).1
  exact hEq ▸ hB ⟨(p.1,W p.2),hq,rfl⟩

end CriticalCollapse.BnChainA
