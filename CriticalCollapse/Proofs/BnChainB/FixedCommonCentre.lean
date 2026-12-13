module

public import CriticalCollapse.Proofs.BnChainA.SourceChartContinuation
public import CriticalCollapse.Proofs.BnChainA.CoordinateFamilyJets

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set B0 BnChainA DoubleNull Geom

/-- Graph nodes BN-05 and BNCD-R (BN-CONTINUITY §3.1 and BNCD-CLOSE
§3.2). Two BNC-01 interpolations on one retained physical domain give
a closed null reparametrization. The transition fixes the centre and
has derivative one there, so it preserves the centre normalization. -/
theorem bn05_change_common_chart_at_centre {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn t v₁ v₂ B : ℝ} (hut : uIn < t)
    (ht₁ : t ≤ v₁) (ht₂ : t ≤ v₂) (h₁ : v₁ < 0) (h₂ : v₂ < 0)
    (hB : 0 ≤ B) (Ω r φ : ℝ × ℝ → ℝ) (a : ℝ → ℝ) :
    let H₁ := bnc01CommonCoordinate n v₁
    let H₂ := bnc01CommonCoordinate n v₂
    let J := Icc (b0VGamma n uIn) B
    let F₁ := Function.invFunOn H₁ J
    let F₂ := Function.invFunOn H₂ J
    let P₁ := kM uIn t (H₁ B)
    let P₂ := kM uIn t (H₂ B)
    let χ := H₁ ∘ F₂
    let Ω₂ := paperChartLapse (Icc uIn (H₂ B)) χ Ω
    let r₂ := paperChartField χ r
    let φ₂ := paperChartField χ φ
    IsDoubleNullSolution 3 Λ P₁ Ω r φ →
    (∀ u ∈ Icc uIn t, r (u,u) = 0 ∧ Ω (u,u) = 1 ∧
      partialV P₁ r (u,u) = 1/2 ∧ hawkingMass Λ P₁ Ω r (u,u) = 0 ∧ φ (u,u) = a u) →
    IsDoubleNullSolution 3 Λ P₂ Ω₂ r₂ φ₂ ∧
    (∀ u ∈ Icc uIn t, r₂ (u,u) = 0 ∧ Ω₂ (u,u) = 1 ∧
      partialV P₂ r₂ (u,u) = 1/2 ∧ hawkingMass Λ P₂ Ω₂ r₂ (u,u) = 0 ∧ φ₂ (u,u) = a u) ∧
    (∀ x ∈ J, ∀ u : ℝ, r₂ (u,H₂ x) = r (u,H₁ x) ∧
      φ₂ (u,H₂ x) = φ (u,H₁ x)) := by
  intro H₁ H₂ J F₁ F₂ P₁ P₂ χ Ω₂ r₂ φ₂ hSol hC
  let I := Icc uIn t
  let S₁ := Icc uIn (H₁ B)
  let S₂ := Icc uIn (H₂ B)
  let D := bndRetainedOldV n uIn t B
  have R₁ : IsNullReparam 4 id id H₁ F₁ I I J S₁ D P₁ :=
    (bndO1_source_chart hn hut ht₁ h₁ hB).2
  have R₂ : IsNullReparam 4 id id H₂ F₂ I I J S₂ D P₂ :=
    (bndO1_source_chart hn hut ht₂ h₂ hB).2
  have hχ : IsIncrDiffeoOn 4 χ (H₂ ∘ F₁) S₂ S₁ :=
    bnc01_diffeomorphism_comp R₂.hg.symm R₁.hg
  have hEq : paperChartDomain I S₂ χ P₁ = P₂ := by
    ext p
    constructor
    · rintro ⟨hp,hOne⟩
      change (p.1,H₁ (F₂ p.2)) ∈ P₁ at hOne
      have he : F₁ (H₁ (F₂ p.2)) = F₂ p.2 := R₁.hg.leftInvOn (R₂.hg.mapsTo_inv hp.2)
      have hOld := (R₁.mem hOne).1
      change (p.1,F₁ (H₁ (F₂ p.2))) ∈ D at hOld
      rw [he] at hOld
      have hNew := (R₂.mem_image hOld).1
      change (p.1,H₂ (F₂ p.2)) ∈ P₂ at hNew
      rw [R₂.hg.rightInvOn hp.2] at hNew
      exact hNew
    · intro hp
      have hOld : (p.1,F₂ p.2) ∈ D := (R₂.mem hp).1
      exact ⟨R₂.symm.sub hp,(R₁.mem_image hOld).1⟩
  have hI : I.Nontrivial :=
    ⟨uIn,⟨le_rfl,hut.le⟩,t,⟨hut.le,le_rfl⟩,hut.ne⟩
  have RC := bn05_chart_from_diffeo ordConnected_Icc hI hχ R₁.symm.sub
  have hSol₂ := bn05_paper_representation RC hSol
  rw [hEq] at RC hSol₂
  have htTop₁ : t < H₁ B := by
    rw [← (show H₁ (b0VGamma n t) = t from bnc01_common_centre hn h₁ ht₁)]
    exact (bnc01_common_smooth hn h₁).2.1 ((b0Vchart_neg (ht₁.trans_lt h₁)).trans_le hB)
  have htTop₂ : t < H₂ B := by
    rw [← (show H₂ (b0VGamma n t) = t from bnc01_common_centre hn h₂ ht₂)]
    exact (bnc01_common_smooth hn h₂).2.1 ((b0Vchart_neg (ht₂.trans_lt h₂)).trans_le hB)
  have hId : EqOn χ id I := by
    intro u hu
    have hb : b0VGamma n u ∈ J :=
      ⟨(b0Vchart_le_iff hn (hut.le.trans_lt (ht₂.trans_lt h₂))
        (hu.2.trans_lt (ht₂.trans_lt h₂))).2 hu.1,
        (b0Vchart_neg (hu.2.trans_lt (ht₂.trans_lt h₂))).le.trans hB⟩
    have e₂ : H₂ (b0VGamma n u) = u := bnc01_common_centre hn h₂ (hu.2.trans ht₂)
    have e₁ : H₁ (b0VGamma n u) = u := bnc01_common_centre hn h₁ (hu.2.trans ht₁)
    change H₁ (F₂ u) = u
    have he : F₂ u = b0VGamma n u :=
      (congrArg F₂ e₂.symm).trans (R₂.hg.leftInvOn hb)
    exact (congrArg H₁ he).trans e₁
  have hIS : I ⊆ S₂ := Icc_subset_Icc_right htTop₂.le
  have hJac {u : ℝ} (hu : u ∈ I) : derivWithin χ S₂ u = 1 := by
    have hd := (hχ.contDiffOn.differentiableOn (by norm_num) u (hIS hu)).hasDerivWithinAt
    have hdI := (hd.mono hIS).derivWithin (uniqueDiffOn_Icc hut _ hu)
    rw [← hdI,derivWithin_congr hId (hId hu)]
    exact (hasDerivWithinAt_id u I).derivWithin (uniqueDiffOn_Icc hut _ hu)
  refine ⟨hSol₂,?_,?_⟩
  · intro u hu
    have hp : (u,u) ∈ P₂ := ⟨hu.1,hu.2,le_rfl,hu.2.trans htTop₂.le⟩
    have hPoint : χ u = u := hId hu
    have hLapse : Ω₂ (u,u) = Ω (u,u) := by
      change Ω (u,χ u)*derivWithin χ S₂ u = Ω (u,u)
      rw [hPoint,hJac hu,mul_one]
    have hPart := partials_r_of_reparam (k := 3) RC (by norm_num) hSol₂.2.1
      (hSol₂.2.2.2.1.of_le (by norm_num)) (fun _ _ => rfl) hp
    have hi : derivWithin (id : ℝ → ℝ) I u = 1 :=
      (hasDerivWithinAt_id u I).derivWithin (uniqueDiffOn_Icc hut _ hu)
    have hInv : derivWithin (H₂ ∘ F₁) S₁ u = 1 := by
      have hIS₁ : I ⊆ S₁ := Icc_subset_Icc_right htTop₁.le
      have hInvId : EqOn (H₂ ∘ F₁) id I := by
        intro w hw
        have h := hχ.leftInvOn (hIS hw)
        rw [hId hw] at h
        exact h
      have hd := (hχ.symm.contDiffOn.differentiableOn (by norm_num) u (hIS₁ hu)).hasDerivWithinAt
      have hdI := (hd.mono hIS₁).derivWithin (uniqueDiffOn_Icc hut _ hu)
      rw [← hdI,derivWithin_congr hInvId (hInvId hu)]
      exact hi
    change partialU P₁ r (u,χ u) =
        derivWithin id I u * partialU P₂ r₂ (u,u) ∧
      partialV P₁ r (u,χ u) =
        derivWithin (H₂ ∘ F₁) S₁ (χ u) * partialV P₂ r₂ (u,u) at hPart
    rw [hPoint,hi,hInv,one_mul,one_mul] at hPart
    obtain ⟨hr,hO,hv,hm,hφ⟩ := hC u hu
    have hrEq : r₂ (u,u) = r (u,u) := by
      change r (u,χ u) = r (u,u)
      rw [hPoint]
    have hφEq : φ₂ (u,u) = φ (u,u) := by
      change φ (u,χ u) = φ (u,u)
      rw [hPoint]
    refine ⟨hrEq.trans hr,hLapse.trans hO,hPart.2.symm.trans hv,?_,hφEq.trans hφ⟩
    change hawkingMass Λ P₂ Ω₂ r₂ (u,u) = 0
    unfold hawkingMass
    rw [hLapse,hrEq,← hPart.1,← hPart.2]
    exact hm
  · intro x hx u
    have he : χ (H₂ x) = H₁ x := congrArg H₁ (R₂.hg.leftInvOn hx)
    change r (u,χ (H₂ x)) = r (u,H₁ x) ∧ φ (u,χ (H₂ x)) = φ (u,H₁ x)
    rw [he]
    exact ⟨rfl,rfl⟩

end CriticalCollapse.BnChainB
