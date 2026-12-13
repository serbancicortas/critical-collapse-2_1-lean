module

public import CriticalCollapse.Proofs.Vc218.TopStrip
public import CriticalCollapse.Proofs.Vc218.Glue

@[expose] public section
namespace CriticalCollapse.Vc218
open Set Filter Topology LocRi191 Goursat

/-- Graph node GT-CONT-RM: glue the full-width top
strip to the old rectangle, preserving all induced data and old fields. -/
theorem gtContRM_topEnlarge {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ uM uS XM : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM uM uS XM)
      (Geom.dataM uM uS XM) centerLine a Ωd rd φd)
    (hR : Geom.kR u₁ u₂ ξ₁ ξ₂ ⊆ Geom.kM uM uS XM \ centerLine)
    (hdata : Geom.dataR u₁ u₂ ξ₁ ξ₂ ⊆ d.domain)
    (e : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
      (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a d.lapse d.radius d.scalar)
    (hξX : ξ₂ < XM) (hu12 : u₁ < u₂) (hξ12 : ξ₁ < ξ₂)
    (hc : (u₁,ξ₂) ∈ e.domain) :
    ∃ ξA : ℝ, ξ₂ < ξA ∧ ξA ≤ XM ∧
      Geom.kR u₁ u₂ ξ₁ ξA ⊆ Geom.kM uM uS XM \ centerLine ∧
      Geom.dataR u₁ u₂ ξ₁ ξA ⊆ d.domain ∧
      ∃ f : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξA)
        (Geom.dataR u₁ u₂ ξ₁ ξA) ∅ a d.lapse d.radius d.scalar,
        f.domain = Geom.kR u₁ u₂ ξ₁ ξA ∧
        EqOn f.lapse e.lapse (Geom.kR u₁ u₂ ξ₁ ξ₂) ∧
        EqOn f.radius e.radius (Geom.kR u₁ u₂ ξ₁ ξ₂) ∧
        EqOn f.scalar e.scalar (Geom.kR u₁ u₂ ξ₁ ξ₂) := by
  obtain ⟨ξ₀,ξA,r₀,X,h10,h02,h2A,hAX,hr₀,hX,hXp,hXL,hXB,hdataA⟩ :=
    gtContRM_topStrip d hR hdata e hξX hu12 hξ12 hc
  let R := Geom.kR u₁ u₂ ξ₁ ξ₂
  let P := Icc u₁ u₂ ×ˢ Icc ξ₀ ξA
  let Q := Icc u₁ u₂ ×ˢ Icc ξ₀ ξ₂
  let E := Geom.kR u₁ u₂ ξ₁ ξA
  have hRe : R ⊆ e.domain := fun q hq => e.past.2 _ hc q hq ⟨hq.1.1,hq.2.2⟩
  have hUR : UniqueDiffOn ℝ R := (uniqueDiffOn_Icc hu12).prod (uniqueDiffOn_Icc hξ12)
  have hse := Model2.isDoubleNullSolution_mono e.solution hRe hUR
  have hUQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu12).prod (uniqueDiffOn_Icc h02)
  have hQP : Q ⊆ P := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans h2A.le⟩
  have hQR : Q ⊆ R := fun p hp => ⟨hp.1,h10.le.trans hp.2.1,hp.2.2⟩
  have hQX := Model2.isDoubleNullSolution_mono hX hQP hUQ
  have hQe := Model2.isDoubleNullSolution_mono hse hQR hUQ
  have hQI : uIcc u₂ u₁ ×ˢ uIcc ξ₀ ξ₂ = Q := by
    simp only [Q,uIcc_of_ge hu12.le,uIcc_of_le h02.le]
  have heqAll := Bnc181.bnc04_rectangle_eq hu12.ne' h02.ne hQX hQe
    (by rw [hQI])
    (fun p hp => hr₀.trans_le (hXp p (hQP (hQI ▸ hp))))
    (fun p hp => e.positive p (hRe (hQR (hQI ▸ hp))) (by simp))
    (fun v hv => by
      have hv' : v ∈ Icc ξ₀ ξ₂ := by simpa only [uIcc_of_le h02.le] using hv
      have hd : ((u₂,v) : ℝ × ℝ) ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ :=
        Or.inl ⟨rfl,h10.le.trans hv'.1,hv'.2⟩
      rw [hXL v ⟨hv'.1,hv'.2.trans h2A.le⟩]
      simp only [Real.exp_log (d.solution.2.2.2.2.2.1 _ (hdata hd))]
      exact ⟨(e.data.1 hd).symm,(e.data.2.1 hd).symm,(e.data.2.2 hd).symm⟩)
    (fun u hu => by
      have hu' : u ∈ Icc u₁ u₂ := by simpa only [uIcc_of_ge hu12.le] using hu
      rw [hXB u hu']
      simp only [Real.exp_log (e.solution.2.2.2.2.2.1 _
        (hRe (show (u,ξ₀) ∈ R from ⟨hu',h10.le,h02.le⟩)))]
      exact ⟨trivial,trivial,trivial⟩)
  have heq : EqOn e.lapse (fun p => Real.exp (X p).2.1) Q ∧
      EqOn e.radius (fun p => (X p).1) Q ∧ EqOn e.scalar (fun p => (X p).2.2) Q :=
    ⟨fun p hp => (heqAll p (hQI.symm ▸ hp)).1.symm,
      fun p hp => (heqAll p (hQI.symm ▸ hp)).2.1.symm,
      fun p hp => (heqAll p (hQI.symm ▸ hp)).2.2.symm⟩
  obtain ⟨Ω,r,φ,hsol,heR,heP⟩ := gtContRM_glueV h10 h02 h2A hu12 hse hX heq
  have hcorn := hR (show ((u₂,ξ₁) : ℝ × ℝ) ∈ R from
    ⟨⟨hu12.le,le_rfl⟩,le_rfl,hξ12.le⟩)
  have hu2ξ : u₂ < ξ₁ := lt_of_le_of_ne hcorn.1.2.2.1 hcorn.2
  have hM : uM ≤ u₁ := (hR (show ((u₁,ξ₁) : ℝ × ℝ) ∈ R from
    ⟨⟨le_rfl,hu12.le⟩,le_rfl,hξ12.le⟩)).1.1
  have hEK : E ⊆ Geom.kM uM uS XM \ centerLine := by
    intro p hp
    refine ⟨⟨hM.trans hp.1.1,hp.1.2.trans hcorn.1.2.1,
      (hp.1.2.trans_lt (hu2ξ.trans_le hp.2.1)).le,hp.2.2.trans hAX⟩,?_⟩
    intro hΓ
    have : p.1 = p.2 := hΓ
    linarith [hp.1.2,hp.2.1]
  have hdataNew : EqOn Ω d.lapse (Geom.dataR u₁ u₂ ξ₁ ξA) ∧
      EqOn r d.radius (Geom.dataR u₁ u₂ ξ₁ ξA) ∧
      EqOn φ d.scalar (Geom.dataR u₁ u₂ ξ₁ ξA) := by
    have hh (p : ℝ × ℝ) (hp : p ∈ Geom.dataR u₁ u₂ ξ₁ ξA) :
        Ω p = d.lapse p ∧ r p = d.radius p ∧ φ p = d.scalar p := by
      rcases hp with hp | hp
      · by_cases hv : p.2 ≤ ξ₂
        · have hd : p ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ := Or.inl ⟨hp.1,hp.2.1,hv⟩
          have hpR : p ∈ R := ⟨⟨hp.1 ▸ hu12.le,hp.1 ▸ le_rfl⟩,hp.2.1,hv⟩
          exact ⟨(heR.1 hpR).trans (e.data.1 hd),
            (heR.2.1 hpR).trans (e.data.2.1 hd),(heR.2.2 hpR).trans (e.data.2.2 hd)⟩
        · have hpP : p ∈ P := ⟨⟨hp.1 ▸ hu12.le,hp.1 ▸ le_rfl⟩,
            h02.le.trans (lt_of_not_ge hv).le,hp.2.2⟩
          have hed := hXL p.2 hpP.2
          have hpair : (u₂,p.2) = p := Prod.ext hp.1.symm rfl
          rw [hpair] at hed
          have hpos := d.solution.2.2.2.2.2.1 p (hdataA (Or.inl hp))
          exact ⟨(heP.1 hpP).trans (by change Real.exp (X p).2.1 = _; rw [hed,Real.exp_log hpos]),
            (heP.2.1 hpP).trans (congrArg Prod.fst hed),
            (heP.2.2 hpP).trans (congrArg (fun z => z.2.2) hed)⟩
      · have hd : p ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ := Or.inr hp
        have hpR : p ∈ R := ⟨hp.1,hp.2 ▸ le_rfl,hp.2 ▸ hξ12.le⟩
        exact ⟨(heR.1 hpR).trans (e.data.1 hd),
          (heR.2.1 hpR).trans (e.data.2.1 hd),(heR.2.2 hpR).trans (e.data.2.2 hd)⟩
    exact ⟨fun p hp => (hh p hp).1,fun p hp => (hh p hp).2.1,fun p hp => (hh p hp).2.2⟩
  have hcontains : Geom.dataR u₁ u₂ ξ₁ ξA ⊆ E := by
    intro p hp
    rcases hp with hp | hp
    · exact ⟨⟨hp.1 ▸ hu12.le,hp.1 ▸ le_rfl⟩,hp.2⟩
    · exact ⟨hp.1,hp.2 ▸ le_rfl,hp.2 ▸ (hξ12.trans h2A).le⟩
  have hpos : ∀ p ∈ E, p ∉ (∅ : Set (ℝ × ℝ)) → 0 < r p := by
    intro p hp _
    by_cases hv : p.2 ≤ ξ₂
    · have hpR : p ∈ R := ⟨hp.1,hp.2.1,hv⟩
      rw [heR.2.1 hpR]
      exact e.positive p (hRe hpR) (by simp)
    · have hpP : p ∈ P := ⟨hp.1,h02.le.trans (lt_of_not_ge hv).le,hp.2.2⟩
      rw [heP.2.1 hpP]
      exact hr₀.trans_le (hXp p hpP)
  let f : BackwardDevelopment k Λ E (Geom.dataR u₁ u₂ ξ₁ ξA) ∅ a
      d.lapse d.radius d.scalar :=
    ⟨E,Ω,r,φ,subset_rfl,⟨univ,isOpen_univ,by simp⟩,
      ⟨subset_rfl,fun _ _ _ hq _ => hq⟩,hcontains,hsol,hdataNew,hpos,
      fun _ hp => False.elim hp.2⟩
  exact ⟨ξA,h2A,hAX,hEK,hdataA,f,rfl,heR⟩

end CriticalCollapse.Vc218
