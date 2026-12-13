module

public import CriticalCollapse.Proofs.Vc218.LeftStrip
public import CriticalCollapse.Proofs.Vc218.Glue

@[expose] public section
namespace CriticalCollapse.Vc218
open Set Filter Topology LocRi191 Goursat

/-- Graph node GT-CONT-RM: glue the full-height left
strip to the old rectangle. The resulting full rectangle development has the
same induced data from d, and agrees with e on the entire old rectangle. -/
theorem gtContRM_leftEnlarge {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ uM uS XM : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM uM uS XM)
      (Geom.dataM uM uS XM) centerLine a Ωd rd φd)
    (hR : Geom.kR u₁ u₂ ξ₁ ξ₂ ⊆ Geom.kM uM uS XM \ centerLine)
    (hdata : Geom.dataR u₁ u₂ ξ₁ ξ₂ ⊆ d.domain)
    (e : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
      (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a d.lapse d.radius d.scalar)
    (hu1 : uM < u₁) (hu12 : u₁ < u₂) (hξ12 : ξ₁ < ξ₂)
    (hc : (u₁,ξ₂) ∈ e.domain) :
    ∃ uA : ℝ, uM ≤ uA ∧ uA < u₁ ∧
      Geom.kR uA u₂ ξ₁ ξ₂ ⊆ Geom.kM uM uS XM \ centerLine ∧
      Geom.dataR uA u₂ ξ₁ ξ₂ ⊆ d.domain ∧
      ∃ f : BackwardDevelopment k Λ (Geom.kR uA u₂ ξ₁ ξ₂)
        (Geom.dataR uA u₂ ξ₁ ξ₂) ∅ a d.lapse d.radius d.scalar,
        f.domain = Geom.kR uA u₂ ξ₁ ξ₂ ∧
        EqOn f.lapse e.lapse (Geom.kR u₁ u₂ ξ₁ ξ₂) ∧
        EqOn f.radius e.radius (Geom.kR u₁ u₂ ξ₁ ξ₂) ∧
        EqOn f.scalar e.scalar (Geom.kR u₁ u₂ ξ₁ ξ₂) := by
  obtain ⟨uA,u₀,r₀,X,hAM,hA1,h10,h02,hr₀,hX,hXp,hXL,hXB,hdataA⟩ :=
    gtContRM_leftStrip d hR hdata e hu1 hu12 hξ12 hc
  let R := Geom.kR u₁ u₂ ξ₁ ξ₂
  let P := Icc uA u₀ ×ˢ Icc ξ₁ ξ₂
  let Q := Icc u₁ u₀ ×ˢ Icc ξ₁ ξ₂
  let E := Geom.kR uA u₂ ξ₁ ξ₂
  have hRe : R ⊆ e.domain := fun q hq => e.past.2 _ hc q hq ⟨hq.1.1,hq.2.2⟩
  have hUR : UniqueDiffOn ℝ R := (uniqueDiffOn_Icc hu12).prod (uniqueDiffOn_Icc hξ12)
  have hse := Model2.isDoubleNullSolution_mono e.solution hRe hUR
  have hUQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc h10).prod (uniqueDiffOn_Icc hξ12)
  have hQP : Q ⊆ P := fun p hp => ⟨⟨hA1.le.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have hQR : Q ⊆ R := fun p hp => ⟨⟨hp.1.1,hp.1.2.trans h02.le⟩,hp.2⟩
  have hQX := Model2.isDoubleNullSolution_mono hX hQP hUQ
  have hQe := Model2.isDoubleNullSolution_mono hse hQR hUQ
  have hQI : uIcc u₀ u₁ ×ˢ uIcc ξ₁ ξ₂ = Q := by
    simp only [Q,uIcc_of_ge h10.le,uIcc_of_le hξ12.le]
  have heqAll := Bnc181.bnc04_rectangle_eq h10.ne' hξ12.ne hQX hQe
    (by rw [hQI])
    (fun p hp => hr₀.trans_le (hXp p (hQP (hQI ▸ hp))))
    (fun p hp => e.positive p (hRe (hQR (hQI ▸ hp))) (by simp))
    (fun v hv => by
      have hv' : v ∈ Icc ξ₁ ξ₂ := by simpa only [uIcc_of_le hξ12.le] using hv
      rw [hXL v hv']
      simp only [Real.exp_log (e.solution.2.2.2.2.2.1 _ (hRe (show (u₀,v) ∈ R from ⟨⟨h10.le,h02.le⟩,hv'⟩)))]
      exact ⟨trivial,trivial,trivial⟩)
    (fun u hu => by
      have hu' : u ∈ Icc u₁ u₀ := by simpa only [uIcc_of_ge h10.le] using hu
      have hd : ((u,ξ₁) : ℝ × ℝ) ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ :=
        Or.inr ⟨⟨hu'.1,hu'.2.trans h02.le⟩,rfl⟩
      rw [hXB u ⟨hA1.le.trans hu'.1,hu'.2⟩]
      simp only [Real.exp_log (d.solution.2.2.2.2.2.1 _ (hdata hd))]
      exact ⟨(e.data.1 hd).symm,(e.data.2.1 hd).symm,(e.data.2.2 hd).symm⟩)
  have heq : EqOn (fun p => Real.exp (X p).2.1) e.lapse Q ∧
      EqOn (fun p => (X p).1) e.radius Q ∧ EqOn (fun p => (X p).2.2) e.scalar Q :=
    ⟨fun p hp => (heqAll p (hQI.symm ▸ hp)).1,
      fun p hp => (heqAll p (hQI.symm ▸ hp)).2.1,
      fun p hp => (heqAll p (hQI.symm ▸ hp)).2.2⟩
  obtain ⟨Ω,r,φ,hsol,heP,heR⟩ := gtContRM_glueU hA1 h10 h02 hξ12 hX hse heq
  have hcorn := hR (show ((u₂,ξ₁) : ℝ × ℝ) ∈ R from
    ⟨⟨hu12.le,le_rfl⟩,le_rfl,hξ12.le⟩)
  have hu2ξ : u₂ < ξ₁ := lt_of_le_of_ne hcorn.1.2.2.1 hcorn.2
  have hξX : ξ₂ ≤ XM := (hR (show ((u₂,ξ₂) : ℝ × ℝ) ∈ R from
    ⟨⟨hu12.le,le_rfl⟩,hξ12.le,le_rfl⟩)).1.2.2.2
  have hEK : E ⊆ Geom.kM uM uS XM \ centerLine := by
    intro p hp
    refine ⟨⟨hAM.trans hp.1.1,hp.1.2.trans hcorn.1.2.1,
      (hp.1.2.trans_lt (hu2ξ.trans_le hp.2.1)).le,hp.2.2.trans hξX⟩,?_⟩
    intro hΓ
    have : p.1 = p.2 := hΓ
    linarith [hp.1.2,hp.2.1]
  have hdataNew : EqOn Ω d.lapse (Geom.dataR uA u₂ ξ₁ ξ₂) ∧
      EqOn r d.radius (Geom.dataR uA u₂ ξ₁ ξ₂) ∧
      EqOn φ d.scalar (Geom.dataR uA u₂ ξ₁ ξ₂) := by
    have hh (p : ℝ × ℝ) (hp : p ∈ Geom.dataR uA u₂ ξ₁ ξ₂) :
        Ω p = d.lapse p ∧ r p = d.radius p ∧ φ p = d.scalar p := by
      rcases hp with hp | hp
      · have hd : p ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ := Or.inl hp
        have hpR : p ∈ R := ⟨⟨hp.1 ▸ hu12.le,hp.1 ▸ le_rfl⟩,hp.2⟩
        exact ⟨(heR.1 hpR).trans (e.data.1 hd),
          (heR.2.1 hpR).trans (e.data.2.1 hd),(heR.2.2 hpR).trans (e.data.2.2 hd)⟩
      · by_cases hu : u₁ ≤ p.1
        · have hd : p ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ := Or.inr ⟨⟨hu,hp.1.2⟩,hp.2⟩
          have hpR : p ∈ R := ⟨⟨hu,hp.1.2⟩,hp.2 ▸ le_rfl,hp.2 ▸ hξ12.le⟩
          exact ⟨(heR.1 hpR).trans (e.data.1 hd),
            (heR.2.1 hpR).trans (e.data.2.1 hd),(heR.2.2 hpR).trans (e.data.2.2 hd)⟩
        · have hpP : p ∈ P := ⟨⟨hp.1.1,(lt_of_not_ge hu).le.trans h10.le⟩,
            hp.2 ▸ le_rfl,hp.2 ▸ hξ12.le⟩
          have hed := hXB p.1 hpP.1
          have hpair : (p.1,ξ₁) = p := Prod.ext rfl hp.2.symm
          rw [hpair] at hed
          have hpos := d.solution.2.2.2.2.2.1 p (hdataA (Or.inr hp))
          exact ⟨(heP.1 hpP).trans (by change Real.exp (X p).2.1 = _; rw [hed,Real.exp_log hpos]),
            (heP.2.1 hpP).trans (congrArg Prod.fst hed),
            (heP.2.2 hpP).trans (congrArg (fun z => z.2.2) hed)⟩
    exact ⟨fun p hp => (hh p hp).1,fun p hp => (hh p hp).2.1,fun p hp => (hh p hp).2.2⟩
  have hcontains : Geom.dataR uA u₂ ξ₁ ξ₂ ⊆ E := by
    intro p hp
    rcases hp with hp | hp
    · exact ⟨⟨hp.1 ▸ (hA1.trans hu12).le,hp.1 ▸ le_rfl⟩,hp.2⟩
    · exact ⟨hp.1,hp.2 ▸ le_rfl,hp.2 ▸ hξ12.le⟩
  have hpos : ∀ p ∈ E, p ∉ (∅ : Set (ℝ × ℝ)) → 0 < r p := by
    intro p hp _
    by_cases hu : u₁ ≤ p.1
    · have hpR : p ∈ R := ⟨⟨hu,hp.1.2⟩,hp.2⟩
      rw [heR.2.1 hpR]
      exact e.positive p (hRe hpR) (by simp)
    · have hpP : p ∈ P := ⟨⟨hp.1.1,(lt_of_not_ge hu).le.trans h10.le⟩,hp.2⟩
      rw [heP.2.1 hpP]
      exact hr₀.trans_le (hXp p hpP)
  let f : BackwardDevelopment k Λ E (Geom.dataR uA u₂ ξ₁ ξ₂) ∅ a
      d.lapse d.radius d.scalar :=
    ⟨E,Ω,r,φ,subset_rfl,⟨univ,isOpen_univ,by simp⟩,
      ⟨subset_rfl,fun _ _ _ hq _ => hq⟩,hcontains,hsol,hdataNew,hpos,
      fun _ hp => False.elim hp.2⟩
  exact ⟨uA,hAM,hA1,hEK,hdataA,f,rfl,heR⟩

end CriticalCollapse.Vc218
