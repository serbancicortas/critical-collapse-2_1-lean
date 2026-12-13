module

public import CriticalCollapse.Proofs.Ap263.Strip
public import CriticalCollapse.Proofs.Bnc181.CentreRect

@[expose] public section
namespace CriticalCollapse.Ap263
open Set

/-- Graph node GT-LE-OPEN: GT-17 identifies
the corner and strip solutions on their entire closed overlap. The positive
corner radius needed by uniqueness follows from its frozen RC condition. -/
theorem gtLeOpen_overlap {Λ rIn δ η r₀ : ℝ} {φd : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    {X : ℝ × ℝ → ℝ × ℝ × ℝ}
    (_hr : 0 < rIn) (hδ : 0 < δ) (hδR : δ ≤ 2*rIn)
    (hη : 0 < η) (hηδ : η ≤ δ/4) (hr₀ : 0 < r₀)
    (hφd : ContDiffOn ℝ 2 φd (Icc 0 rIn))
    (hc : IsDevelopment 2 Λ (δ/2) φd (domainOfDependence (δ/2)) Ω r φ)
    (hs : IsDoubleNullSolution 2 Λ (Icc 0 η ×ˢ Icc (δ/2) (2*rIn))
      (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2))
    (hpos : ∀ p ∈ Icc 0 η ×ˢ Icc (δ/2) (2*rIn), r₀ ≤ (X p).1)
    (hXL : ∀ v ∈ Icc (δ/2) (2*rIn), X (0,v) = forwardConeDatum rIn φd v)
    (hXB : ∀ u ∈ Icc 0 η, X (u,δ/2) = cornerTraceDatum δ Ω r φ u) :
    EqOn Ω (fun p => Real.exp (X p).2.1)
      (domainOfDependence (δ/2) ∩ (Icc 0 η ×ˢ Icc (δ/2) (2*rIn))) ∧
    EqOn r (fun p => (X p).1)
      (domainOfDependence (δ/2) ∩ (Icc 0 η ×ˢ Icc (δ/2) (2*rIn))) ∧
    EqOn φ (fun p => (X p).2.2)
      (domainOfDependence (δ/2) ∩ (Icc 0 η ×ˢ Icc (δ/2) (2*rIn))) := by
  let R := Icc 0 η ×ˢ Icc (δ/2) δ
  have hv : δ/2 < δ := by linarith
  have hR : UniqueDiffOn ℝ R := (uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hv)
  have hRC : R ⊆ domainOfDependence (δ/2) := by
    intro p hp
    exact ⟨hp.1.1,by linarith [hp.1.2,hp.2.1],by change p.2 ≤ 2*(δ/2); linarith [hp.2.2]⟩
  have hRS : R ⊆ Icc 0 η ×ˢ Icc (δ/2) (2*rIn) :=
    fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans hδR⟩
  have hcR := Model2.isDoubleNullSolution_mono hc.2.2.2.2.2.1 hRC hR
  have hsR := Model2.isDoubleNullSolution_mono hs hRS hR
  have hposc : ∀ p ∈ R, 0 < r p := by
    intro p hp
    have hh := hc.2.2.2.2.2.2.1 p (hRC hp)
    exact lt_of_le_of_ne hh.1 (Ne.symm (fun he => by
      have hh' : p.1 = p.2 := hh.2.mp he
      linarith [hp.1.2,hp.2.1]))
  have hEq : ∀ p ∈ R, Ω p = Real.exp (X p).2.1 ∧ r p = (X p).1 ∧ φ p = (X p).2.2 := by
    suffices H : ∀ p ∈ uIcc 0 η ×ˢ uIcc (δ/2) δ,
        Ω p = Real.exp (X p).2.1 ∧ r p = (X p).1 ∧ φ p = (X p).2.2 by
      simpa only [uIcc_of_le hη.le,uIcc_of_le hv.le] using H
    apply Bnc181.bnc04_rectangle_eq hη.ne hv.ne hcR hsR
      (by simp only [uIcc_of_le hη.le,uIcc_of_le hv.le]; exact Subset.rfl)
      (by simpa only [uIcc_of_le hη.le,uIcc_of_le hv.le] using hposc)
      (by
        intro p hp
        have hpR : p ∈ R := by simpa only [uIcc_of_le hη.le,uIcc_of_le hv.le] using hp
        exact hr₀.trans_le (hpos p (hRS hpR)))
    · intro v hv'
      have hvm : v ∈ Icc (δ/2) δ := by simpa only [uIcc_of_le hv.le] using hv'
      have hvC : v ∈ Icc 0 δ := ⟨by linarith [hvm.1],hvm.2⟩
      have hvS : v ∈ Icc (δ/2) (2*rIn) := ⟨hvm.1,hvm.2.trans hδR⟩
      have ht : (r (0,v),Real.log (Ω (0,v)),φ (0,v)) = X (0,v) :=
        (forwardConeDatum_agrees hδ hδR hφd hc v hvC).trans (hXL v hvS).symm
      have hΩp := hc.2.2.2.2.2.1.2.2.2.2.2.1 (0,v) (hRC ⟨⟨le_rfl,hη.le⟩,hvm⟩)
      refine ⟨?_,congrArg Prod.fst ht,congrArg (fun z => z.2.2) ht⟩
      calc Ω (0,v) = Real.exp (Real.log (Ω (0,v))) := (Real.exp_log hΩp).symm
        _ = _ := congrArg Real.exp (congrArg (fun z => z.2.1) ht)
    · intro u hu'
      have hum : u ∈ Icc 0 η := by simpa only [uIcc_of_le hη.le] using hu'
      have ht : (r (u,δ/2),Real.log (Ω (u,δ/2)),φ (u,δ/2)) = X (u,δ/2) := (hXB u hum).symm
      have hΩp := hc.2.2.2.2.2.1.2.2.2.2.2.1 (u,δ/2) (hRC ⟨hum,le_rfl,hv.le⟩)
      refine ⟨?_,congrArg Prod.fst ht,congrArg (fun z => z.2.2) ht⟩
      calc Ω (u,δ/2) = Real.exp (Real.log (Ω (u,δ/2))) := (Real.exp_log hΩp).symm
        _ = _ := congrArg Real.exp (congrArg (fun z => z.2.1) ht)
  have hsub : domainOfDependence (δ/2) ∩ (Icc 0 η ×ˢ Icc (δ/2) (2*rIn)) ⊆ R := by
    intro p hp
    exact ⟨hp.2.1,hp.2.2.1,by have := hp.1.2.2; change p.2 ≤ 2*(δ/2) at this; linarith⟩
  exact ⟨fun p hp => (hEq p (hsub hp)).1,fun p hp => (hEq p (hsub hp)).2.1,
    fun p hp => (hEq p (hsub hp)).2.2⟩

end CriticalCollapse.Ap263
