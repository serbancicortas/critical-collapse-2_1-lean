module

public import CriticalCollapse.Proofs.BnChainA.TruncatedMixedDevelopment
public import CriticalCollapse.Proofs.BnChainB.Backward
public import CriticalCollapse.Proofs.RrChainD.OutgoingTraceUniqueness

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set BnChainA DoubleNull Geom LocRi191 RrChainD

/-- BNCD-H5 and BNCD-Z (LAST6-CLOSE §3.2 and BNCD-CLOSE §3.3).
The retained solution agrees on the attained part of a prescribed
mixed development after a change of chart fixing the centre. The
left vertex fixes the lapse on the whole matching cone by Raychaudhuri.
Only the retained solution needs to cover the entire polygon. -/
theorem bncdZ_retained_eq_prescribed_on_overlap
    {Λ uIn t b X : ℝ} (hΛ : Λ < 0) (hu : uIn < t) (hb : t < b)
    {χ χi a : ℝ → ℝ} {Ωd rd φd Ω r φ : ℝ × ℝ → ℝ}
    (hχ : IsIncrDiffeoOn 4 χ χi (Icc uIn b) (Icc (χ uIn) (χ b)))
    (hCentreMap : EqOn χ id (Icc uIn t)) (hbX : χ b ≤ X)
    (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a Ωd rd φd) :
    let P := kM uIn t b
    let S := Icc uIn b
    IsDoubleNullSolution 3 Λ P Ω r φ →
    (∀ p ∈ P, p ∉ centerLine → 0 < r p) →
    (∀ p ∈ P ∩ centerLine, r p = 0 ∧ partialV P r p = 1/2 ∧ Ω p = 1 ∧ φ p = a p.1) →
    (∀ y ∈ Icc t b, 0 < partialV P r (t,y)) →
    (∀ y ∈ Icc t b, r (t,y) = d.radius (t,χ y) ∧ φ (t,y) = d.scalar (t,χ y)) →
    ∀ p ∈ P, (p.1,χ p.2) ∈ d.domain →
      Ω p = paperChartLapse S χ d.lapse p ∧
      r p = paperChartField χ d.radius p ∧ φ p = paperChartField χ d.scalar p := by
  intro P S hSol hPos hCentre hSlope hTrace
  have htχ : χ t = t := hCentreMap ⟨hu.le,le_rfl⟩
  have hbχ : t < χ b := by
    rw [← htχ]
    exact hχ.strictMonoOn ⟨hu.le,hb.le⟩ ⟨hu.le.trans hb.le,le_rfl⟩ hb
  let d₀ := bnasm_truncateMixedDevelopment hu hbχ hbX d
  let e := bnasm_pullbackMixedDevelopment hu hb hχ hCentreMap d₀
  have hCone (y : ℝ) (hy : y ∈ Icc t b) : (t,y) ∈ P := ⟨hu.le,le_rfl,hy.1,hy.2⟩
  have hConeE (y : ℝ) (hy : y ∈ Icc t b) : (t,y) ∈ e.domain :=
    e.contains (Or.inr ⟨rfl,hy⟩)
  have hVtx : (t,t) ∈ P ∩ centerLine := ⟨hCone t ⟨le_rfl,hb.le⟩,rfl⟩
  have hVtxE : (t,t) ∈ e.domain ∩ centerLine := ⟨hConeE t ⟨le_rfl,hb.le⟩,rfl⟩
  have hRay := strip2G_outgoingLapse_unique hb e.solution hSol hConeE hCone
    (fun y hy => (hTrace y hy).1.symm) (fun y hy => (hTrace y hy).2.symm) hSlope
    ((e.centre _ hVtxE).2.2.1.trans (hCentre _ hVtx).2.2.1.symm)
  have hData : ∀ p ∈ dataM uIn t b, e.lapse p = Ω p ∧ e.radius p = r p ∧ e.scalar p = φ p := by
    rintro ⟨u,y⟩ (hc | ho)
    · change u = y ∧ u ∈ Icc uIn t at hc
      rw [← hc.1]
      have hp : (u,u) ∈ P ∩ centerLine := ⟨⟨hc.2.1,hc.2.2,le_rfl,hc.2.2.trans hb.le⟩,rfl⟩
      have he : (u,u) ∈ e.domain ∩ centerLine :=
        ⟨e.contains (Or.inl ⟨rfl,hc.2⟩),rfl⟩
      obtain ⟨hr,_,hO,hφ⟩ := hCentre _ hp
      obtain ⟨hr',_,hO',hφ'⟩ := e.centre _ he
      exact ⟨hO'.trans hO.symm,hr'.trans hr.symm,hφ'.trans hφ.symm⟩
    · change u = t ∧ y ∈ Icc t b at ho
      rw [ho.1]
      exact ⟨hRay y ho.2,(hTrace y ho.2).1.symm,(hTrace y ho.2).2.symm⟩
  let full : BackwardDevelopment 3 Λ P (dataM uIn t b) centerLine a Ω r φ :=
    { domain := P
      lapse := Ω
      radius := r
      scalar := φ
      sub := subset_rfl
      relativeOpen := ⟨univ,isOpen_univ,by simp⟩
      past := ⟨subset_rfl,fun _ _ _ h _ => h⟩
      contains := by
        rintro p (hp | hp)
        · exact ⟨hp.2.1,hp.2.2,hp.1.le,hp.1.symm ▸ hp.2.2.trans hb.le⟩
        · exact ⟨hp.1.symm ▸ hu.le,hp.1.le,hp.1.symm ▸ hp.2.1,hp.2.2⟩
      solution := hSol
      data := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
      positive := hPos
      centre := hCentre }
  let ref : BackwardDevelopment 3 Λ P (dataM uIn t b) centerLine a Ω r φ :=
    { domain := e.domain
      lapse := e.lapse
      radius := e.radius
      scalar := e.scalar
      sub := e.sub
      relativeOpen := e.relativeOpen
      past := e.past
      contains := e.contains
      solution := e.solution
      data := ⟨fun _ hp => (hData _ hp).1,fun _ hp => (hData _ hp).2.1,fun _ hp => (hData _ hp).2.2⟩
      positive := e.positive
      centre := e.centre }
  obtain ⟨hL,hR,hF⟩ := gtContU_mixed_overlap hΛ full ref
  intro p hp he
  have hp₁ : p.1 ∈ Icc uIn t := ⟨hp.1,hp.2.1⟩
  have hp₂ : p.2 ∈ S := ⟨hp.1.trans hp.2.2.1,hp.2.2.2⟩
  have hχ₁ : χ p.1 = p.1 := hCentreMap hp₁
  have hle := hχ.strictMonoOn.monotoneOn ⟨hp₁.1,hp₁.2.trans hb.le⟩ hp₂ hp.2.2.1
  rw [hχ₁] at hle
  have hpE : p ∈ e.domain := ⟨hp,he,hp.1,hp.2.1,hle,(hχ.mapsTo hp₂).2⟩
  exact ⟨hL ⟨hp,hpE⟩,hR ⟨hp,hpE⟩,hF ⟨hp,hpE⟩⟩

end CriticalCollapse.BnChainB
