module

public import CriticalCollapse.Proofs.Slab266.Strip
public import CriticalCollapse.Proofs.Slab266.EdgeExtension
public import CriticalCollapse.Proofs.Slab266.Agreement
public import CriticalCollapse.Proofs.Slab266.Absorption

@[expose] public section
namespace CriticalCollapse.Slab266
open Set Geom Ap263 LocRi191

/-- Graph node GT-CONT-SLAB, rectangle construction:
the a-priori control on the known part of P and the prescribed bottom data
yield a slice-independent extension width. These are intermediate controls
to be supplied by GT-CONT-AP and compactness in the source-facing export. -/
theorem gtContSlab_rectangleStep {k : ℕ} {Λ u₁ u₂ v₁ v₂ r₀ C₁ CZ : ℝ}
    {a₀ : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kR u₁ u₂ v₁ v₂) (dataR u₁ u₂ v₁ v₂)
      ∅ a₀ Ωd rd φd) (hmax : IsMaximalBackwardDevelopment d)
    (hu : u₁ < u₂) (hv : v₁ < v₂) (hr₀ : 0 < r₀) (hC₁ : 0 < C₁)
    {P : Set (ℝ × ℝ)} (hPc : IsCompact P) (hP : IsBPast (kR u₁ u₂ v₁ v₂) P)
    (hcontrol : ∀ p ∈ d.domain ∩ P, r₀ ≤ d.radius p ∧
      firstOrderSize d.domain d.lapse d.radius d.scalar p ≤ C₁)
    (hdata : ∀ u ∈ Icc u₁ u₂, firstOrderSize d.domain d.lapse d.radius d.scalar (u,v₁) ≤ CZ) :
    ∃ a > 0, ∀ s ∈ Icc u₁ u₂,
      P ∩ {p | s < p.1} ⊆ d.domain → P ∩ {p | s-a/2 < p.1} ⊆ d.domain := by
  let N := max (2*C₁) CZ
  obtain ⟨a,ha,_,_,hstrip⟩ := gtContSlab_uniformStrip Λ (r₀/2) (v₂-v₁) N 8 2
    (by positivity) (by linarith) (by dsimp [N]; positivity) (by norm_num) (by norm_num)
  refine ⟨a,ha,?_⟩
  intro s hs hknown p hp
  by_cases hps : s < p.1
  · exact hknown ⟨hp.1,hps⟩
  have hpu : p.1 ≤ s := le_of_not_gt hps
  have hpK := hP.1 hp.1
  by_cases hpv : p.2 = v₁
  · exact d.contains (Or.inr ⟨hpK.1,hpv⟩)
  let t := min (s+a/2) u₂
  let l := s-a/2
  have hst : s ≤ t := le_min (by linarith) hs.2
  have htup : t ≤ u₂ := min_le_right _ _
  have htlo : u₁ ≤ t := hs.1.trans hst
  have hlt : max u₁ l < t := by
    apply max_lt
    · by_cases he : s = u₂
      · have ht : t = u₂ := min_eq_right (by linarith)
        rw [ht]; exact hu
      · exact hs.1.trans_lt (lt_min (by linarith) (lt_of_le_of_ne hs.2 he))
    · apply lt_min
      · dsimp [l]; linarith
      · dsimp [l]; linarith [hs.2]
  have htknown : t = u₂ ∨ s < t := by
    rcases le_total (s+a/2) u₂ with hh | hh
    · right
      change s < min (s+a/2) u₂
      rw [min_eq_left hh]
      linarith
    · exact Or.inl (min_eq_right hh)
  have hlift : (t,p.2) ∈ P := hP.2 p hp.1 (t,p.2)
    ⟨⟨htlo,htup⟩,hpK.2⟩ ⟨hpu.trans hst,le_rfl⟩
  obtain ⟨vtop,hvtop,hmaxv,hfill⟩ := gtContSlab_topSlice hPc hP ⟨p.2,hlift⟩
  have hpvtop : p.2 ≤ vtop := hmaxv p.2 hlift
  have htopK := hP.1 hvtop
  have hbt : v₁ < vtop := (lt_of_le_of_ne hpK.2.1 (Ne.symm hpv)).trans_le hpvtop
  have hline : ∀ v ∈ Icc v₁ vtop,
      (t,v) ∈ d.domain ∧ 2*(r₀/2) ≤ d.radius (t,v) ∧
        firstOrderSize d.domain d.lapse d.radius d.scalar (t,v) ≤ C₁ := by
    intro v hvm
    have hvmP := hfill v hvm.2 ⟨⟨htlo,htup⟩,hvm.1,hvm.2.trans htopK.2.2⟩
    have hvmD : (t,v) ∈ d.domain := htknown.elim
      (fun he => d.contains (Or.inl ⟨he,hvm.1,hvm.2.trans htopK.2.2⟩))
      (fun hst => hknown ⟨hvmP,hst⟩)
    have hc := hcontrol (t,v) ⟨hvmD,hvmP⟩
    exact ⟨hvmD,by linarith [hc.1],hc.2⟩
  obtain ⟨e,he,hedge⟩ := gtContSlab_extendEdge d.relativeOpen
    d.solution.2.2.2.1.continuousOn (gtContSlab_sizeContinuous d.solution)
    (by positivity : 0 < r₀/2) hC₁ hbt.le htopK.2.2
    (fun v hvm => ⟨⟨htlo,htup⟩,hvm⟩) hline
  let h := min (vtop+e) v₂
  have hbh : v₁ < h := lt_min (by linarith) hv
  have hhX : h ≤ v₂ := min_le_right _ _
  have hQK : Icc (max u₁ l) t ×ˢ Icc v₁ h ⊆ kR u₁ u₂ v₁ v₂ \ (∅ : Set (ℝ × ℝ)) := by
    intro q hq
    exact ⟨⟨⟨(le_max_left _ _).trans hq.1.1,hq.1.2.trans htup⟩,
      hq.2.1,hq.2.2.trans hhX⟩,by simp⟩
  have hB : ∀ u ∈ Icc (max u₁ l) t,
      (u,v₁) ∈ d.domain ∧ firstOrderSize d.domain d.lapse d.radius d.scalar (u,v₁) ≤ N := by
    intro u hum
    have huFull : u ∈ Icc u₁ u₂ := ⟨(le_max_left _ _).trans hum.1,hum.2.trans htup⟩
    exact ⟨d.contains (Or.inr ⟨huFull,rfl⟩),(hdata u huFull).trans (le_max_right _ _)⟩
  have hL : ∀ v ∈ Icc v₁ h,
      (t,v) ∈ d.domain ∧ r₀/2 ≤ d.radius (t,v) ∧
        firstOrderSize d.domain d.lapse d.radius d.scalar (t,v) ≤ N := by
    intro v hvm
    have H := hedge v hvm
    exact ⟨H.1,H.2.1,H.2.2.trans (le_max_left _ _)⟩
  obtain ⟨Y,hY,hpos,hYL,hYB⟩ := hstrip k d.domain d.lapse d.radius d.scalar d.solution
    (max u₁ l) t v₁ h hlt hbh
    (by have := min_le_left (s+a/2) u₂; have := le_max_right u₁ l; dsimp [t,l] at *; linarith)
    (by linarith) hB hL
  have hEqL : ∀ v ∈ Icc v₁ h,
      d.lapse (t,v) = Real.exp (Y (t,v)).2.1 ∧
      d.radius (t,v) = (Y (t,v)).1 ∧ d.scalar (t,v) = (Y (t,v)).2.2 := by
    intro v hvm
    rw [hYL v hvm,Real.exp_log (d.solution.2.2.2.2.2.1 _ (hL v hvm).1)]
    exact ⟨rfl,rfl,rfl⟩
  have hEqB : ∀ u ∈ Icc (max u₁ l) t,
      d.lapse (u,v₁) = Real.exp (Y (u,v₁)).2.1 ∧
      d.radius (u,v₁) = (Y (u,v₁)).1 ∧ d.scalar (u,v₁) = (Y (u,v₁)).2.2 := by
    intro u hum
    rw [hYB u hum,Real.exp_log (d.solution.2.2.2.2.2.1 _ (hB u hum).1)]
    exact ⟨rfl,rfl,rfl⟩
  have hpositive : ∀ q ∈ Icc (max u₁ l) t ×ˢ Icc v₁ h, 0 < (Y q).1 :=
    fun q hq => (by positivity : 0 < (r₀/2)/2).trans_le (hpos q hq)
  have hag := gtContSlab_agree d hQK hY hpositive hEqL hEqB
  have hside : ∀ q ∈ slabPatch (kR u₁ u₂ v₁ v₂) l t v₁ h v₂,
      q.1 = t ∨ q.2 = v₁ → q ∈ d.domain := by
    intro q hq heq
    rcases heq with hqt | hqb
    · have hqm : q.2 ∈ Icc v₁ h := ⟨hq.2.2.2.1,
        hq.2.2.2.2.elim (fun hh => hh.le) (fun he => he ▸ hq.1.2.2)⟩
      have hh := (hL q.2 hqm).1
      simpa only [← hqt,Prod.mk.eta] using hh
    · exact d.contains (Or.inr ⟨hq.1.1,hqb⟩)
  have hpast := gtContSlab_rectanglePast (l := l) d.past htup
    (fun u hum => d.contains (Or.inr ⟨hum,rfl⟩))
    (fun v hvm hh => (hL v ⟨hvm.1,hh.elim (fun hh => hh.le) (fun he => he ▸ hvm.2)⟩).1)
  have habs := gtContSlab_absorbPatch d hmax
    ((uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv))
    (fun _ hq => ⟨hq.1.1,hq.2.2⟩) hQK hY hpositive hag hside hpast
  apply habs
  refine ⟨hpK,hp.2,hpu.trans hst,hpK.2.1,?_⟩
  by_cases heq : h = v₂
  · exact Or.inr heq
  · left
    apply lt_min
    · linarith
    · have hvh : vtop+e < v₂ := lt_of_not_ge (fun hh => heq (min_eq_right hh))
      exact hpvtop.trans_lt (by linarith)

end CriticalCollapse.Slab266
