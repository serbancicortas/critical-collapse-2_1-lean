module

public import CriticalCollapse.Proofs.Slab266.RectangleStep

@[expose] public section
namespace CriticalCollapse.Slab266
open Set Geom Ap263 LocRi191 Gcc258

/-- Graph node GT-CONT-SLAB, mixed construction:
the collar conclusions and the first-order estimate give a positive uniform
extension width. This intermediate lemma assembles the actual strip,
proves agreement, constructs a backward development and invokes maximality.
Its collar and a-priori inputs are discharged in the source-facing root. -/
theorem gtContSlab_mixedStep {k : ℕ} {Λ u₁ uS X₂ δ aN r₀ rN C₁ CN : ℝ}
    {a₀ : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kM u₁ uS X₂) (dataM u₁ uS X₂)
      centerLine a₀ Ωd rd φd) (hmax : IsMaximalBackwardDevelopment d)
    (hu : u₁ < uS) (hv : uS < X₂) (hδ : 0 < δ) (haN : 0 < aN)
    (hr₀ : 0 < r₀) (hrN : 0 < rN) (hC₁ : 0 < C₁)
    {P : Set (ℝ × ℝ)} (hPc : IsCompact P) (hP : IsBPast (kM u₁ uS X₂) P)
    (hcol : mixedCollar u₁ uS X₂ δ aN ⊆ d.domain)
    (hR : ∀ p ∈ (d.domain ∩ P) \ mixedCollar u₁ uS X₂ (δ/4) (aN/2), r₀ ≤ d.radius p)
    (hC : ∀ p ∈ d.domain ∩ P, firstOrderSize d.domain d.lapse d.radius d.scalar p ≤ C₁)
    (hCN : ∀ p ∈ closure (mixedCollar u₁ uS X₂ (δ/2) (aN/2)),
      firstOrderSize d.domain d.lapse d.radius d.scalar p ≤ CN)
    (hRN : ∀ p ∈ closure (mixedCollar u₁ uS X₂ (δ/2) (aN/2)),
      δ/4 ≤ p.2-p.1 → rN ≤ d.radius p) :
    ∃ a > 0, ∀ s ∈ Icc u₁ uS,
      P ∩ {p | s < p.1} ⊆ d.domain → P ∩ {p | s-a/2 < p.1} ⊆ d.domain := by
  let rf := min r₀ rN / 2
  let N := max (2*C₁) CN
  have hrf : 0 < rf := div_pos (lt_min hr₀ hrN) (by norm_num)
  obtain ⟨a,ha,haδ,haaN,hstrip⟩ := gtContSlab_uniformStrip Λ rf (X₂-u₁) N δ aN
    hrf (by linarith) (by dsimp [N]; positivity) hδ haN
  refine ⟨a,ha,?_⟩
  intro s hs hknown p hp
  have hred := gtContSlab_mixedReduction hP hδ ha haδ haaN hcol hknown
  by_cases hsnear : uS-aN/2 < s
  · exact hred.1 hsnear hp
  rcases hred.2 (le_of_not_gt hsnear) p hp with hd | ⟨hpu,htu,hpb,hlift⟩
  · exact hd
  let t := s+a/2
  let l := s-a/2
  let b := t+δ/4
  have htlo : u₁ ≤ t := by dsimp [t]; linarith [hs.1]
  have hlt : max u₁ l < t := max_lt (by dsimp [t]; linarith [hs.1]) (by dsimp [l,t]; linarith)
  have hbt : t < b := by dsimp [b]; linarith
  obtain ⟨vtop,hvtop,hmaxv,hfill⟩ := gtContSlab_topSlice hPc hP ⟨p.2,hlift.1⟩
  have hpvtop : p.2 ≤ vtop := hmaxv p.2 hlift.1
  have htopK := hP.1 hvtop
  have hbb : b < vtop := hpb.trans_le hpvtop
  have hbX : b < X₂ := hbb.trans_le htopK.2.2.2
  have hline : ∀ v ∈ Icc b vtop,
      (t,v) ∈ d.domain ∧ 2*rf ≤ d.radius (t,v) ∧
        firstOrderSize d.domain d.lapse d.radius d.scalar (t,v) ≤ C₁ := by
    intro v hvm
    have hvmK : (t,v) ∈ kM u₁ uS X₂ :=
      ⟨htlo,htu.le,hbt.le.trans hvm.1,hvm.2.trans htopK.2.2.2⟩
    have hvmP := hfill v hvm.2 hvmK
    have hvmD : (t,v) ∈ d.domain := hknown ⟨hvmP,by dsimp [t]; linarith⟩
    have hr : min r₀ rN ≤ d.radius (t,v) := by
      by_cases hZ : (t,v) ∈ mixedCollar u₁ uS X₂ (δ/4) (aN/2)
      · have hhalf : (t,v) ∈ closure (mixedCollar u₁ uS X₂ (δ/2) (aN/2)) := by
          apply subset_closure
          refine ⟨hvmK,?_⟩
          exact hZ.2.elim (fun hh => Or.inl (by linarith)) Or.inr
        exact (min_le_right _ _).trans (hRN (t,v) hhalf (by dsimp [b] at hvm; linarith [hvm.1]))
      · exact (min_le_left _ _).trans (hR (t,v) ⟨⟨hvmD,hvmP⟩,hZ⟩)
    exact ⟨hvmD,by dsimp [rf]; linarith,hC (t,v) ⟨hvmD,hvmP⟩⟩
  obtain ⟨e,he,hedge⟩ := gtContSlab_extendEdge d.relativeOpen
    d.solution.2.2.2.1.continuousOn (gtContSlab_sizeContinuous d.solution)
    hrf hC₁ hbb.le htopK.2.2.2
    (fun v hvm => ⟨htlo,htu.le,hbt.le.trans hvm.1,hvm.2⟩) hline
  let h := min (vtop+e) X₂
  have hbh : b < h := lt_min (by linarith) hbX
  have hhX : h ≤ X₂ := min_le_right _ _
  have hQK : Icc (max u₁ l) t ×ˢ Icc b h ⊆ kM u₁ uS X₂ \ centerLine := by
    intro q hq
    refine ⟨⟨(le_max_left _ _).trans hq.1.1,hq.1.2.trans htu.le,
      hq.1.2.trans (hbt.le.trans hq.2.1),hq.2.2.trans hhX⟩,?_⟩
    change q.1 ≠ q.2
    linarith [hq.1.2,hq.2.1]
  have hBhalf : ∀ u ∈ Icc (max u₁ l) t,
      (u,b) ∈ mixedCollar u₁ uS X₂ (δ/2) (aN/2) := by
    intro u hum
    have hul : l ≤ u := (le_max_right _ _).trans hum.1
    refine ⟨⟨(le_max_left _ _).trans hum.1,hum.2.trans htu.le,
      hum.2.trans hbt.le,hbX.le⟩,Or.inl ?_⟩
    dsimp [b,t,l] at *
    linarith
  have hBD : ∀ u ∈ Icc (max u₁ l) t, (u,b) ∈ d.domain := by
    intro u hum
    have hh := hBhalf u hum
    exact hcol ⟨hh.1,hh.2.elim (fun hh => Or.inl (by linarith))
      (fun hh => Or.inr (by linarith))⟩
  have hB : ∀ u ∈ Icc (max u₁ l) t,
      (u,b) ∈ d.domain ∧ firstOrderSize d.domain d.lapse d.radius d.scalar (u,b) ≤ N :=
    fun u hum => ⟨hBD u hum,(hCN (u,b) (subset_closure (hBhalf u hum))).trans (le_max_right _ _)⟩
  have hL : ∀ v ∈ Icc b h,
      (t,v) ∈ d.domain ∧ rf ≤ d.radius (t,v) ∧
        firstOrderSize d.domain d.lapse d.radius d.scalar (t,v) ≤ N := by
    intro v hvm
    have H := hedge v hvm
    exact ⟨H.1,H.2.1,H.2.2.trans (le_max_left _ _)⟩
  obtain ⟨Y,hY,hpos,hYL,hYB⟩ := hstrip k d.domain d.lapse d.radius d.scalar d.solution
    (max u₁ l) t b h hlt hbh
    (by have hh := le_max_right u₁ l; dsimp [t,l] at *; linarith)
    (by have hh := le_max_left u₁ l; dsimp [b]; linarith [hs.1]) hB hL
  have hEqL : ∀ v ∈ Icc b h,
      d.lapse (t,v) = Real.exp (Y (t,v)).2.1 ∧
      d.radius (t,v) = (Y (t,v)).1 ∧ d.scalar (t,v) = (Y (t,v)).2.2 := by
    intro v hvm
    rw [hYL v hvm,Real.exp_log (d.solution.2.2.2.2.2.1 _ (hL v hvm).1)]
    exact ⟨rfl,rfl,rfl⟩
  have hEqB : ∀ u ∈ Icc (max u₁ l) t,
      d.lapse (u,b) = Real.exp (Y (u,b)).2.1 ∧
      d.radius (u,b) = (Y (u,b)).1 ∧ d.scalar (u,b) = (Y (u,b)).2.2 := by
    intro u hum
    rw [hYB u hum,Real.exp_log (d.solution.2.2.2.2.2.1 _ (hB u hum).1)]
    exact ⟨rfl,rfl,rfl⟩
  have hpositive : ∀ q ∈ Icc (max u₁ l) t ×ˢ Icc b h, 0 < (Y q).1 :=
    fun q hq => (by positivity : 0 < rf/2).trans_le (hpos q hq)
  have hag := gtContSlab_agree d hQK hY hpositive hEqL hEqB
  have hside : ∀ q ∈ slabPatch (kM u₁ uS X₂) l t b h X₂,
      q.1 = t ∨ q.2 = b → q ∈ d.domain := by
    intro q hq heq
    rcases heq with hqt | hqb
    · have hqm : q.2 ∈ Icc b h := ⟨hq.2.2.2.1,
        hq.2.2.2.2.elim (fun hh => hh.le) (fun he => he ▸ hq.1.2.2.2)⟩
      have hh := (hL q.2 hqm).1
      simpa only [← hqt,Prod.mk.eta] using hh
    · have hqm : q.1 ∈ Icc (max u₁ l) t :=
        ⟨max_le hq.1.1 hq.2.1.le,hq.2.2.1⟩
      simpa only [← hqb,Prod.mk.eta] using hBD q.1 hqm
  have hpast := gtContSlab_mixedPast (l := l) (t := t) (b := b) (h := h) d.past hcol htu.le
    (by dsimp [b,t,l]; linarith)
    (fun v hbl hvX hhv _ => (hL v ⟨hbl,hhv.elim (fun hh => hh.le) (fun he => he ▸ hvX)⟩).1)
  have habs := gtContSlab_absorbPatch d hmax (gtContU_uniqueDiff_kM hu hv)
    (fun _ hq => ⟨hq.1,hq.2.2.2⟩) hQK hY hpositive hag hside hpast
  apply habs
  refine ⟨hP.1 hp.1,hp.2,by dsimp [t]; linarith,hpb.le,?_⟩
  by_cases heq : h = X₂
  · exact Or.inr heq
  · left
    apply lt_min
    · linarith
    · have hh : vtop+e < X₂ := lt_of_not_ge (fun hh => heq (min_eq_right hh))
      linarith

end CriticalCollapse.Slab266
