module

public import CriticalCollapse.Proofs.C3x213.TopPiece

@[expose] public section
namespace CriticalCollapse.Vc218
open Set Filter Topology LocRi191 GtCore148 Gt10Fix169 Goursat C3x213

/-- Graph node GT-CONT-RM: construct the top strip
over the entire closed width when the old outer corner is present. The data
norm and radius bound precede the choice of the positive strip widths. -/
theorem gtContRM_topStrip {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ uM uS XM : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM uM uS XM)
      (Geom.dataM uM uS XM) centerLine a Ωd rd φd)
    (hR : Geom.kR u₁ u₂ ξ₁ ξ₂ ⊆ Geom.kM uM uS XM \ centerLine)
    (hdata : Geom.dataR u₁ u₂ ξ₁ ξ₂ ⊆ d.domain)
    (e : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
      (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a d.lapse d.radius d.scalar)
    (hξX : ξ₂ < XM) (hu12 : u₁ < u₂) (hξ12 : ξ₁ < ξ₂)
    (hc : (u₁,ξ₂) ∈ e.domain) :
    ∃ ξ₀ ξA r₀ : ℝ, ∃ X : (ℝ × ℝ) → ℝ × ℝ × ℝ,
      ξ₁ < ξ₀ ∧ ξ₀ < ξ₂ ∧ ξ₂ < ξA ∧ ξA ≤ XM ∧ 0 < r₀ ∧
      IsDoubleNullSolution k Λ (Icc u₁ u₂ ×ˢ Icc ξ₀ ξA)
        (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) ∧
      (∀ p ∈ Icc u₁ u₂ ×ˢ Icc ξ₀ ξA, r₀ ≤ (X p).1) ∧
      (∀ v ∈ Icc ξ₀ ξA,
        X (u₂,v) = (d.radius (u₂,v),Real.log (d.lapse (u₂,v)),d.scalar (u₂,v))) ∧
      (∀ u ∈ Icc u₁ u₂,
        X (u,ξ₀) = (e.radius (u,ξ₀),Real.log (e.lapse (u,ξ₀)),e.scalar (u,ξ₀))) ∧
      Geom.dataR u₁ u₂ ξ₁ ξA ⊆ d.domain := by
  classical
  let K := Geom.kM uM uS XM
  have hk : 2 ≤ k := d.solution.1
  have hcornerK := hR (show ((u₂,ξ₁) : ℝ × ℝ) ∈ Geom.kR u₁ u₂ ξ₁ ξ₂ from
    ⟨⟨hu12.le,le_rfl⟩,le_rfl,hξ12.le⟩)
  have hu2ξ1 : u₂ < ξ₁ := lt_of_le_of_ne hcornerK.1.2.2.1 hcornerK.2
  have hu2S : u₂ ≤ uS := hcornerK.1.2.1
  have huM : uM ≤ u₁ := (hR (show ((u₁,ξ₁) : ℝ × ℝ) ∈ Geom.kR u₁ u₂ ξ₁ ξ₂ from
    ⟨⟨le_rfl,hu12.le⟩,le_rfl,hξ12.le⟩)).1.1
  let Re := uIcc u₂ u₁ ×ˢ uIcc ξ₁ ξ₂
  have hReI : Re = Icc u₁ u₂ ×ˢ Icc ξ₁ ξ₂ := by
    simp only [Re,uIcc_of_ge hu12.le,uIcc_of_le hξ12.le]
  have hRe : Re ⊆ e.domain := by
    intro q hq
    rw [hReI] at hq
    exact e.past.2 _ hc q hq ⟨hq.1.1,hq.2.2⟩
  have hReC : IsCompact Re := isCompact_uIcc.prod isCompact_uIcc
  have hReU : UniqueDiffOn ℝ Re :=
    (uniqueDiffOn_uIcc_of_ne hu12.ne').prod (uniqueDiffOn_uIcc_of_ne hξ12.ne)
  have hse := Model2.isDoubleNullSolution_mono e.solution hRe hReU
  -- Step 1: a closed rectangle of D_max around the extended outgoing data edge
  obtain ⟨Od,hOd,hdO⟩ := d.relativeOpen
  let Sl : Set (ℝ × ℝ) := ({u₂} : Set ℝ) ×ˢ Icc ξ₁ ξ₂
  have hSl : IsCompact Sl := isCompact_singleton.prod isCompact_Icc
  have hSlO : Sl ⊆ Od := fun q hq => (hdO ▸ hdata (Or.inl hq)).1
  obtain ⟨ε₁,hε₁,hnb⟩ := square_nhd_of_compact hSl hOd hSlO
  let h₀ := min (ε₁/2) (min (XM - ξ₂) (u₂ - u₁))
  have hh₀ : 0 < h₀ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hh₀1 : h₀ ≤ XM - ξ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hh₀2 : h₀ ≤ u₂ - u₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hh₀3 : h₀ < ε₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let Qd := Icc (u₂ - h₀) u₂ ×ˢ Icc ξ₁ (ξ₂ + h₀)
  have hQdK : Qd ⊆ K := by
    intro q hq
    exact ⟨by linarith [hq.1.1],hq.1.2.trans hu2S,by linarith [hq.1.2,hq.2.1],
      by linarith [hq.2.2]⟩
  have hQd : Qd ⊆ d.domain := by
    intro q hq
    have hO : q ∈ Od := by
      apply hnb
      refine ⟨(u₂,min ξ₂ q.2),⟨rfl,le_min hξ12.le hq.2.1,min_le_left _ _⟩,?_,?_⟩
      · dsimp only; rw [abs_of_nonpos (by linarith [hq.1.2])]; linarith [hq.1.1]
      · rcases le_total q.2 ξ₂ with h | h
        · rw [min_eq_right h, sub_self, abs_zero]; exact hε₁
        · rw [min_eq_left h, abs_of_nonneg (by linarith)]; linarith [hq.2.2]
    exact hdO ▸ ⟨hO,hQdK hq⟩
  -- Step 2: numerical controls fixed before the widths
  obtain ⟨pm,hpm,hmin⟩ := hReC.exists_isMinOn ⟨(u₁,ξ₂),by rw [hReI]; exact
    ⟨⟨(le_refl u₁),hu12.le⟩,hξ12.le,le_rfl⟩⟩ (hse.2.2.2.1.continuousOn)
  have hm : 0 < e.radius pm := e.positive pm (hRe hpm) (by simp)
  let r₀ := e.radius pm / 2
  have hr₀ : 0 < r₀ := by positivity
  let ω : ℝ × ℝ → ℝ := fun p => Real.log (e.lapse p)
  have hr2 : ContDiffOn ℝ 2 e.radius Re := hse.2.2.2.1.of_le (by exact_mod_cast (by omega : 2 ≤ k+1))
  have hω2 : ContDiffOn ℝ 2 ω Re :=
    (hse.2.2.1.log (fun p hp => (hse.2.2.2.2.2.1 p hp).ne')).of_le (by exact_mod_cast hk)
  have hφ2 : ContDiffOn ℝ 2 e.scalar Re := hse.2.2.2.2.1.of_le (by exact_mod_cast hk)
  have hrU : ContinuousOn (partialU Re e.radius) Re :=
    (Calc.contDiffOn_partialU (n := 1) hReU hr2).continuousOn
  have hωU : ContinuousOn (partialU Re ω) Re :=
    (Calc.contDiffOn_partialU (n := 1) hReU hω2).continuousOn
  have hφU : ContinuousOn (partialU Re e.scalar) Re :=
    (Calc.contDiffOn_partialU (n := 1) hReU hφ2).continuousOn
  obtain ⟨CL,hCL⟩ := hReC.exists_bound_of_continuousOn
    (hr2.continuousOn.prodMk (hω2.continuousOn.prodMk (hφ2.continuousOn.prodMk
      (hrU.prodMk (hωU.prodMk hφU)))))
  have hval : ∀ p ∈ Re, |e.radius p| ≤ CL ∧ |ω p| ≤ CL ∧ |e.scalar p| ≤ CL := by
    intro p hp
    have h := hCL p hp
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hder : ∀ p ∈ Re, |partialU Re e.radius p| ≤ CL ∧ |partialU Re ω p| ≤ CL ∧
      |partialU Re e.scalar p| ≤ CL := by
    intro p hp
    have h := hCL p hp
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at h
    exact ⟨h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
  let XB : ℝ → ℝ × ℝ × ℝ := fun v => (d.radius (u₂,v),Real.log (d.lapse (u₂,v)),d.scalar (u₂,v))
  have hXB1 : ContDiffOn ℝ 1 XB (Icc ξ₁ (ξ₂ + h₀)) := by
    have hs := d.solution
    have hk1 : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hr1 : ContDiffOn ℝ 1 d.radius d.domain := hs.2.2.2.1.of_le (by exact_mod_cast (by omega : 1 ≤ k+1))
    have hω1 : ContDiffOn ℝ 1 (fun p => Real.log (d.lapse p)) d.domain :=
      (hs.2.2.1.of_le hk1).log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
    have hφ1 : ContDiffOn ℝ 1 d.scalar d.domain := hs.2.2.2.2.1.of_le hk1
    exact (hr1.prodMk (hω1.prodMk hφ1)).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun v hv' => hQd ⟨⟨by linarith,le_rfl⟩,hv'⟩)
  obtain ⟨CB,hCB,hside⟩ := gt23_bottom_subinterval_control (by linarith) hXB1
  let C := max CB CL
  have hC0 : 0 ≤ C := hCB.le.trans (le_max_left _ _)
  let as := aStarGT10 |Λ| r₀ |u₁ - u₂| C
  have has : 0 < as := aStarGT10_pos (abs_nonneg _) hr₀ (abs_nonneg _) hC0
  -- Step 3: the top piece by GT-10, in swapped orientation
  let h := min h₀ (as/2)
  let h₂ := min (as/2) ((ξ₂ - ξ₁)/2)
  have hh : 0 < h := lt_min hh₀ (by positivity)
  have hh₂ : 0 < h₂ := lt_min (by positivity) (by linarith)
  have hhh₀ : h ≤ h₀ := min_le_left _ _
  have hhas : h ≤ as/2 := min_le_right _ _
  have hh₂as : h₂ ≤ as/2 := min_le_left _ _
  have hh₂ξ : h₂ ≤ (ξ₂ - ξ₁)/2 := min_le_right _ _
  let ξ₀ := ξ₂ - h₂
  let ξA := ξ₂ + h
  have hξ₀1 : ξ₁ < ξ₀ := by dsimp [ξ₀]; linarith
  have hξ₀x : ξ₀ < ξ₂ := by dsimp [ξ₀]; linarith
  have hxA : ξ₂ < ξA := by dsimp [ξA]; linarith
  have hξA : ξA ≤ ξ₂ + h₀ := by dsimp [ξA]; linarith [(le_refl ξ₂)]
  have hξ₀A : ξ₀ < ξA := hξ₀x.trans hxA
  have hulu2 : u₁ < u₂ := hu12
  let XL : ℝ → ℝ × ℝ × ℝ := fun u => (e.radius (u,ξ₀),Real.log (e.lapse (u,ξ₀)),e.scalar (u,ξ₀))
  have hξ₀Re : ξ₀ ∈ uIcc ξ₁ ξ₂ := by rw [uIcc_of_le hξ12.le]; exact ⟨hξ₀1.le,hξ₀x.le⟩
  -- edge data on the outgoing segment (from X)
  let Pd := uIcc u₂ (u₂ - h₀) ×ˢ uIcc ξ₀ ξA
  have hPd : Pd ⊆ d.domain := by
    intro q hq
    change q ∈ uIcc u₂ (u₂ - h₀) ×ˢ uIcc ξ₀ ξA at hq
    rw [uIcc_of_ge (by linarith), uIcc_of_le hξ₀A.le] at hq
    exact hQd ⟨hq.1,hξ₀1.le.trans hq.2.1,hq.2.2.trans hξA⟩
  have hsd := Model2.isDoubleNullSolution_mono d.solution hPd
    ((uniqueDiffOn_uIcc_of_ne (by linarith : u₂ ≠ u₂ - h₀)).prod
      (uniqueDiffOn_uIcc_of_ne hξ₀A.ne))
  obtain ⟨-,hXBk,-,hrBk,-,hRayB⟩ := gt23_rectangle_edgeData (by linarith : u₂ ≠ u₂ - h₀)
    hξ₀A.ne hsd
  -- edge data on the ingoing segment (from X^{R'})
  let Pe := uIcc u₂ u₁ ×ˢ uIcc ξ₀ ξ₂
  have hPe : Pe ⊆ Re := by
    intro q hq
    rw [hReI]
    change q ∈ uIcc u₂ u₁ ×ˢ uIcc ξ₀ ξ₂ at hq
    rw [uIcc_of_ge hulu2.le, uIcc_of_le hξ₀x.le] at hq
    exact ⟨hq.1,hξ₀1.le.trans hq.2.1,hq.2.2⟩
  have hspe := Model2.isDoubleNullSolution_mono hse hPe
    ((uniqueDiffOn_uIcc_of_ne hulu2.ne').prod (uniqueDiffOn_uIcc_of_ne hξ₀x.ne))
  obtain ⟨hXLk,-,hrLk,-,hRayL,-⟩ := gt23_rectangle_edgeData hulu2.ne' hξ₀x.ne hspe
  have hcorner : XB ξ₀ = XL u₂ := by
    have hdp : ((u₂,ξ₀) : ℝ × ℝ) ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ :=
      Or.inl ⟨rfl,hξ₀1.le,hξ₀x.le.trans (le_refl ξ₂)⟩
    simp only [XB,XL,e.data.1 hdp,e.data.2.1 hdp,e.data.2.2 hdp]
  have hrdata : ∀ u ∈ uIcc u₂ u₁, 2*r₀ ≤ (XL u).1 := by
    intro u hu'
    have hmem : ((u,ξ₀) : ℝ × ℝ) ∈ Re := ⟨hu',hξ₀Re⟩
    have hmm : e.radius pm ≤ e.radius (u,ξ₀) := hmin hmem
    simp only [XL]
    dsimp [r₀]
    linarith
  obtain ⟨a',_,haeq,_,hget⟩ := gt10 (Λ := Λ) hξ₀A.ne hulu2.ne' hr₀ hcorner hrdata k hk
    hXBk hXLk hrBk hrLk hRayB hRayL
  have hN0 := (gt10DataNorm_facts hξ₀A.ne hulu2.ne' hk hXBk hXLk).1
  have hNC : gt10DataNorm ξ₀ ξA u₂ u₁ XB XL ≤ C := by
    have hBB := hside ξ₀ ξA hξ₀1.le hξ₀A hξA
    have hLL := traceU_norms hulu2.ne' hr2 hω2 hφ2 hval hder hξ₀Re
    apply gt23_dataNorm_upper
    · intro v hv'
      rw [uIcc_of_le hξ₀A.le] at hv'
      exact (hBB v hv').1.trans (le_max_left _ _)
    · intro v hv'
      rw [uIcc_of_le hξ₀A.le] at hv' ⊢
      exact (hBB v hv').2.trans (le_max_left _ _)
    · intro u hu'
      exact (hLL u hu').1.trans (le_max_right _ _)
    · intro u hu'
      exact (hLL u hu').2.trans (le_max_right _ _)
  have hage : as ≤ a' := by
    rw [haeq]
    exact aStarGT10_mono le_rfl (abs_nonneg _) le_rfl hr₀ le_rfl (abs_nonneg _) hNC hN0
  have hthin : |ξA - ξ₀| ≤ a' := by
    have : |ξA - ξ₀| = h + h₂ := by
      rw [abs_of_pos (by linarith)]; dsimp [ξA,ξ₀]; ring
    rw [this]; linarith
  obtain ⟨Z,hZ,hZpos,hZL,hZB,-⟩ := hget hthin
  let X : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => Z p.swap
  have hX : IsDoubleNullSolution k Λ (uIcc u₂ u₁ ×ˢ uIcc ξ₀ ξA)
      (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) :=
    gt10_swap_solution hξ₀A.ne hulu2.ne' hZ
  have hXpos : ∀ p ∈ uIcc u₂ u₁ ×ˢ uIcc ξ₀ ξA, r₀ ≤ (X p).1 :=
    fun p hp => hZpos p.swap ⟨hp.2,hp.1⟩
  have hPI : (uIcc u₂ u₁ ×ˢ uIcc ξ₀ ξA) = Icc u₁ u₂ ×ˢ Icc ξ₀ ξA := by
    simp only [uIcc_of_ge hu12.le,uIcc_of_le hξ₀A.le]
  refine ⟨ξ₀,ξA,r₀,X,hξ₀1,hξ₀x,hxA,?_,hr₀,?_,?_,?_,?_,?_⟩
  · linarith
  · simpa only [hPI] using hX
  · simpa only [hPI] using hXpos
  · intro v hv
    change Z (v,u₂) = _
    exact hZB v (by simpa only [uIcc_of_le hξ₀A.le] using hv)
  · intro u hu
    change Z (ξ₀,u) = _
    exact hZL u (by simpa only [uIcc_of_ge hu12.le] using hu)
  · intro p hp
    rcases hp with hp | hp
    · exact hQd ⟨⟨by rw [hp.1]; linarith,hp.1 ▸ le_rfl⟩,hp.2.1,hp.2.2.trans hξA⟩
    · exact hdata (Or.inr hp)

end CriticalCollapse.Vc218
