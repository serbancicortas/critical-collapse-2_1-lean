module

public import CriticalCollapse.Proofs.C3x213.TopPiece

@[expose] public section
namespace CriticalCollapse.Vc218
open Set Filter Topology LocRi191 GtCore148 Gt10Fix169 Goursat C3x213

/-- Graph node GT-CONT-RM: at an outer corner in the
rectangle development, construct the left strip over the entire closed height.
The numerical norm and radius controls are fixed before its positive widths. -/
theorem gtContRM_leftStrip {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ uM uS XM : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM uM uS XM)
      (Geom.dataM uM uS XM) centerLine a Ωd rd φd)
    (hR : Geom.kR u₁ u₂ ξ₁ ξ₂ ⊆ Geom.kM uM uS XM \ centerLine)
    (hdata : Geom.dataR u₁ u₂ ξ₁ ξ₂ ⊆ d.domain)
    (e : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
      (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a d.lapse d.radius d.scalar)
    (hu1 : uM < u₁) (hu12 : u₁ < u₂) (hξ12 : ξ₁ < ξ₂)
    (hc : (u₁,ξ₂) ∈ e.domain) :
    ∃ uA u₀ r₀ : ℝ, ∃ X : (ℝ × ℝ) → ℝ × ℝ × ℝ,
      uM ≤ uA ∧ uA < u₁ ∧ u₁ < u₀ ∧ u₀ < u₂ ∧ 0 < r₀ ∧
      IsDoubleNullSolution k Λ (Icc uA u₀ ×ˢ Icc ξ₁ ξ₂)
        (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) ∧
      (∀ p ∈ Icc uA u₀ ×ˢ Icc ξ₁ ξ₂, r₀ ≤ (X p).1) ∧
      (∀ v ∈ Icc ξ₁ ξ₂,
        X (u₀,v) = (e.radius (u₀,v),Real.log (e.lapse (u₀,v)),e.scalar (u₀,v))) ∧
      (∀ u ∈ Icc uA u₀,
        X (u,ξ₁) = (d.radius (u,ξ₁),Real.log (d.lapse (u,ξ₁)),d.scalar (u,ξ₁))) ∧
      Geom.dataR uA u₂ ξ₁ ξ₂ ⊆ d.domain := by
  classical
  let K := Geom.kM uM uS XM
  have hk : 2 ≤ k := d.solution.1
  have hcornerK := hR (show ((u₂,ξ₁) : ℝ × ℝ) ∈ Geom.kR u₁ u₂ ξ₁ ξ₂ from
    ⟨⟨hu12.le,le_rfl⟩,le_rfl,hξ12.le⟩)
  have hu2ξ1 : u₂ < ξ₁ := lt_of_le_of_ne hcornerK.1.2.2.1 hcornerK.2
  have hu2S : u₂ ≤ uS := hcornerK.1.2.1
  have hξ2X : ξ₂ ≤ XM := (hR (show ((u₂,ξ₂) : ℝ × ℝ) ∈ Geom.kR u₁ u₂ ξ₁ ξ₂ from
    ⟨⟨hu12.le,le_rfl⟩,hξ12.le,le_rfl⟩)).1.2.2.2
  let Re := uIcc u₁ u₂ ×ˢ uIcc ξ₁ ξ₂
  have hReI : Re = Icc u₁ u₂ ×ˢ Icc ξ₁ ξ₂ := by
    simp only [Re, uIcc_of_le hu12.le, uIcc_of_le hξ12.le]
  have hRe : Re ⊆ e.domain := by
    intro q hq
    rw [hReI] at hq
    exact e.past.2 _ hc q hq ⟨hq.1.1,hq.2.2⟩
  have hReC : IsCompact Re := isCompact_uIcc.prod isCompact_uIcc
  have hReU : UniqueDiffOn ℝ Re :=
    (uniqueDiffOn_uIcc_of_ne hu12.ne).prod (uniqueDiffOn_uIcc_of_ne hξ12.ne)
  have hse := Model2.isDoubleNullSolution_mono e.solution hRe hReU
  -- Step 1: a closed rectangle of D_max around the extended bottom data edge
  obtain ⟨Od,hOd,hdO⟩ := d.relativeOpen
  let Sb : Set (ℝ × ℝ) := Icc u₁ u₂ ×ˢ ({ξ₁} : Set ℝ)
  have hSb : IsCompact Sb := isCompact_Icc.prod isCompact_singleton
  have hSbO : Sb ⊆ Od := fun q hq => (hdO ▸ hdata (Or.inr hq)).1
  obtain ⟨ε₁,hε₁,hnb⟩ := square_nhd_of_compact hSb hOd hSbO
  let h₀ := min (ε₁/2) (min (u₁ - uM) (ξ₂ - ξ₁))
  have hh₀ : 0 < h₀ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hh₀1 : h₀ ≤ u₁ - uM := (min_le_right _ _).trans (min_le_left _ _)
  have hh₀2 : h₀ ≤ ξ₂ - ξ₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hh₀3 : h₀ < ε₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let Qd := Icc (u₁ - h₀) u₂ ×ˢ Icc ξ₁ (ξ₁ + h₀)
  have hQdK : Qd ⊆ K := by
    intro q hq
    exact ⟨by linarith [hq.1.1],hq.1.2.trans hu2S,by linarith [hq.1.2,hq.2.1],
      by linarith [hq.2.2]⟩
  have hQd : Qd ⊆ d.domain := by
    intro q hq
    have hO : q ∈ Od := by
      apply hnb
      refine ⟨(max u₁ q.1,ξ₁),⟨⟨le_max_left _ _,max_le hu12.le hq.1.2⟩,rfl⟩,?_,?_⟩
      · rcases le_total u₁ q.1 with h | h
        · rw [max_eq_right h, sub_self, abs_zero]; exact hε₁
        · rw [max_eq_left h, abs_of_nonpos (by linarith)]; linarith [hq.1.1]
      · dsimp only; rw [abs_of_nonneg (by linarith [hq.2.1])]; linarith [hq.2.2]
    exact hdO ▸ ⟨hO,hQdK hq⟩
  -- Step 2: numerical controls fixed before the widths
  obtain ⟨pm,hpm,hmin⟩ := hReC.exists_isMinOn ⟨(u₁,ξ₂),by rw [hReI]; exact
    ⟨⟨le_rfl,hu12.le⟩,hξ12.le,(le_refl ξ₂)⟩⟩ (hse.2.2.2.1.continuousOn)
  have hm : 0 < e.radius pm := e.positive pm (hRe hpm) (by simp)
  let r₀ := e.radius pm / 2
  have hr₀ : 0 < r₀ := by positivity
  let ω : ℝ × ℝ → ℝ := fun p => Real.log (e.lapse p)
  have hr2 : ContDiffOn ℝ 2 e.radius Re := hse.2.2.2.1.of_le (by exact_mod_cast (by omega : 2 ≤ k+1))
  have hω2 : ContDiffOn ℝ 2 ω Re :=
    (hse.2.2.1.log (fun p hp => (hse.2.2.2.2.2.1 p hp).ne')).of_le (by exact_mod_cast hk)
  have hφ2 : ContDiffOn ℝ 2 e.scalar Re := hse.2.2.2.2.1.of_le (by exact_mod_cast hk)
  have hrV : ContinuousOn (partialV Re e.radius) Re :=
    (Calc.contDiffOn_partialV (n := 1) hReU hr2).continuousOn
  have hωV : ContinuousOn (partialV Re ω) Re :=
    (Calc.contDiffOn_partialV (n := 1) hReU hω2).continuousOn
  have hφV : ContinuousOn (partialV Re e.scalar) Re :=
    (Calc.contDiffOn_partialV (n := 1) hReU hφ2).continuousOn
  obtain ⟨CL,hCL⟩ := hReC.exists_bound_of_continuousOn
    (hr2.continuousOn.prodMk (hω2.continuousOn.prodMk (hφ2.continuousOn.prodMk
      (hrV.prodMk (hωV.prodMk hφV)))))
  have hval : ∀ p ∈ Re, |e.radius p| ≤ CL ∧ |ω p| ≤ CL ∧ |e.scalar p| ≤ CL := by
    intro p hp
    have h := hCL p hp
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hder : ∀ p ∈ Re, |partialV Re e.radius p| ≤ CL ∧ |partialV Re ω p| ≤ CL ∧
      |partialV Re e.scalar p| ≤ CL := by
    intro p hp
    have h := hCL p hp
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at h
    exact ⟨h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
  let XB : ℝ → ℝ × ℝ × ℝ := fun u => (d.radius (u,ξ₁),Real.log (d.lapse (u,ξ₁)),d.scalar (u,ξ₁))
  have hXB1 : ContDiffOn ℝ 1 XB (Icc (u₁ - h₀) u₂) := by
    have hs := d.solution
    have hk1 : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hr1 : ContDiffOn ℝ 1 d.radius d.domain := hs.2.2.2.1.of_le (by exact_mod_cast (by omega : 1 ≤ k+1))
    have hω1 : ContDiffOn ℝ 1 (fun p => Real.log (d.lapse p)) d.domain :=
      (hs.2.2.1.of_le hk1).log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
    have hφ1 : ContDiffOn ℝ 1 d.scalar d.domain := hs.2.2.2.2.1.of_le hk1
    exact (hr1.prodMk (hω1.prodMk hφ1)).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun u hu' => hQd ⟨hu',le_rfl,by linarith⟩)
  obtain ⟨CB,hCB,hbottom⟩ := gt23_bottom_subinterval_control (by linarith) hXB1
  let C := max CB CL
  have hC0 : 0 ≤ C := hCB.le.trans (le_max_left _ _)
  let as := aStarGT10 |Λ| r₀ |ξ₂ - ξ₁| C
  have has : 0 < as := aStarGT10_pos (abs_nonneg _) hr₀ (abs_nonneg _) hC0
  -- Step 3: the left piece by GT-10
  let h := min h₀ (as/2)
  let h₂ := min (as/2) ((u₂ - u₁)/2)
  have hh : 0 < h := lt_min hh₀ (by positivity)
  have hh₂ : 0 < h₂ := lt_min (by positivity) (by linarith)
  have hhh₀ : h ≤ h₀ := min_le_left _ _
  have hhas : h ≤ as/2 := min_le_right _ _
  have hh₂as : h₂ ≤ as/2 := min_le_left _ _
  have hh₂u : h₂ ≤ (u₂ - u₁)/2 := min_le_right _ _
  let u₀ := u₁ + h₂
  let uA := u₁ - h
  have hu₀2 : u₀ < u₂ := by dsimp [u₀]; linarith
  have huA : u₁ - h₀ ≤ uA := by dsimp [uA]; linarith [(le_refl u₁)]
  have hAu : uA < u₀ := by dsimp [uA,u₀]; linarith
  have hu₀x : u₁ < u₀ := by dsimp [u₀]; linarith
  let XL : ℝ → ℝ × ℝ × ℝ := fun v => (e.radius (u₀,v),Real.log (e.lapse (u₀,v)),e.scalar (u₀,v))
  have hu₀Re : u₀ ∈ uIcc u₁ u₂ := by rw [uIcc_of_le hu12.le]; exact ⟨hu₀x.le,hu₀2.le⟩
  -- edge data on the bottom (from X)
  let Pd := uIcc u₀ uA ×ˢ uIcc ξ₁ (ξ₁ + h₀)
  have hPd : Pd ⊆ d.domain := by
    intro q hq
    change q ∈ uIcc u₀ uA ×ˢ uIcc ξ₁ (ξ₁ + h₀) at hq
    rw [uIcc_of_ge hAu.le, uIcc_of_le (by linarith)] at hq
    exact hQd ⟨⟨huA.trans hq.1.1,hq.1.2.trans hu₀2.le⟩,hq.2⟩
  have hsd := Model2.isDoubleNullSolution_mono d.solution hPd
    ((uniqueDiffOn_uIcc_of_ne hAu.ne').prod (uniqueDiffOn_uIcc_of_ne (by linarith : ξ₁ ≠ ξ₁ + h₀)))
  obtain ⟨hXBk,-,hrBk,-,hRayB,-⟩ := gt23_rectangle_edgeData hAu.ne'
    (by linarith : ξ₁ ≠ ξ₁ + h₀) hsd
  -- edge data on the vertical segment (from X^{R'})
  let Pe := uIcc u₀ u₂ ×ˢ uIcc ξ₁ ξ₂
  have hPe : Pe ⊆ Re := by
    intro q hq
    rw [hReI]
    change q ∈ uIcc u₀ u₂ ×ˢ uIcc ξ₁ ξ₂ at hq
    rw [uIcc_of_le hu₀2.le, uIcc_of_le hξ12.le] at hq
    exact ⟨⟨hu₀x.le.trans hq.1.1,hq.1.2⟩,hq.2⟩
  have hspe := Model2.isDoubleNullSolution_mono hse hPe
    ((uniqueDiffOn_uIcc_of_ne hu₀2.ne).prod (uniqueDiffOn_uIcc_of_ne hξ12.ne))
  obtain ⟨-,hXLk,-,hrLk,-,hRayL⟩ := gt23_rectangle_edgeData hu₀2.ne
    hξ12.ne hspe
  have hcorner : XB u₀ = XL ξ₁ := by
    have hdp : ((u₀,ξ₁) : ℝ × ℝ) ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ :=
      Or.inr ⟨⟨(le_refl u₁).trans hu₀x.le,hu₀2.le⟩,rfl⟩
    simp only [XB,XL,e.data.1 hdp,e.data.2.1 hdp,e.data.2.2 hdp]
  have hrdata : ∀ v ∈ uIcc ξ₁ ξ₂, 2*r₀ ≤ (XL v).1 := by
    intro v hv
    have hmem : ((u₀,v) : ℝ × ℝ) ∈ Re := ⟨hu₀Re,hv⟩
    have hmm : e.radius pm ≤ e.radius (u₀,v) := hmin hmem
    simp only [XL]
    dsimp [r₀]
    linarith
  obtain ⟨a',_,haeq,_,hget⟩ := gt10 (Λ := Λ) hAu.ne' hξ12.ne hr₀ hcorner hrdata k hk
    hXBk hXLk hrBk hrLk hRayB hRayL
  have hN0 := (gt10DataNorm_facts hAu.ne' hξ12.ne hk hXBk hXLk).1
  have hNC : gt10DataNorm u₀ uA ξ₁ ξ₂ XB XL ≤ C := by
    have hBB := hbottom uA u₀ huA hAu hu₀2.le
    have hLL := gt23_traceV_norms hξ12.ne hr2 hω2 hφ2 hval hder hu₀Re
    apply gt23_dataNorm_upper
    · intro u hu'
      rw [uIcc_of_ge hAu.le] at hu'
      exact (hBB u hu').1.trans (le_max_left _ _)
    · intro u hu'
      rw [uIcc_of_ge hAu.le] at hu' ⊢
      exact (hBB u hu').2.trans (le_max_left _ _)
    · intro v hv'
      exact (hLL v hv').1.trans (le_max_right _ _)
    · intro v hv'
      exact (hLL v hv').2.trans (le_max_right _ _)
  have hage : as ≤ a' := by
    rw [haeq]
    exact aStarGT10_mono le_rfl (abs_nonneg _) le_rfl hr₀ le_rfl (abs_nonneg _) hNC hN0
  have hthin : |uA - u₀| ≤ a' := by
    have : |uA - u₀| = h + h₂ := by
      rw [abs_of_neg (by linarith)]; dsimp [uA,u₀]; ring
    rw [this]; linarith
  obtain ⟨X,hX,hXpos,hXL',hXB',-⟩ := hget hthin
  have hPI : (uIcc u₀ uA ×ˢ uIcc ξ₁ ξ₂) = Icc uA u₀ ×ˢ Icc ξ₁ ξ₂ := by
    simp only [uIcc_of_ge hAu.le,uIcc_of_le hξ12.le]
  refine ⟨uA,u₀,r₀,X,?_,?_,hu₀x,hu₀2,hr₀,?_,?_,?_,?_,?_⟩
  · linarith
  · dsimp [uA]; linarith
  · simpa only [hPI] using hX
  · simpa only [hPI] using hXpos
  · intro v hv
    exact hXL' v (by simpa only [uIcc_of_le hξ12.le] using hv)
  · intro u hu
    exact hXB' u (by simpa only [uIcc_of_ge hAu.le] using hu)
  · intro p hp
    rcases hp with hp | hp
    · exact hdata (Or.inl hp)
    · exact hQd ⟨⟨huA.trans hp.1.1,hp.1.2⟩,hp.2 ▸ le_rfl,by rw [hp.2]; linarith⟩

end CriticalCollapse.Vc218
