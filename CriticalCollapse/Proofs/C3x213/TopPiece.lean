module

public import CriticalCollapse.Proofs.C3x213.LeftPiece

@[expose] public section
namespace CriticalCollapse.C3x213
open Set Filter Topology LocRi191 GtCore148 Gt10Fix169 Goursat

/-- Horizontal-trace analogue of `LocRi191.gt23_traceV_norms`: bounds on values
and `u`-partials of a `C²` triple on a closed rectangle bound every horizontal
trace and its within-interval derivative. -/
theorem traceU_norms {u₀ u₁ v₀ v₁ C : ℝ} (hu : u₀ ≠ u₁)
    {r ω φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hω : ContDiffOn ℝ 2 ω (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hφ : ContDiffOn ℝ 2 φ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hval : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, |r p| ≤ C ∧ |ω p| ≤ C ∧ |φ p| ≤ C)
    (hder : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      |partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) r p| ≤ C ∧
      |partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ω p| ≤ C ∧
      |partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) φ p| ≤ C)
    {v : ℝ} (hv : v ∈ uIcc v₀ v₁) :
    ∀ u ∈ uIcc u₀ u₁, ‖(r (u,v),ω (u,v),φ (u,v))‖ ≤ C ∧
      ‖derivWithin (fun s => (r (s,v),ω (s,v),φ (s,v))) (uIcc u₀ u₁) u‖ ≤ C := by
  intro u huI
  have hp : (u,v) ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁ := ⟨huI,hv⟩
  have hd := (Calc.hasDerivWithinAt_slice_partialU hv
    (hr.differentiableOn (by norm_num) (u,v) hp)).prodMk
    ((Calc.hasDerivWithinAt_slice_partialU hv
      (hω.differentiableOn (by norm_num) (u,v) hp)).prodMk
      (Calc.hasDerivWithinAt_slice_partialU hv
        (hφ.differentiableOn (by norm_num) (u,v) hp)))
  have he := hd.derivWithin (Goursat.uniqueDiffOn_uIcc_of_ne hu u huI)
  constructor
  · simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using hval (u,v) hp
  · rw [he]
    simpa only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] using hder (u,v) hp

/-- Graph node GT-CONT-RM, inclusion, top piece (piece 1
"T", with GT-10 and GT-17, then the new development of L.697–702): every point of
`D_max^{R′}` with `u₁′ < u < u₂′` (in particular on the top edge `ξ = ξ₂′`) belongs
to `D_max` when the top edge of `R′` is not on `∂K_M`. The strip `T` of positive
width above the point is built by GT-10 (in swapped orientation) from the trace of
`X^{R′}` on a horizontal segment and the trace of `X` on the extended data edge
`L′_h`; a single numerical C¹ data bound is fixed before the widths. -/
theorem gtContRM_topPoint {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ uM uS XM : ℝ}
    (hu : uM < uS) (hv : uS < XM)
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM uM uS XM)
      (Geom.dataM uM uS XM) centerLine a Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d)
    (hR : Geom.kR u₁ u₂ ξ₁ ξ₂ ⊆ Geom.kM uM uS XM \ centerLine)
    (hdata : Geom.dataR u₁ u₂ ξ₁ ξ₂ ⊆ d.domain)
    (e : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
      (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a d.lapse d.radius d.scalar)
    (hξX : ξ₂ < XM) {x : ℝ × ℝ} (hx : x ∈ e.domain) (hx1 : u₁ < x.1) (hx2 : x.1 < u₂)
    (hxξ1 : ξ₁ < x.2) : x ∈ d.domain := by
  classical
  let K := Geom.kM uM uS XM
  have hk : 2 ≤ k := d.solution.1
  have hxR := e.sub hx
  have hu12 : u₁ < u₂ := hx1.trans hx2
  have hξ12 : ξ₁ < ξ₂ := hxξ1.trans_le hxR.2.2
  have hcornerK := hR (show ((u₂,ξ₁) : ℝ × ℝ) ∈ Geom.kR u₁ u₂ ξ₁ ξ₂ from
    ⟨⟨hu12.le,le_rfl⟩,le_rfl,hξ12.le⟩)
  have hu2ξ1 : u₂ < ξ₁ := lt_of_le_of_ne hcornerK.1.2.2.1 hcornerK.2
  have hu2S : u₂ ≤ uS := hcornerK.1.2.1
  have huM : uM ≤ u₁ := (hR (show ((u₁,ξ₁) : ℝ × ℝ) ∈ Geom.kR u₁ u₂ ξ₁ ξ₂ from
    ⟨⟨le_rfl,hu12.le⟩,le_rfl,hξ12.le⟩)).1.1
  have heq := C3xCont212.gtContRM_agreement d hR hdata e
  -- Step 0: room to the left of x inside D_max^{R'}
  obtain ⟨Oe,hOe,heO⟩ := e.relativeOpen
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hOe x (heO ▸ hx).1
  let t := min (ε/2) (x.1 - u₁)
  have ht0 : 0 < t := lt_min (by positivity) (by linarith)
  let ul := x.1 - t
  have hul1 : u₁ ≤ ul := by dsimp [ul,t]; linarith [min_le_right (ε/2) (x.1 - u₁)]
  have hulx : ul < x.1 := by dsimp [ul]; linarith
  have hleft : ((ul,x.2) : ℝ × ℝ) ∈ e.domain := by
    rw [heO]
    refine ⟨hball ?_,⟨hul1,hulx.le.trans hxR.1.2⟩,hxR.2⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_self, abs_zero]
    have : |ul - x.1| = t := by dsimp [ul]; rw [abs_of_neg (by linarith)]; ring
    rw [this]
    exact max_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith)) hε
  let Re := uIcc u₂ ul ×ˢ uIcc ξ₁ x.2
  have hReI : Re = Icc ul u₂ ×ˢ Icc ξ₁ x.2 := by
    simp only [Re, uIcc_of_ge (hulx.trans hx2).le, uIcc_of_le hxξ1.le]
  have hRe : Re ⊆ e.domain := by
    intro q hq
    rw [hReI] at hq
    exact e.past.2 _ hleft q ⟨⟨hul1.trans hq.1.1,hq.1.2⟩,hq.2.1,hq.2.2.trans hxR.2.2⟩
      ⟨hq.1.1,hq.2.2⟩
  have hReC : IsCompact Re := isCompact_uIcc.prod isCompact_uIcc
  have hReU : UniqueDiffOn ℝ Re :=
    (uniqueDiffOn_uIcc_of_ne (hulx.trans hx2).ne').prod (uniqueDiffOn_uIcc_of_ne hxξ1.ne)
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
  obtain ⟨pm,hpm,hmin⟩ := hReC.exists_isMinOn ⟨x,by rw [hReI]; exact
    ⟨⟨hulx.le,hx2.le⟩,hxξ1.le,le_rfl⟩⟩ (hse.2.2.2.1.continuousOn)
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
  let as := aStarGT10 |Λ| r₀ |ul - u₂| C
  have has : 0 < as := aStarGT10_pos (abs_nonneg _) hr₀ (abs_nonneg _) hC0
  -- Step 3: the top piece by GT-10, in swapped orientation
  let h := min h₀ (as/2)
  let h₂ := min (as/2) ((x.2 - ξ₁)/2)
  have hh : 0 < h := lt_min hh₀ (by positivity)
  have hh₂ : 0 < h₂ := lt_min (by positivity) (by linarith)
  have hhh₀ : h ≤ h₀ := min_le_left _ _
  have hhas : h ≤ as/2 := min_le_right _ _
  have hh₂as : h₂ ≤ as/2 := min_le_left _ _
  have hh₂ξ : h₂ ≤ (x.2 - ξ₁)/2 := min_le_right _ _
  let ξ₀ := x.2 - h₂
  let ξA := x.2 + h
  have hξ₀1 : ξ₁ < ξ₀ := by dsimp [ξ₀]; linarith
  have hξ₀x : ξ₀ < x.2 := by dsimp [ξ₀]; linarith
  have hxA : x.2 < ξA := by dsimp [ξA]; linarith
  have hξA : ξA ≤ ξ₂ + h₀ := by dsimp [ξA]; linarith [hxR.2.2]
  have hξ₀A : ξ₀ < ξA := hξ₀x.trans hxA
  have hulu2 : ul < u₂ := hulx.trans hx2
  let XL : ℝ → ℝ × ℝ × ℝ := fun u => (e.radius (u,ξ₀),Real.log (e.lapse (u,ξ₀)),e.scalar (u,ξ₀))
  have hξ₀Re : ξ₀ ∈ uIcc ξ₁ x.2 := by rw [uIcc_of_le hxξ1.le]; exact ⟨hξ₀1.le,hξ₀x.le⟩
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
  let Pe := uIcc u₂ ul ×ˢ uIcc ξ₀ x.2
  have hPe : Pe ⊆ Re := by
    intro q hq
    rw [hReI]
    change q ∈ uIcc u₂ ul ×ˢ uIcc ξ₀ x.2 at hq
    rw [uIcc_of_ge hulu2.le, uIcc_of_le hξ₀x.le] at hq
    exact ⟨hq.1,hξ₀1.le.trans hq.2.1,hq.2.2⟩
  have hspe := Model2.isDoubleNullSolution_mono hse hPe
    ((uniqueDiffOn_uIcc_of_ne hulu2.ne').prod (uniqueDiffOn_uIcc_of_ne hξ₀x.ne))
  obtain ⟨hXLk,-,hrLk,-,hRayL,-⟩ := gt23_rectangle_edgeData hulu2.ne' hξ₀x.ne hspe
  have hcorner : XB ξ₀ = XL u₂ := by
    have hdp : ((u₂,ξ₀) : ℝ × ℝ) ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ :=
      Or.inl ⟨rfl,hξ₀1.le,hξ₀x.le.trans hxR.2.2⟩
    simp only [XB,XL,e.data.1 hdp,e.data.2.1 hdp,e.data.2.2 hdp]
  have hrdata : ∀ u ∈ uIcc u₂ ul, 2*r₀ ≤ (XL u).1 := by
    intro u hu'
    have hmem : ((u,ξ₀) : ℝ × ℝ) ∈ Re := ⟨hu',hξ₀Re⟩
    have hmm : e.radius pm ≤ e.radius (u,ξ₀) := hmin hmem
    simp only [XL]
    dsimp [r₀]
    linarith
  obtain ⟨a',_,haeq,_,hget⟩ := gt10 (Λ := Λ) hξ₀A.ne hulu2.ne' hr₀ hcorner hrdata k hk
    hXBk hXLk hrBk hrLk hRayB hRayL
  have hN0 := (gt10DataNorm_facts hξ₀A.ne hulu2.ne' hk hXBk hXLk).1
  have hNC : gt10DataNorm ξ₀ ξA u₂ ul XB XL ≤ C := by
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
  have hX : IsDoubleNullSolution k Λ (uIcc u₂ ul ×ˢ uIcc ξ₀ ξA)
      (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) :=
    gt10_swap_solution hξ₀A.ne hulu2.ne' hZ
  have hXpos : ∀ p ∈ uIcc u₂ ul ×ˢ uIcc ξ₀ ξA, r₀ ≤ (X p).1 :=
    fun p hp => hZpos p.swap ⟨hp.2,hp.1⟩
  -- Step 4: the new development and maximality
  let P := uIcc u₂ ul ×ˢ uIcc ξ₀ ξA
  have hPI : P = Icc ul u₂ ×ˢ Icc ξ₀ ξA := by
    simp only [P, uIcc_of_ge hulu2.le, uIcc_of_le hξ₀A.le]
  let V := Ioo ul u₂ ×ˢ Ioo ξ₀ ξA
  have hVo : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have hVP : V ⊆ P := by
    rw [hPI]; exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hVK : V ⊆ K := by
    intro q hq
    exact ⟨by linarith [hq.1.1],by linarith [hq.1.2],by linarith [hq.1.2,hq.2.1],
      by linarith [hq.2.2]⟩
  have hVΓ : ∀ p ∈ V, p ∉ centerLine := by
    intro p hp hc
    have : p.1 = p.2 := hc
    linarith [hp.1.2,hp.2.1]
  have hsolV := Model2.isDoubleNullSolution_mono hX hVP hVo.uniqueDiffOn
  have hagree : EqOn (fun p => Real.exp (X p).2.1) d.lapse (d.domain ∩ V) ∧
      EqOn (fun p => (X p).1) d.radius (d.domain ∩ V) ∧
      EqOn (fun p => (X p).2.2) d.scalar (d.domain ∩ V) := by
    have hall : ∀ y ∈ d.domain ∩ V, Real.exp (X y).2.1 = d.lapse y ∧
        (X y).1 = d.radius y ∧ (X y).2.2 = d.scalar y := by
      intro y hy
      have hy1 : y.1 < u₂ := hy.2.1.2
      have hy2 : ξ₀ < y.2 := hy.2.2.1
      let Q := uIcc u₂ y.1 ×ˢ uIcc ξ₀ y.2
      have hQI : Q = Icc y.1 u₂ ×ˢ Icc ξ₀ y.2 := by
        simp only [Q, uIcc_of_ge hy1.le, uIcc_of_le hy2.le]
      have hQK : Q ⊆ K := by
        intro q hq
        rw [hQI] at hq
        exact ⟨by linarith [hq.1.1,hy.2.1.1],by linarith [hq.1.2],
          by linarith [hq.1.2,hq.2.1],by linarith [hq.2.2,hy.2.2.2]⟩
      have hQd' : Q ⊆ d.domain := by
        intro q hq
        refine d.past.2 y hy.1 q (hQK hq) ?_
        rw [hQI] at hq
        exact ⟨hq.1.1,hq.2.2⟩
      have hQP : Q ⊆ P := by
        intro q hq
        rw [hQI] at hq
        rw [hPI]
        exact ⟨⟨by linarith [hq.1.1,hy.2.1.1],hq.1.2⟩,hq.2.1,by linarith [hq.2.2,hy.2.2.2]⟩
      have hUQ : UniqueDiffOn ℝ Q :=
        (uniqueDiffOn_uIcc_of_ne hy1.ne').prod (uniqueDiffOn_uIcc_of_ne hy2.ne)
      have h₁ := Model2.isDoubleNullSolution_mono hX hQP hUQ
      have h₂ := Model2.isDoubleNullSolution_mono d.solution hQd' hUQ
      have hQΓ : ∀ q ∈ Q, q ∉ centerLine := by
        intro q hq hc
        have : q.1 = q.2 := hc
        rw [hQI] at hq
        linarith [hq.1.2,hq.2.1]
      have hres := Bnc181.bnc04_rectangle_eq hy1.ne' hy2.ne h₁ h₂ subset_rfl
        (fun q hq => hr₀.trans_le (hXpos q (hQP hq)))
        (fun q hq => d.positive q (hQd' hq) (hQΓ q hq))
        (fun v hv => by
          have hvA : v ∈ uIcc ξ₀ ξA := by
            rw [uIcc_of_le hy2.le] at hv
            rw [uIcc_of_le hξ₀A.le]
            exact ⟨hv.1,hv.2.trans hy.2.2.2.le⟩
          have hmemd : ((u₂,v) : ℝ × ℝ) ∈ d.domain := hQd' ⟨left_mem_uIcc,hv⟩
          have hlap := d.solution.2.2.2.2.2.1 _ hmemd
          change Real.exp (Z (v,u₂)).2.1 = _ ∧ (Z (v,u₂)).1 = _ ∧ (Z (v,u₂)).2.2 = _
          rw [hZB v hvA]
          simp only [XB, Real.exp_log hlap]
          exact ⟨trivial,trivial,trivial⟩)
        (fun u hu' => by
          have hul' : u ∈ uIcc u₂ ul := by
            rw [uIcc_of_ge hy1.le] at hu'
            rw [uIcc_of_ge hulu2.le]
            exact ⟨by linarith [hu'.1,hy.2.1.1],hu'.2⟩
          have hmemd : ((u,ξ₀) : ℝ × ℝ) ∈ d.domain := hQd' ⟨hu',left_mem_uIcc⟩
          have hmeme : ((u,ξ₀) : ℝ × ℝ) ∈ e.domain := hRe ⟨hul',hξ₀Re⟩
          have hlap := e.solution.2.2.2.2.2.1 _ hmeme
          change Real.exp (Z (ξ₀,u)).2.1 = _ ∧ (Z (ξ₀,u)).1 = _ ∧ (Z (ξ₀,u)).2.2 = _
          rw [hZL u hul']
          simp only [XL, Real.exp_log hlap]
          exact ⟨(heq.1 ⟨hmemd,hmeme⟩).symm,(heq.2.1 ⟨hmemd,hmeme⟩).symm,
            (heq.2.2 ⟨hmemd,hmeme⟩).symm⟩)
      exact hres y (by
        rw [uIcc_of_ge hy1.le, uIcc_of_le hy2.le]
        exact ⟨⟨le_rfl,hy1.le⟩,hy2.le,le_rfl⟩)
    exact ⟨fun y hy => (hall y hy).1,fun y hy => (hall y hy).2.1,fun y hy => (hall y hy).2.2⟩
  have hpast : Geom.IsBPast K (d.domain ∪ V) := by
    refine ⟨fun p hp => hp.elim (fun hh => d.sub hh) (fun hh => hVK hh),?_⟩
    intro p hp q hq hqp
    rcases hp with hp | hp
    · exact Or.inl (d.past.2 p hp q hq hqp)
    have hqA : q.2 < ξA := lt_of_le_of_lt hqp.2 hp.2.2
    have hqul : ul < q.1 := lt_of_lt_of_le hp.1.1 hqp.1
    by_cases hq1 : u₂ ≤ q.1
    · have hmem : ((u₂,max ξ₁ q.2) : ℝ × ℝ) ∈ d.domain :=
        hQd ⟨⟨by linarith,le_rfl⟩,le_max_left _ _,max_le (by linarith) (by linarith)⟩
      exact Or.inl (d.past.2 _ hmem q hq ⟨hq1,le_max_right _ _⟩)
    have hq1' : q.1 < u₂ := lt_of_not_ge hq1
    by_cases hq0 : ξ₀ < q.2
    · exact Or.inr ⟨⟨hqul,hq1'⟩,hq0,hqA⟩
    by_cases hq2 : q.2 ≤ ξ₁
    · have hmem : ((q.1,ξ₁) : ℝ × ℝ) ∈ d.domain :=
        hdata (Or.inr ⟨⟨hul1.trans hqul.le,hq1'.le⟩,rfl⟩)
      exact Or.inl (d.past.2 _ hmem q hq ⟨le_rfl,hq2⟩)
    have hqe : q ∈ e.domain := hRe (by
      rw [hReI]
      exact ⟨⟨hqul.le,hq1'.le⟩,(lt_of_not_ge hq2).le,(le_of_not_gt hq0).trans hξ₀x.le⟩)
    exact Or.inl (gtContRM_belowTop hu hv d hmax hR hdata e
      ⟨hqe,(le_of_not_gt hq0).trans_lt (hξ₀x.trans_le hxR.2.2)⟩)
  have hsub := gtContRM_absorb hu hv d hmax (V := V)
    (ΩV := fun p => Real.exp (X p).2.1) (rV := fun p => (X p).1) (φV := fun p => (X p).2.2)
    ⟨V,hVo,(inter_eq_left.mpr hVK).symm⟩ hVΓ hsolV
    (fun p hp => hr₀.trans_le (hXpos p (hVP hp))) hagree hpast
  exact hsub ⟨⟨hulx,hx2⟩,hξ₀x,hxA⟩

/-- Graph node GT-CONT-RM (proof L.683–702): under (DM),
for `R′ = [u₁′,u₂′] × [ξ₁′,ξ₂′] ⊂ K_M ∖ Γ_K` with `L′ ∪ B′ ⊂ D_max` and the
induced rectangle development `D_max^{R′}`: `X^{R′} = X` on
`D_max^{R′} ∩ D_max`, and every point of `D_max^{R′}` other than the outer
corner `(u₁′, ξ₂′)` lies in `D_max`; the corner too when both outer edges lie
on `∂K_M`. -/
theorem gtContRM_offCorner {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ uM uS XM : ℝ}
    (hu : uM < uS) (hv : uS < XM)
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM uM uS XM)
      (Geom.dataM uM uS XM) centerLine a Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d)
    (hR : Geom.kR u₁ u₂ ξ₁ ξ₂ ⊆ Geom.kM uM uS XM \ centerLine)
    (hdata : Geom.dataR u₁ u₂ ξ₁ ξ₂ ⊆ d.domain)
    (e : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
      (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a d.lapse d.radius d.scalar) :
    (EqOn e.lapse d.lapse (e.domain ∩ d.domain) ∧
      EqOn e.radius d.radius (e.domain ∩ d.domain) ∧
      EqOn e.scalar d.scalar (e.domain ∩ d.domain)) ∧
    (∀ p ∈ e.domain, p ≠ (u₁,ξ₂) → p ∈ d.domain) ∧
    (u₁ = uM → ξ₂ = XM → e.domain ⊆ d.domain) := by
  have heq := C3xCont212.gtContRM_agreement d hR hdata e
  refine ⟨⟨fun p hp => (heq.1 ⟨hp.2,hp.1⟩).symm,fun p hp => (heq.2.1 ⟨hp.2,hp.1⟩).symm,
    fun p hp => (heq.2.2 ⟨hp.2,hp.1⟩).symm⟩,?_,fun h1 h2 =>
    (gtContRM_of_boundaryEdges hu hv d hmax hR hdata h1 h2 e).2⟩
  intro p hp hpc
  have hpR := e.sub hp
  by_cases hp2 : p.2 < ξ₂
  · exact gtContRM_belowTop hu hv d hmax hR hdata e ⟨hp,hp2⟩
  have hp2' : p.2 = ξ₂ := le_antisymm hpR.2.2 (le_of_not_gt hp2)
  by_cases h2 : p.1 = u₂
  · exact hdata (Or.inl ⟨h2,hpR.2⟩)
  have hpu : p.1 < u₂ := lt_of_le_of_ne hpR.1.2 h2
  have hp1 : u₁ < p.1 := by
    rcases lt_or_eq_of_le hpR.1.1 with h | h
    · exact h
    · exact absurd (Prod.ext h.symm hp2') hpc
  by_cases h1 : ξ₁ = p.2
  · exact hdata (Or.inr ⟨hpR.1,h1.symm⟩)
  have hpξ : ξ₁ < p.2 := lt_of_le_of_ne hpR.2.1 h1
  have hξX : ξ₂ ≤ XM := (hR (show ((u₂,ξ₂) : ℝ × ℝ) ∈ Geom.kR u₁ u₂ ξ₁ ξ₂ from
    ⟨⟨hpR.1.1.trans hpR.1.2,le_rfl⟩,hpR.2.1.trans hpR.2.2,le_rfl⟩)).1.2.2.2
  rcases lt_or_eq_of_le hξX with hlt | heqX
  · exact gtContRM_topPoint hu hv d hmax hR hdata e hlt hp hp1 hpu hpξ
  · exact gtContRM_kMEdges hu hv d hmax hR hdata e ⟨hp,Or.inl hp1,hpu,hpξ,Or.inr heqX⟩

end CriticalCollapse.C3x213
