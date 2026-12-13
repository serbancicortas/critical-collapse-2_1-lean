module

public import CriticalCollapse.Proofs.C3x213.Absorb
public import CriticalCollapse.Proofs.C3xCont212.RectangleData
public import CriticalCollapse.Proofs.LocRi191.BottomNorm
public import CriticalCollapse.Proofs.LocRi191.EdgeData

@[expose] public section
namespace CriticalCollapse.C3x213
open Set Filter Topology LocRi191 GtCore148 Gt10Fix169 Goursat

/-- A compact subset of an open set of the plane has a uniform square
neighbourhood inside it. -/
theorem square_nhd_of_compact {S O : Set (ℝ × ℝ)} (hS : IsCompact S) (hO : IsOpen O)
    (hSO : S ⊆ O) : ∃ ε > 0, ∀ p : ℝ × ℝ, (∃ s ∈ S, |p.1 - s.1| < ε ∧ |p.2 - s.2| < ε) →
      p ∈ O := by
  obtain ⟨ε,hε,hsub⟩ := hS.exists_thickening_subset_open hO hSO
  refine ⟨ε,hε,?_⟩
  rintro p ⟨s,hs,h1,h2⟩
  apply hsub
  rw [Metric.mem_thickening_iff]
  refine ⟨s,hs,?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt h1 h2

/-- Graph node GT-CONT-RM, inclusion, left piece (piece 2
"Lp", with GT-10 and GT-17, then the new development of L.697–702): every point of
`D_max^{R′}` strictly below the top edge of `R′` belongs to `D_max`, when the left
edge of `R′` is not on `∂K_M`. The strip `Lp` of positive width to the left of the
point is built by GT-10 from the trace of `X^{R′}` on a vertical segment and the
trace of `X` on the extended data edge `B′_h`; a single numerical C¹ data bound is
fixed before the widths. -/
theorem gtContRM_leftPoint {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ uM uS XM : ℝ}
    (hu : uM < uS) (hv : uS < XM)
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM uM uS XM)
      (Geom.dataM uM uS XM) centerLine a Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d)
    (hR : Geom.kR u₁ u₂ ξ₁ ξ₂ ⊆ Geom.kM uM uS XM \ centerLine)
    (hdata : Geom.dataR u₁ u₂ ξ₁ ξ₂ ⊆ d.domain)
    (e : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
      (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a d.lapse d.radius d.scalar)
    (hu1 : uM < u₁) {x : ℝ × ℝ} (hx : x ∈ e.domain) (hx2 : x.1 < u₂)
    (hxξ1 : ξ₁ < x.2) (hxξ2 : x.2 < ξ₂) : x ∈ d.domain := by
  classical
  let K := Geom.kM uM uS XM
  have hk : 2 ≤ k := d.solution.1
  have hxR := e.sub hx
  have hu12 : u₁ < u₂ := hxR.1.1.trans_lt hx2
  have hξ12 : ξ₁ < ξ₂ := hxξ1.trans hxξ2
  have hcornerK := hR (show ((u₂,ξ₁) : ℝ × ℝ) ∈ Geom.kR u₁ u₂ ξ₁ ξ₂ from
    ⟨⟨hu12.le,le_rfl⟩,le_rfl,hξ12.le⟩)
  have hu2ξ1 : u₂ < ξ₁ := lt_of_le_of_ne hcornerK.1.2.2.1 hcornerK.2
  have hu2S : u₂ ≤ uS := hcornerK.1.2.1
  have hξ2X : ξ₂ ≤ XM := (hR (show ((u₂,ξ₂) : ℝ × ℝ) ∈ Geom.kR u₁ u₂ ξ₁ ξ₂ from
    ⟨⟨hu12.le,le_rfl⟩,hξ12.le,le_rfl⟩)).1.2.2.2
  have heq := C3xCont212.gtContRM_agreement d hR hdata e
  -- Step 0: room above x inside D_max^{R'}
  obtain ⟨Oe,hOe,heO⟩ := e.relativeOpen
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hOe x (heO ▸ hx).1
  let t := min (ε/2) (ξ₂ - x.2)
  have ht0 : 0 < t := lt_min (by positivity) (by linarith)
  let η := x.2 + t
  have hηξ2 : η ≤ ξ₂ := by dsimp [η,t]; linarith [min_le_right (ε/2) (ξ₂ - x.2)]
  have hxη : x.2 < η := by dsimp [η]; linarith
  have htop : ((x.1,η) : ℝ × ℝ) ∈ e.domain := by
    rw [heO]
    refine ⟨hball ?_,hxR.1,hxξ1.le.trans hxη.le,hηξ2⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [sub_self, abs_zero]
    have : |η - x.2| = t := by dsimp [η]; rw [add_sub_cancel_left, abs_of_pos ht0]
    rw [this]
    exact max_lt hε (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  let Re := uIcc x.1 u₂ ×ˢ uIcc ξ₁ η
  have hReI : Re = Icc x.1 u₂ ×ˢ Icc ξ₁ η := by
    simp only [Re, uIcc_of_le hx2.le, uIcc_of_le (hxξ1.trans hxη).le]
  have hRe : Re ⊆ e.domain := by
    intro q hq
    rw [hReI] at hq
    exact e.past.2 _ htop q ⟨⟨hxR.1.1.trans hq.1.1,hq.1.2⟩,hq.2.1,hq.2.2.trans hηξ2⟩
      ⟨hq.1.1,hq.2.2⟩
  have hReC : IsCompact Re := isCompact_uIcc.prod isCompact_uIcc
  have hReU : UniqueDiffOn ℝ Re :=
    (uniqueDiffOn_uIcc_of_ne hx2.ne).prod (uniqueDiffOn_uIcc_of_ne (hxξ1.trans hxη).ne)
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
  obtain ⟨pm,hpm,hmin⟩ := hReC.exists_isMinOn ⟨x,by rw [hReI]; exact
    ⟨⟨le_rfl,hx2.le⟩,hxξ1.le,hxη.le⟩⟩ (hse.2.2.2.1.continuousOn)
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
  let as := aStarGT10 |Λ| r₀ |η - ξ₁| C
  have has : 0 < as := aStarGT10_pos (abs_nonneg _) hr₀ (abs_nonneg _) hC0
  -- Step 3: the left piece by GT-10
  let h := min h₀ (as/2)
  let h₂ := min (as/2) ((u₂ - x.1)/2)
  have hh : 0 < h := lt_min hh₀ (by positivity)
  have hh₂ : 0 < h₂ := lt_min (by positivity) (by linarith)
  have hhh₀ : h ≤ h₀ := min_le_left _ _
  have hhas : h ≤ as/2 := min_le_right _ _
  have hh₂as : h₂ ≤ as/2 := min_le_left _ _
  have hh₂u : h₂ ≤ (u₂ - x.1)/2 := min_le_right _ _
  let u₀ := x.1 + h₂
  let uA := x.1 - h
  have hu₀2 : u₀ < u₂ := by dsimp [u₀]; linarith
  have huA : u₁ - h₀ ≤ uA := by dsimp [uA]; linarith [hxR.1.1]
  have hAu : uA < u₀ := by dsimp [uA,u₀]; linarith
  have hu₀x : x.1 < u₀ := by dsimp [u₀]; linarith
  let XL : ℝ → ℝ × ℝ × ℝ := fun v => (e.radius (u₀,v),Real.log (e.lapse (u₀,v)),e.scalar (u₀,v))
  have hu₀Re : u₀ ∈ uIcc x.1 u₂ := by rw [uIcc_of_le hx2.le]; exact ⟨hu₀x.le,hu₀2.le⟩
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
  let Pe := uIcc u₀ u₂ ×ˢ uIcc ξ₁ η
  have hPe : Pe ⊆ Re := by
    intro q hq
    rw [hReI]
    change q ∈ uIcc u₀ u₂ ×ˢ uIcc ξ₁ η at hq
    rw [uIcc_of_le hu₀2.le, uIcc_of_le (hxξ1.trans hxη).le] at hq
    exact ⟨⟨hu₀x.le.trans hq.1.1,hq.1.2⟩,hq.2⟩
  have hspe := Model2.isDoubleNullSolution_mono hse hPe
    ((uniqueDiffOn_uIcc_of_ne hu₀2.ne).prod (uniqueDiffOn_uIcc_of_ne (hxξ1.trans hxη).ne))
  obtain ⟨-,hXLk,-,hrLk,-,hRayL⟩ := gt23_rectangle_edgeData hu₀2.ne
    (hxξ1.trans hxη).ne hspe
  have hcorner : XB u₀ = XL ξ₁ := by
    have hdp : ((u₀,ξ₁) : ℝ × ℝ) ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂ :=
      Or.inr ⟨⟨hxR.1.1.trans hu₀x.le,hu₀2.le⟩,rfl⟩
    simp only [XB,XL,e.data.1 hdp,e.data.2.1 hdp,e.data.2.2 hdp]
  have hrdata : ∀ v ∈ uIcc ξ₁ η, 2*r₀ ≤ (XL v).1 := by
    intro v hv
    have hmem : ((u₀,v) : ℝ × ℝ) ∈ Re := ⟨hu₀Re,hv⟩
    have hmm : e.radius pm ≤ e.radius (u₀,v) := hmin hmem
    simp only [XL]
    dsimp [r₀]
    linarith
  obtain ⟨a',_,haeq,_,hget⟩ := gt10 (Λ := Λ) hAu.ne' (hxξ1.trans hxη).ne hr₀ hcorner hrdata k hk
    hXBk hXLk hrBk hrLk hRayB hRayL
  have hN0 := (gt10DataNorm_facts hAu.ne' (hxξ1.trans hxη).ne hk hXBk hXLk).1
  have hNC : gt10DataNorm u₀ uA ξ₁ η XB XL ≤ C := by
    have hBB := hbottom uA u₀ huA hAu hu₀2.le
    have hLL := gt23_traceV_norms (hxξ1.trans hxη).ne hr2 hω2 hφ2 hval hder hu₀Re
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
  -- Step 4: the new development and maximality
  let P := uIcc u₀ uA ×ˢ uIcc ξ₁ η
  have hPI : P = Icc uA u₀ ×ˢ Icc ξ₁ η := by
    simp only [P, uIcc_of_ge hAu.le, uIcc_of_le (hxξ1.trans hxη).le]
  let V := Ioo uA u₀ ×ˢ Ioo ξ₁ η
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
      have hy1 : y.1 < u₀ := hy.2.1.2
      have hy2 : ξ₁ < y.2 := hy.2.2.1
      let Q := uIcc u₀ y.1 ×ˢ uIcc ξ₁ y.2
      have hQI : Q = Icc y.1 u₀ ×ˢ Icc ξ₁ y.2 := by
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
          have hvη : v ∈ uIcc ξ₁ η := by
            rw [uIcc_of_le hy2.le] at hv
            rw [uIcc_of_le (hxξ1.trans hxη).le]
            exact ⟨hv.1,hv.2.trans hy.2.2.2.le⟩
          have hmemd : ((u₀,v) : ℝ × ℝ) ∈ d.domain := hQd' ⟨left_mem_uIcc,hv⟩
          have hmeme : ((u₀,v) : ℝ × ℝ) ∈ e.domain := hRe ⟨hu₀Re,hvη⟩
          have hlap := e.solution.2.2.2.2.2.1 _ hmeme
          rw [hXL' v hvη]
          simp only [XL, Real.exp_log hlap]
          exact ⟨(heq.1 ⟨hmemd,hmeme⟩).symm,(heq.2.1 ⟨hmemd,hmeme⟩).symm,
            (heq.2.2 ⟨hmemd,hmeme⟩).symm⟩)
        (fun u hu' => by
          have huA' : u ∈ uIcc u₀ uA := by
            rw [uIcc_of_ge hy1.le] at hu'
            rw [uIcc_of_ge hAu.le]
            exact ⟨by linarith [hu'.1,hy.2.1.1],hu'.2⟩
          have hmemd : ((u,ξ₁) : ℝ × ℝ) ∈ d.domain := hQd' ⟨hu',left_mem_uIcc⟩
          have hlap := d.solution.2.2.2.2.2.1 _ hmemd
          rw [hXB' u huA']
          simp only [XB, Real.exp_log hlap]
          exact ⟨trivial,trivial,trivial⟩)
      exact hres y (by
        rw [uIcc_of_ge hy1.le, uIcc_of_le hy2.le]
        exact ⟨⟨le_rfl,hy1.le⟩,hy2.le,le_rfl⟩)
    exact ⟨fun y hy => (hall y hy).1,fun y hy => (hall y hy).2.1,fun y hy => (hall y hy).2.2⟩
  have hpast : Geom.IsBPast K (d.domain ∪ V) := by
    refine ⟨fun p hp => hp.elim (fun hh => d.sub hh) (fun hh => hVK hh),?_⟩
    intro p hp q hq hqp
    rcases hp with hp | hp
    · exact Or.inl (d.past.2 p hp q hq hqp)
    by_cases hq2 : q.2 ≤ ξ₁
    · by_cases hq1 : q.1 ≤ u₂
      · have hmem : ((q.1,ξ₁) : ℝ × ℝ) ∈ d.domain :=
          hQd ⟨⟨by linarith [hp.1.1,hqp.1],hq1⟩,le_rfl,by linarith⟩
        exact Or.inl (d.past.2 _ hmem q hq ⟨le_rfl,hq2⟩)
      · have hmem : ((u₂,ξ₁) : ℝ × ℝ) ∈ d.domain :=
          hdata (Or.inr ⟨⟨hu12.le,le_rfl⟩,rfl⟩)
        exact Or.inl (d.past.2 _ hmem q hq ⟨(lt_of_not_ge hq1).le,hq2⟩)
    have hq2' : ξ₁ < q.2 := lt_of_not_ge hq2
    have hqη : q.2 < η := lt_of_le_of_lt hqp.2 hp.2.2
    by_cases hq1 : u₂ ≤ q.1
    · have hmem : ((u₂,q.2) : ℝ × ℝ) ∈ d.domain :=
        hdata (Or.inl ⟨rfl,hq2'.le,hqη.le.trans hηξ2⟩)
      exact Or.inl (d.past.2 _ hmem q hq ⟨hq1,le_rfl⟩)
    by_cases hq0 : q.1 < u₀
    · exact Or.inr ⟨⟨lt_of_lt_of_le hp.1.1 hqp.1,hq0⟩,hq2',hqη⟩
    have hqe : q ∈ e.domain := hRe (by
      rw [hReI]
      exact ⟨⟨hu₀x.le.trans (le_of_not_gt hq0),(lt_of_not_ge hq1).le⟩,hq2'.le,hqη.le⟩)
    refine Or.inl (gtContRM_kMEdges hu hv d hmax hR hdata e ⟨hqe,?_,lt_of_not_ge hq1,hq2',?_⟩)
    · exact Or.inl (lt_of_le_of_lt hxR.1.1 (hu₀x.trans_le (le_of_not_gt hq0)))
    · exact Or.inl (hqη.trans_le hηξ2)
  have hsub := gtContRM_absorb hu hv d hmax (V := V)
    (ΩV := fun p => Real.exp (X p).2.1) (rV := fun p => (X p).1) (φV := fun p => (X p).2.2)
    ⟨V,hVo,(inter_eq_left.mpr hVK).symm⟩ hVΓ hsolV
    (fun p hp => hr₀.trans_le (hXpos p (hVP hp))) hagree hpast
  exact hsub ⟨⟨by dsimp [uA]; linarith,hu₀x⟩,hxξ1,hxη⟩

/-- Graph node GT-CONT-RM, inclusion for every point of
`D_max^{R′}` strictly below the top edge `ξ = ξ₂′` of `R′`, with no condition on
the position of `R′` in `K_M`. -/
theorem gtContRM_belowTop {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ uM uS XM : ℝ}
    (hu : uM < uS) (hv : uS < XM)
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (Geom.kM uM uS XM)
      (Geom.dataM uM uS XM) centerLine a Ωd rd φd)
    (hmax : IsMaximalBackwardDevelopment d)
    (hR : Geom.kR u₁ u₂ ξ₁ ξ₂ ⊆ Geom.kM uM uS XM \ centerLine)
    (hdata : Geom.dataR u₁ u₂ ξ₁ ξ₂ ⊆ d.domain)
    (e : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
      (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ a d.lapse d.radius d.scalar) :
    e.domain ∩ {p | p.2 < ξ₂} ⊆ d.domain := by
  rintro p ⟨hp,hp2⟩
  have hpR := e.sub hp
  by_cases h2 : p.1 = u₂
  · exact hdata (Or.inl ⟨h2,hpR.2⟩)
  by_cases h1 : ξ₁ = p.2
  · exact hdata (Or.inr ⟨hpR.1,h1.symm⟩)
  have hpu : p.1 < u₂ := lt_of_le_of_ne hpR.1.2 h2
  have hpξ : ξ₁ < p.2 := lt_of_le_of_ne hpR.2.1 h1
  have huM : uM ≤ u₁ := (hR (show ((u₁,ξ₁) : ℝ × ℝ) ∈ Geom.kR u₁ u₂ ξ₁ ξ₂ from
    ⟨⟨le_rfl,hpR.1.1.trans hpR.1.2⟩,le_rfl,hpR.2.1.trans hpR.2.2⟩)).1.1
  rcases lt_or_eq_of_le huM with hlt | heq
  · exact gtContRM_leftPoint hu hv d hmax hR hdata e hlt hp hpu hpξ hp2
  · exact gtContRM_kMEdges hu hv d hmax hR hdata e ⟨hp,Or.inr heq.symm,hpu,hpξ,Or.inl hp2⟩

end CriticalCollapse.C3x213
