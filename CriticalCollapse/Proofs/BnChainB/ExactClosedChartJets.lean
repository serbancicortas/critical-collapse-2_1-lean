module

public import CriticalCollapse.Proofs.BnChainB.PositiveOrderCharts

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function DoubleNull
open scoped ContDiff

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5). The Bell-polynomial
identities on an entire closed chart side, including the additive
logarithmic Jacobian when the field is the logarithmic lapse. The
order of the statement can be lowered when only fewer jets are needed. -/
theorem bncdCH_closed_chart_jet_identities
    {I J J' : Set ℝ} {x xi g : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {f F : ℝ × ℝ → ℝ} {k : ℕ}
    (hk : k ≤ 3) (hx : IsIncrDiffeoOn 4 x xi J J')
    (hsub : D ⊆ I ×ˢ J') (hcl : D ⊆ closure (interior D))
    (hD : UniqueDiffOn ℝ D)
    (hP : UniqueDiffOn ℝ (paperChartDomain I J x D))
    (hf : ContDiffOn ℝ k f D)
    (hF : ContDiffOn ℝ k F (paperChartDomain I J x D))
    (hg : ContDiffOn ℝ k g J)
    (hid : EqOn F (fun p => f (p.1,x p.2) + g p.2) (paperChartDomain I J x D)) :
    let P := paperChartDomain I J x D
    ∀ p ∈ P,
      let q := (p.1,x p.2)
      let a := derivWithin x J p.2
      let b := iteratedDerivWithin 2 x J p.2
      let c := iteratedDerivWithin 3 x J p.2
      (1 ≤ k → partialV P F p =
        partialV D f q*a + iteratedDerivWithin 1 g J p.2) ∧
      (2 ≤ k → ((partialV P)^[2] F) p =
        ((partialV D)^[2] f) q*a^2 + partialV D f q*b +
          iteratedDerivWithin 2 g J p.2) ∧
      (3 ≤ k → ((partialV P)^[3] F) p =
        ((partialV D)^[3] f) q*a^3 + 3*((partialV D)^[2] f) q*b*a +
          partialV D f q*c + iteratedDerivWithin 3 g J p.2) := by
  intro P
  have hPcl : P ⊆ closure (interior P) := bncdCH_paper_closure_interior hx hsub hcl
  have hproj : MapsTo Prod.snd P J := fun _ hp => hp.1.2
  have hmap : MapsTo (fun p : ℝ × ℝ => (p.1,x p.2)) P D := fun _ hp => hp.2
  have hpath : ContinuousOn (fun p : ℝ × ℝ => (p.1,x p.2)) P :=
    continuous_fst.continuousOn.prodMk
      (hx.contDiffOn.continuousOn.comp continuous_snd.continuousOn hproj)
  have hSrc (j : ℕ) (hj : j ≤ k) :
      ContinuousOn (fun p : ℝ × ℝ => ((partialV D)^[j] f) (p.1,x p.2)) P :=
    (Calc.contDiffOn_iterate_partialV hD j 0
      (hf.of_le (by exact_mod_cast (show 0+j ≤ k by omega)))).continuousOn.comp hpath hmap
  have hTgt (j : ℕ) (hj : j ≤ k) : ContinuousOn ((partialV P)^[j] F) P :=
    (Calc.contDiffOn_iterate_partialV hP j 0
      (hF.of_le (by exact_mod_cast (show 0+j ≤ k by omega)))).continuousOn
  have hChart (j : ℕ) (hj : j ≤ 4) :
      ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin j x J p.2) P :=
    (hx.contDiffOn.continuousOn_iteratedDerivWithin
      (by exact_mod_cast hj) hx.uniqueDiffOn).comp continuous_snd.continuousOn hproj
  have hG (j : ℕ) (hj : j ≤ k) :
      ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin j g J p.2) P :=
    (hg.continuousOn_iteratedDerivWithin
      (by exact_mod_cast hj) hx.uniqueDiffOn).comp continuous_snd.continuousOn hproj
  have hA : ContinuousOn (fun p : ℝ × ℝ => derivWithin x J p.2) P := by
    simpa only [iteratedDerivWithin_one] using hChart 1 (by omega)
  have hExtend {A B : ℝ × ℝ → ℝ} (hA : ContinuousOn A P) (hB : ContinuousOn B P)
      (heq : EqOn A B (interior P)) : EqOn A B P := by
    intro p hp
    have h₁ := (hA p hp).mono interior_subset
    have h₂ := (hB p hp).mono interior_subset
    exact le_antisymm (ContinuousWithinAt.closure_le (hPcl hp) h₁ h₂
      (fun y hy => (heq hy).le)) (ContinuousWithinAt.closure_le (hPcl hp) h₂ h₁
      (fun y hy => (heq hy).ge))
  have hInterior (p : ℝ × ℝ) (hp : p ∈ interior P) :
      let q := (p.1,x p.2)
      let a := derivWithin x J p.2
      let b := iteratedDerivWithin 2 x J p.2
      let c := iteratedDerivWithin 3 x J p.2
      (1 ≤ k → partialV P F p = partialV D f q*a + iteratedDerivWithin 1 g J p.2) ∧
      (2 ≤ k → ((partialV P)^[2] F) p =
        ((partialV D)^[2] f) q*a^2 + partialV D f q*b + iteratedDerivWithin 2 g J p.2) ∧
      (3 ≤ k → ((partialV P)^[3] F) p =
        ((partialV D)^[3] f) q*a^3 + 3*((partialV D)^[2] f) q*b*a +
          partialV D f q*c + iteratedDerivWithin 3 g J p.2) := by
    have hOpen : IsOpen ((fun z : ℝ => (p.1,z)) ⁻¹' interior P) :=
      isOpen_interior.preimage (continuous_const.prodMk continuous_id)
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hp)
    let l := p.2-δ/2
    let r := p.2+δ/2
    let s := Icc l r
    let t := Icc (x l) (x r)
    have hlr : l < r := by dsimp [l,r]; linarith
    have hz : p.2 ∈ s := ⟨by dsimp [l]; linarith,by dsimp [r]; linarith⟩
    have hline (z : ℝ) (hz : z ∈ s) : (p.1,z) ∈ P := by
      apply interior_subset (hball (Metric.mem_ball.mpr ?_))
      rw [Real.dist_eq,abs_lt]
      obtain ⟨hzl,hzr⟩ := hz
      dsimp [l,r] at hzl hzr
      exact ⟨by linarith,by linarith⟩
    have hsJ : s ⊆ J := fun z hz => hproj (hline z hz)
    have hl := hsJ (left_mem_Icc.mpr hlr.le)
    have hr := hsJ (right_mem_Icc.mpr hlr.le)
    have hxlr := hx.strictMonoOn hl hr hlr
    have hs := uniqueDiffOn_Icc hlr
    have ht := uniqueDiffOn_Icc hxlr
    have hm : MapsTo x s t := fun z hz =>
      ⟨hx.strictMonoOn.monotoneOn hl (hsJ hz) hz.1,
        hx.strictMonoOn.monotoneOn (hsJ hz) hr hz.2⟩
    have hlineD (y : ℝ) (hy : y ∈ t) : (p.1,y) ∈ D := by
      obtain ⟨z,hz,rfl⟩ :=
        intermediate_value_Icc hlr.le (hx.contDiffOn.continuousOn.mono hsJ) hy
      exact hmap (hline z hz)
    let fs := fun y => f (p.1,y)
    have hfs : ContDiffOn ℝ k fs t :=
      hf.comp (contDiffOn_const.prodMk contDiffOn_id) hlineD
    have hxs : ContDiffOn ℝ 4 x s := hx.contDiffOn.mono hsJ
    have hRestrict (h : ℝ → ℝ) (j : ℕ) (hh : ContDiffOn ℝ j h J) :
        iteratedDerivWithin j h s p.2 = iteratedDerivWithin j h J p.2 := by
      simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
      rw [iteratedFDerivWithin_subset hsJ hs hx.uniqueDiffOn hh hz]
    have hPull (j : ℕ) (hj : j ≤ k) :
        ((partialV P)^[j] F) p =
          iteratedDerivWithin j (fs ∘ x) s p.2 + iteratedDerivWithin j g J p.2 := by
      have hj' : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
      have hxj : ContDiffOn ℝ j x s := hxs.of_le (by exact_mod_cast (hj.trans (hk.trans (by omega : 3 ≤ 4))))
      have hEq : EqOn (fun y => F (p.1,y)) (fun y => (fs ∘ x) y + g y) s :=
        fun y hy => hid (hline y hy)
      rw [← bncdTU_slice_jet hP hs p.1 hline j (hF.of_le hj') p.2 hz,
        iteratedDerivWithin_congr hEq hz,
        iteratedDerivWithin_fun_add hz hs (((hfs.of_le hj').comp hxj hm) p.2 hz)
          ((hg.of_le hj').mono hsJ p.2 hz),
        hRestrict g j (hg.of_le hj')]
    have hSource (j : ℕ) (hj : j ≤ k) :
        iteratedDerivWithin j fs t (x p.2) = ((partialV D)^[j] f) (p.1,x p.2) :=
      bncdTU_slice_jet hD ht p.1 hlineD j (hf.of_le (by exact_mod_cast hj)) _ (hm hz)
    have hChartJet (j : ℕ) (hj : j ≤ 4) :
        iteratedDerivWithin j x s p.2 = iteratedDerivWithin j x J p.2 :=
      hRestrict x j (hx.contDiffOn.of_le (by exact_mod_cast hj))
    have hFirst := hChartJet 1 (by omega)
    rw [iteratedDerivWithin_one, iteratedDerivWithin_one] at hFirst
    dsimp only
    refine ⟨?_,?_,?_⟩
    · intro h
      have h1 := hSource 1 h
      rw [iteratedDerivWithin_one, iterate_one] at h1
      have hfx := (hfs.of_le (show (1 : ℕ∞ω) ≤ k by exact_mod_cast h)).differentiableOn
        (by norm_num) _ (hm hz)
      rw [← iterate_one (partialV P),hPull 1 h,iteratedDerivWithin_one,
        derivWithin_comp _ hfx (hxs.differentiableOn (by norm_num) _ hz) hm,hFirst,h1]
    · intro h
      have h1 := hSource 1 (by omega)
      rw [iteratedDerivWithin_one, iterate_one] at h1
      have hfx := hfs.of_le (show (2 : ℕ∞ω) ≤ k by exact_mod_cast h)
      rw [hPull 2 h, iteratedDerivWithin_comp_two (hfx _ (hm hz))
        ((hxs.of_le (by norm_num)) _ hz) ht hs hz hm,hFirst,hSource 2 h,h1,hChartJet 2 (by omega)]
    · intro h
      have h1 := hSource 1 (by omega)
      rw [iteratedDerivWithin_one, iterate_one] at h1
      have hfx := hfs.of_le (show (3 : ℕ∞ω) ≤ k by exact_mod_cast h)
      rw [hPull 3 h, iteratedDerivWithin_comp_three (hfx _ (hm hz))
        ((hxs.of_le (by norm_num)) _ hz) ht hs hz hm,hFirst,hSource 3 h,
        hSource 2 (by omega),h1,hChartJet 2 (by omega),hChartJet 3 (by omega)]
  have hc₁ (h : 1 ≤ k) := hSrc 1 h
  simp only [iterate_one] at hc₁
  intro p hp
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have hT := hTgt 1 h
    simp only [iterate_one] at hT
    exact hExtend hT (((hc₁ h).mul hA).add (hG 1 h))
      (fun z hz => (hInterior z hz).1 h) hp
  · exact hExtend (hTgt 2 h)
      ((((hSrc 2 h).mul (hA.pow 2)).add ((hc₁ (by omega)).mul (hChart 2 (by omega)))).add
        (hG 2 h)) (fun z hz => (hInterior z hz).2.1 h) hp
  · exact hExtend (hTgt 3 h)
      (((((hSrc 3 h).mul (hA.pow 3)).add
        (((continuousOn_const.mul (hSrc 2 (by omega))).mul (hChart 2 (by omega))).mul hA)).add
        ((hc₁ (by omega)).mul (hChart 3 (by omega)))).add (hG 3 h))
      (fun z hz => (hInterior z hz).2.2 h) hp

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5). With one outgoing
derivative, every incoming derivative through total order three has
the Bell coefficients for the same chart. The additive lapse correction
disappears at every mixed order, including the outgoing derivative alone. -/
theorem bncdCH_closed_chart_mixed_identities
    {I J J' : Set ℝ} {x xi g : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {f F : ℝ × ℝ → ℝ}
    (hx : IsIncrDiffeoOn 4 x xi J J')
    (hsub : D ⊆ I ×ˢ J') (hcl : D ⊆ closure (interior D))
    (hD : UniqueDiffOn ℝ D)
    (hP : UniqueDiffOn ℝ (paperChartDomain I J x D))
    (hf : ContDiffOn ℝ 3 f D)
    (hF : ContDiffOn ℝ 3 F (paperChartDomain I J x D))
    (hg : ContDiffOn ℝ 1 g J)
    (hid : EqOn F (fun p => f (p.1,x p.2) + g p.2) (paperChartDomain I J x D)) :
    let P := paperChartDomain I J x D
    ∀ p ∈ P,
      let q := (p.1,x p.2)
      let a := derivWithin x J p.2
      let b := iteratedDerivWithin 2 x J p.2
      partialU P F p = partialU D f q ∧
      partialU P (partialV P F) p = partialU D (partialV D f) q*a ∧
      partialU P ((partialV P)^[2] F) p =
        partialU D ((partialV D)^[2] f) q*a^2 + partialU D (partialV D f) q*b := by
  intro P
  have hproj : MapsTo Prod.snd P J := fun _ hp => hp.1.2
  have hmap : MapsTo (fun p : ℝ × ℝ => (p.1,x p.2)) P D := fun _ hp => hp.2
  have heq : EqOn (partialU P F) (fun p => partialU D f (p.1,x p.2)) P :=
    bncdCH_ambient_outgoing hP (hx.contDiffOn.of_le (by norm_num)) hg
      (hf.of_le (by norm_num)) hproj hmap hid
  have hfu : ContDiffOn ℝ (2 : ℕ) (partialU D f) D := Calc.contDiffOn_partialU hD hf
  have hFu : ContDiffOn ℝ (2 : ℕ) (partialU P F) P := Calc.contDiffOn_partialU hP hF
  have h := bncdCH_closed_chart_jet_identities (k := 2) (g := fun _ => 0)
    (by omega) hx hsub hcl hD hP hfu hFu contDiffOn_const
    (by simpa only [add_zero] using heq)
  have hPcl : P ⊆ closure (interior P) := bncdCH_paper_closure_interior hx hsub hcl
  intro p hp
  have hq := hmap hp
  have h1 := (h p hp).1 (by omega)
  have h2 := (h p hp).2.1 (by omega)
  have hP1 := Calc.iterate_partialV_partialU_comm hP hPcl 1
    (hF.of_le (by norm_num)) hp
  have hD1 := Calc.iterate_partialV_partialU_comm hD hcl 1
    (hf.of_le (by norm_num)) hq
  have hP2 := Calc.iterate_partialV_partialU_comm hP hPcl 2
    (hF.of_le (by norm_num)) hp
  have hD2 := Calc.iterate_partialV_partialU_comm hD hcl 2
    (hf.of_le (by norm_num)) hq
  simp only [iterate_one] at hP1 hD1
  simp only [iteratedDerivWithin_fun_const_zero,add_zero,hD1] at h1
  simp only [iteratedDerivWithin_fun_const_zero,add_zero,hD2,hD1] at h2
  exact ⟨heq hp,hP1.symm.trans h1,hP2.symm.trans h2⟩

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5). The pure and mixed
logarithmic lapse identities on the closed image of an actual null
solution. The correction is the logarithm of the same chart Jacobian
in each pure formula and vanishes in the mixed formulas. -/
theorem bncdCH_closed_paper_lapse_identities
    {Λ : ℝ} {I J J' : Set ℝ} {x xi : ℝ → ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hx : IsIncrDiffeoOn 4 x xi J J')
    (hsub : D ⊆ I ×ˢ J') (hcl : D ⊆ closure (interior D))
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ) :
    let P := paperChartDomain I J x D
    let L := fun p => Real.log (paperChartLapse J x Ω p)
    let ℓ := fun p => Real.log (Ω p)
    let g := fun z => Real.log (derivWithin x J z)
    ∀ p ∈ P,
      let q := (p.1,x p.2)
      let a := derivWithin x J p.2
      let b := iteratedDerivWithin 2 x J p.2
      let c := iteratedDerivWithin 3 x J p.2
      L p = ℓ q + g p.2 ∧
      partialV P L p = partialV D ℓ q*a + iteratedDerivWithin 1 g J p.2 ∧
      ((partialV P)^[2] L) p =
        ((partialV D)^[2] ℓ) q*a^2 + partialV D ℓ q*b + iteratedDerivWithin 2 g J p.2 ∧
      ((partialV P)^[3] L) p =
        ((partialV D)^[3] ℓ) q*a^3 + 3*((partialV D)^[2] ℓ) q*b*a +
          partialV D ℓ q*c + iteratedDerivWithin 3 g J p.2 ∧
      partialU P L p = partialU D ℓ q ∧
      partialU P (partialV P L) p = partialU D (partialV D ℓ) q*a ∧
      partialU P ((partialV P)^[2] L) p =
        partialU D ((partialV D)^[2] ℓ) q*a^2 + partialU D (partialV D ℓ) q*b := by
  intro P L ℓ g
  have R := bn05_chart_from_diffeo hI hIn hx hsub
  have hpaper := bn05_paper_representation R hsol
  have hℓ : ContDiffOn ℝ 3 ℓ D :=
    hsol.2.2.1.log fun p hp => (hsol.2.2.2.2.2.1 p hp).ne'
  have hL : ContDiffOn ℝ 3 L P :=
    hpaper.2.2.1.log fun p hp => (hpaper.2.2.2.2.2.1 p hp).ne'
  have hg : ContDiffOn ℝ 3 g J :=
    (hx.contDiffOn.derivWithin hx.uniqueDiffOn (by norm_num)).log
      fun z hz => (hx.derivWithin_pos (by norm_num) hz).ne'
  have hid : EqOn L (fun p => ℓ (p.1,x p.2) + g p.2) P := by
    intro p hp
    exact Real.log_mul (hsol.2.2.2.2.2.1 _ hp.2).ne'
      (hx.derivWithin_pos (by norm_num) hp.1.2).ne'
  intro p hp
  obtain ⟨h1,h2,h3⟩ := bncdCH_closed_chart_jet_identities (k := 3)
    (by omega) hx hsub hcl hsol.2.1 hpaper.2.1 hℓ hL hg hid p hp
  exact ⟨hid hp,h1 (by omega),h2 (by omega),h3 (by omega),
    bncdCH_closed_chart_mixed_identities hx hsub hcl hsol.2.1 hpaper.2.1
      hℓ hL (hg.of_le (by norm_num)) hid p hp⟩

end CriticalCollapse.BnChainB
