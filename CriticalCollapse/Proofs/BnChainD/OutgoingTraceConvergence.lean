module

public import CriticalCollapse.Proofs.BnChainD.LandedTrace
public import CriticalCollapse.Proofs.Prio9.BackgroundChart
public import CriticalCollapse.Proofs.Loc4.Leibniz

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology DoubleNull Elem B0 B0x287 YClass Bnc181

private theorem compactVerticalJetLimit {a b H ε₀ : ℝ} {εn : ℕ → ℝ}
    {k : ℕ} {F : ℝ × ℝ → ℝ} (hH : 0 < H)
    (hε₀ : ε₀ ∈ Icc a b) (hmem : ∀ l, εn l ∈ Icc a b)
    (hl : Tendsto εn atTop (𝓝 ε₀))
    (hF : ContDiffOn ℝ k F (Icc a b ×ˢ Icc 0 H)) :
    ∀ j ≤ k, TendstoUniformlyOn
      (fun l => iteratedDerivWithin j (fun t => F (εn l,t)) (Icc 0 H))
      (iteratedDerivWithin j (fun t => F (ε₀,t)) (Icc 0 H)) atTop (Icc 0 H) := by
  intro j hj
  rcases lt_or_ge a b with hab | hba
  · let S := Icc a b ×ˢ Icc (0 : ℝ) H
    have hI := uniqueDiffOn_Icc hH
    have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod hI
    have hFj : ContDiffOn ℝ j F S := hF.of_le (by exact_mod_cast hj)
    let G := ((partialV S)^[j] F)
    have hG : ContinuousOn G S := by
      apply (Loc4.contDiffOn_iterate_dirD (e := (0,1)) hS j 0 _).continuousOn
      simpa using hFj
    rw [Metric.tendstoUniformlyOn_iff]
    intro ρ hρ
    obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG) ρ hρ
    filter_upwards [Metric.tendsto_nhds.mp hl δ hδ] with l hnear t ht
    rw [Prio9.bn06_null_line_jets hS hI _ (fun v hv => ⟨hε₀,hv⟩) j hFj t ht,
      Prio9.bn06_null_line_jets hS hI _ (fun v hv => ⟨hmem l,hv⟩) j hFj t ht]
    apply hclose _ ⟨hε₀,ht⟩ _ ⟨hmem l,ht⟩
    simpa [Prod.dist_eq, dist_comm] using hnear
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ρ hρ
    filter_upwards [] with l t _
    have he : εn l = ε₀ :=
      (le_antisymm ((hmem l).2.trans hba) (hmem l).1).trans
        (le_antisymm (hε₀.2.trans hba) hε₀.1).symm
    simpa [he] using hρ

/-- Graph node BNC09-06, outgoing edge convergence.
In the retained common chart, the prescribed background supplies pure
outgoing jet limits through order three for the radius and through
order two for the scalar and log lapse. The conclusion uses the ambient
within-domain derivatives of the backward solution, including the
vertex. -/
theorem bnc0906_actual_outgoing_jets_of_bn05
    {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 εFam εa εb ε₀ η κ₁ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    {chart inverse : ℝ → ℝ} {I I' : Set ℝ} {X : ℝ → ℝ}
    {Dmax Dv initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ωv rv φv : ℝ → ℝ × ℝ → ℝ} {f : ℝ → Fin 3 → ℝ × ℝ → ℝ}
    (hη : 0 < η) (hεa : 0 < εa) (hεb : εb < εFam)
    (huIn : uIn < 0) (hV0 : 0 < V0)
    (hsol : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ)
    (hInterior : ∀ p ∈ b0D uIn, 1/2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p)
    (hExterior : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) r p)
    (hchart : IsIncrDiffeoOn 4 chart inverse I I')
    (hmap : ∀ ε ∈ Icc εa εb, ∀ t ∈ Icc 0 η,
      uEps ε+t ∈ I ∧ (uEps ε,chart (uEps ε+t)) ∈ b0P n uIn V0)
    (hwidth : ∀ ε ∈ Icc εa εb, uEps ε + η ≤ X ε)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εFam,
      bnc04Domain uIn (uEps ε) (X ε) ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (uEps ε) (X ε)) (f ε 0) (f ε 1) (f ε 2) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ ξ ∈ Icc (uEps ε) (X ε), ∀ j,
        f ε j (uEps ε,ξ) = bnc05TopData n uIn V0 Ω2 r φ chart I ε ξ j) ∧
      (∀ p ∈ bnc04Domain uIn (uEps ε) (X ε) ∩ centerLine,
        f ε 1 p = 0 ∧ f ε 0 p = 1 ∧
        partialV (bnc04Domain uIn (uEps ε) (X ε)) (f ε 1) p = 1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (uEps ε) (X ε)) (f ε 0) (f ε 1) p = 0 ∧
        f ε 2 p = (1-ε)*(-b0c n*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (uEps ε) (X ε)) (f ε 1) p) ∧
      (∀ p ∈ bnc04Domain uIn (uEps ε) (X ε), p ∉ centerLine → 0 < f ε 1 p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (uEps ε) (X ε)) (f ε 1) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p))
    {εn : ℕ → ℝ} (hε₀ : ε₀ ∈ Icc εa εb) (hmem : ∀ l, εn l ∈ Icc εa εb)
    (hl : Tendsto εn atTop (𝓝 ε₀)) :
    let D := fun ε => bnc04Domain uIn (uEps ε) (X ε)
    let edge := fun ε (t : ℝ) => (uEps ε,uEps ε+t)
    let ω := fun ε p => Real.log (f ε 0 p)
    (∀ j ≤ 3, TendstoUniformlyOn
      (fun l t => ((partialV (D (εn l)))^[j] (f (εn l) 1)) (edge (εn l) t))
      (fun t => ((partialV (D ε₀))^[j] (f ε₀ 1)) (edge ε₀ t)) atTop (Icc 0 η)) ∧
    (∀ j ≤ 2, TendstoUniformlyOn
      (fun l t => ((partialV (D (εn l)))^[j] (f (εn l) 2)) (edge (εn l) t))
      (fun t => ((partialV (D ε₀))^[j] (f ε₀ 2)) (edge ε₀ t)) atTop (Icc 0 η)) ∧
    (∀ j ≤ 2, TendstoUniformlyOn
      (fun l t => ((partialV (D (εn l)))^[j] (ω (εn l))) (edge (εn l) t))
      (fun t => ((partialV (D ε₀))^[j] (ω ε₀)) (edge ε₀ t)) atTop (Icc 0 η)) := by
  intro D edge ω
  let J := Icc εa εb
  let S := J ×ˢ Icc (0 : ℝ) η
  let ξ (p : ℝ × ℝ) := uEps p.1 + p.2
  let P (p : ℝ × ℝ) := (uEps p.1,chart (ξ p))
  let Dbg := b0P n uIn V0
  have hε (p : ℝ × ℝ) (hp : p ∈ S) : p.1 ≠ 0 := (hεa.trans_le hp.1.1).ne'
  have hu : ContDiffOn ℝ 4 (fun p : ℝ × ℝ => uEps p.1) S := by
    unfold uEps
    exact ((contDiffOn_const.rpow
      ((contDiffOn_const.div contDiffOn_fst hε).neg) (fun _ _ => by norm_num))).neg
  have hξ : ContDiffOn ℝ 4 ξ S := hu.add contDiffOn_snd
  have hI : MapsTo ξ S I := fun p hp => (hmap p.1 hp.1 p.2 hp.2).1
  have hP : ContDiffOn ℝ 4 P S := hu.prodMk (hchart.contDiffOn.comp hξ hI)
  have hPD : MapsTo P S Dbg := fun p hp => (hmap p.1 hp.1 p.2 hp.2).2
  have hPD3 : ContDiffOn ℝ 3 P S := hP.of_le (by norm_num)
  have hr : ContDiffOn ℝ 4 (fun p => r (P p)) S := hsol.2.2.2.1.comp hP hPD
  have hφ : ContDiffOn ℝ 3 (fun p => (1-p.1)*φ (P p)) S :=
    (contDiffOn_const.sub contDiffOn_fst).mul (hsol.2.2.2.2.1.comp hPD3 hPD)
  obtain ⟨_,hDer,_⟩ := Prio9.bn06_backgroundChart hn huIn hV0 hsol
  have hSlope (p : ℝ × ℝ) (hp : p ∈ Dbg) : 0 < partialV Dbg r p := by
    by_cases hv : p.2 < 0
    · have hi : p ∈ toUV n '' b0D uIn := by
        rw [toUV_image_b0D (show 1 ≤ n by omega)]
        exact ⟨hp.1,hp.2.1,hp.2.2.1,hv⟩
      obtain ⟨q,hq,rfl⟩ := hi
      have hJac := (CovRootA.centreChartJacobian hn hq.2.2).1
      have hpos := (by norm_num : (0 : ℝ) < 1/2).trans_le (hInterior q hq)
      rw [hDer q hq] at hpos
      exact (div_pos_iff_of_pos_right hJac).mp hpos
    · have he : p ∈ regionExt uIn V0 := ⟨hp.1,hp.2.1,le_of_not_gt hv,hp.2.2.2⟩
      have hsub : regionExt uIn V0 ⊆ Dbg := fun q hq =>
        ⟨hq.1,hq.2.1,(b0Vchart_neg (n := n) hq.2.1).le.trans hq.2.2.1,hq.2.2.2⟩
      rw [← Model2.partialV_subset hsub (CovRootA.uniqueDiffOn_regionExt hV0) he
        (hsol.2.2.2.1.differentiableOn (by norm_num) p hp)]
      exact hExterior p he
  have hV : ContDiffOn ℝ 3 (partialV Dbg r) Dbg :=
    Calc.contDiffOn_partialV hsol.2.1 hsol.2.2.2.1
  have hV3 := hV.comp hPD3 hPD
  have hΩ : ContDiffOn ℝ 3 (fun p => Ω2 (P p)) S := hsol.2.2.1.comp hPD3 hPD
  have hVpos (p : ℝ × ℝ) (hp : p ∈ S) : 0 < partialV Dbg r (P p) :=
    hSlope _ (hPD hp)
  have hquot := hΩ.div hV3 (fun p hp => (hVpos p hp).ne')
  have hpow := hquot.rpow
    (show ContDiffOn ℝ 3 (fun p : ℝ × ℝ => (1-p.1)^2) S by fun_prop)
    (fun p hp => (div_pos (hsol.2.2.2.2.2.1 _ (hPD hp)) (hVpos p hp)).ne')
  have hscale : ContDiffOn ℝ 3 (fun p : ℝ × ℝ => (2 : ℝ)^(p.1*(2-p.1))) S :=
    contDiffOn_const.rpow (by fun_prop) (fun _ _ => by norm_num)
  have hjac : ContDiffOn ℝ 3 (fun p => derivWithin chart I (ξ p)) S :=
    hchart.contDiffOn_derivWithin.comp (hξ.of_le (by norm_num)) hI
  have hlog : ContDiffOn ℝ 3 (fun p : ℝ × ℝ =>
      Real.log (bnc05TopData n uIn V0 Ω2 r φ chart I p.1 (ξ p) 0)) S := by
    apply ((hscale.mul hpow).mul hV3 |>.mul hjac).log
    intro p hp
    exact (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (div_pos (hsol.2.2.2.2.2.1 _ (hPD hp)) (hVpos p hp)) _))
      (hVpos p hp)) (hchart.derivWithin_pos (by norm_num) (hI hp))).ne'
  obtain ⟨_,_,hFamily⟩ := hBn05
  have he (ε : ℝ) (hε : ε ∈ J) : ε ∈ Ioo 0 εFam :=
    ⟨hεa.trans_le hε.1,hε.2.trans_lt hεb⟩
  have hlocal (ε : ℝ) (hε : ε ∈ J) :
      IsDoubleNullSolution 3 Λ (D ε) (f ε 0) (f ε 1) (f ε 2) :=
    (hFamily ε (he ε hε)).2.1
  have hEdge (ε : ℝ) (hε : ε ∈ J) : MapsTo (edge ε) (Icc 0 η) (D ε) := fun t ht =>
    ⟨(hmap ε hε t ht).2.1,le_rfl,le_add_of_nonneg_right ht.1,
      by linarith [ht.2,hwidth ε hε]⟩
  have htrace (ε : ℝ) (hε : ε ∈ J) (i : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 η) :=
    (hFamily ε (he ε hε)).2.2.2.1 _ ⟨(hEdge ε hε ht).2.2.1,(hEdge ε hε ht).2.2.2⟩ i
  have lift {k : ℕ} {F : ℝ → ℝ × ℝ → ℝ} {G : ℝ × ℝ → ℝ}
      (hF : ∀ ε ∈ J, ContDiffOn ℝ k (F ε) (D ε)) (hG : ContDiffOn ℝ k G S)
      (hEq : ∀ ε ∈ J, EqOn (fun t => G (ε,t)) (fun t => F ε (edge ε t)) (Icc 0 η)) :
      ∀ j ≤ k, TendstoUniformlyOn
        (fun l t => ((partialV (D (εn l)))^[j] (F (εn l))) (edge (εn l) t))
        (fun t => ((partialV (D ε₀))^[j] (F ε₀)) (edge ε₀ t)) atTop (Icc 0 η) := by
    intro j hj
    have hJet (ε : ℝ) (hε : ε ∈ J) (t : ℝ) (ht : t ∈ Icc 0 η) :
        iteratedDerivWithin j (fun y => G (ε,y)) (Icc 0 η) t =
          ((partialV (D ε))^[j] (F ε)) (edge ε t) :=
      (iteratedDerivWithin_congr (hEq ε hε) ht).trans
        (Bnc293.bnc09RpLoc_trace_v (hlocal ε hε).2.1 hη (hEdge ε hε) j
          ((hF ε hε).of_le (by exact_mod_cast hj)) t ht)
    exact ((compactVerticalJetLimit hη hε₀ hmem hl hG j hj).congr
      (Eventually.of_forall fun l t ht => hJet _ (hmem l) t ht)).congr_right
      (fun t ht => hJet _ hε₀ t ht)
  exact ⟨fun j hj => lift (fun ε hε => (hlocal ε hε).2.2.2.1) hr
      (fun ε hε t ht => (htrace ε hε 1 t ht).symm) j (hj.trans (by decide)),
    fun j hj => lift (fun ε hε => (hlocal ε hε).2.2.2.2.1) hφ
      (fun ε hε t ht => (htrace ε hε 2 t ht).symm) j (hj.trans (by decide)),
    fun j hj => lift (fun ε hε => (hlocal ε hε).2.2.1.log
        (fun p hp => ((hlocal ε hε).2.2.2.2.2.1 p hp).ne')) hlog
      (fun ε hε t ht => congrArg Real.log (htrace ε hε 0 t ht).symm) j (hj.trans (by decide))⟩

end CriticalCollapse.BnChainD
