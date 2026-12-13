module

public import CriticalCollapse.Proofs.BnChainB.PositiveOrderCharts
public import CriticalCollapse.Proofs.BnChainB.ActualFirstStripTransition
public import CriticalCollapse.Proofs.BnChainB.CommonLateOutgoingChart
public import CriticalCollapse.Proofs.BnChainB.EarlyWeightDomains

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function DoubleNull
open scoped ContDiff

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5). The pure and mixed estimates
hold throughout a closed chart side, including points whose vertical
slice degenerates at a corner. All partials use the full corresponding
side as their derivative domain. -/
theorem bncdCH_on_whole_paper_piece (K M : ℝ) (hK : 1 ≤ K) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (Λ : ℝ) (I J J' : Set ℝ) (x xi : ℝ → ℝ)
      (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      I.OrdConnected → I.Nontrivial → IsIncrDiffeoOn 4 x xi J J' →
      D ⊆ I ×ˢ J' → IsDoubleNullSolution 3 Λ D Ω r φ →
      D ⊆ closure (interior D) →
      let P := paperChartDomain I J x D
      let O := fun p => Real.log (paperChartLapse J x Ω p)
      let ell := fun p => Real.log (Ω p)
      (∀ z ∈ J, K⁻¹ ≤ derivWithin x J z) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ z ∈ J, |iteratedDerivWithin j x J z| ≤ K) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ p ∈ D,
        |((partialV D)^[j] r) p| + |((partialV D)^[j] φ) p| +
        |((partialV D)^[j] ell) p| ≤ M) →
      (∀ j : ℕ, j ≤ 2 → ∀ p ∈ D,
        |partialU D ((partialV D)^[j] r) p| +
        |partialU D ((partialV D)^[j] φ) p| +
        |partialU D ((partialV D)^[j] ell) p| ≤ M) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ p ∈ P,
        |((partialV P)^[j] (paperChartField x r)) p| +
        |((partialV P)^[j] (paperChartField x φ)) p| +
        |((partialV P)^[j] O) p| ≤ C) ∧
      ∀ j : ℕ, j ≤ 2 → ∀ p ∈ P,
        |partialU P ((partialV P)^[j] (paperChartField x r)) p| +
        |partialU P ((partialV P)^[j] (paperChartField x φ)) p| +
        |partialU P ((partialV P)^[j] O) p| ≤ C := by
  obtain ⟨C,hC,transfer⟩ := bncdCH_paper_pure_mixed K M hK hM
  refine ⟨C,hC,?_⟩
  intro Λ I J J' x xi D Ω r φ hI hIn hx hsub hsol hcl P O ell hlo hjet hSrc hSrcMixed
  have R := bn05_chart_from_diffeo hI hIn hx hsub
  have hpaper := bn05_paper_representation R hsol
  have hPcl : P ⊆ closure (interior P) := bncdCH_paper_closure_interior hx hsub hcl
  have hO : ContDiffOn ℝ 3 O P :=
    hpaper.2.2.1.log (fun p hp => (hpaper.2.2.2.2.2.1 p hp).ne')
  have hr : ContDiffOn ℝ 3 (paperChartField x r) P := hpaper.2.2.2.1.of_le (by norm_num)
  have hφ : ContDiffOn ℝ 3 (paperChartField x φ) P := hpaper.2.2.2.2.1
  have hSlice (p : ℝ × ℝ) (hp : p ∈ interior P) :
      ∃ a b : ℝ, p.2 ∈ Ioo a b ∧ ∀ z ∈ Icc a b, (p.1,z) ∈ P := by
    have hOpen : IsOpen ((fun z : ℝ => (p.1,z)) ⁻¹' interior P) :=
      isOpen_interior.preimage (continuous_const.prodMk continuous_id)
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hp)
    refine ⟨p.2-δ/2,p.2+δ/2,⟨by linarith,by linarith⟩,?_⟩
    intro z hz
    apply interior_subset (hball (Metric.mem_ball.mpr ?_))
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hInterior (p : ℝ × ℝ) (hp : p ∈ interior P) :
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |((partialV P)^[j] (paperChartField x r)) p| +
        |((partialV P)^[j] (paperChartField x φ)) p| +
        |((partialV P)^[j] O) p| ≤ C) ∧
      ∀ j : ℕ, j ≤ 2 →
        |partialU P ((partialV P)^[j] (paperChartField x r)) p| +
        |partialU P ((partialV P)^[j] (paperChartField x φ)) p| +
        |partialU P ((partialV P)^[j] O) p| ≤ C := by
    obtain ⟨a,b,hpab,hline⟩ := hSlice p hp
    have hab := hpab.1.trans hpab.2
    have hsJ : Icc a b ⊆ J := fun z hz => (R.sub (hline z hz)).2
    have ha := hsJ (left_mem_Icc.mpr hab.le)
    have hb := hsJ (right_mem_Icc.mpr hab.le)
    have hxab := hx.strictMonoOn ha hb hab
    have hmap : MapsTo x (Icc a b) (Icc (x a) (x b)) := by
      intro z hz
      exact ⟨hx.strictMonoOn.monotoneOn ha (hsJ hz) hz.1,
        hx.strictMonoOn.monotoneOn (hsJ hz) hb hz.2⟩
    have hlineSrc : ∀ y ∈ Icc (x a) (x b), (p.1,y) ∈ D := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ :=
        intermediate_value_Icc hab.le (hx.contDiffOn.continuousOn.mono hsJ) hy
      exact (hline z hz).2
    have h := transfer Λ I J J' x xi D Ω r φ hI hIn hx hsub hsol hcl hlo hjet
      (Icc a b) (Icc (x a) (x b)) p.1
      (uniqueDiffOn_Icc hab) (uniqueDiffOn_Icc hxab) hline hlineSrc hmap
      (fun j hj hj3 y hy => hSrc j hj hj3 _ (hlineSrc y hy))
      (fun j hj y hy => hSrcMixed j hj _ (hlineSrc y hy))
    exact ⟨fun j hj hj3 => h.1 j hj hj3 p.2 ⟨hpab.1.le,hpab.2.le⟩,
      fun j hj => h.2 j hj p.2 ⟨hpab.1.le,hpab.2.le⟩⟩
  have hPureCont (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 3 f P) (j : ℕ) (hj : j ≤ 3) :
      ContinuousOn ((partialV P)^[j] f) P :=
    (Calc.contDiffOn_iterate_partialV hpaper.2.1 j 0
      (hf.of_le (by exact_mod_cast (show 0+j ≤ 3 by omega)))).continuousOn
  have hMixedCont (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 3 f P) (j : ℕ) (hj : j ≤ 2) :
      ContinuousOn (partialU P ((partialV P)^[j] f)) P :=
    (Calc.contDiffOn_partialU hpaper.2.1 (n := 0)
      (Calc.contDiffOn_iterate_partialV hpaper.2.1 j 1
        (hf.of_le (by exact_mod_cast (show 1+j ≤ 3 by omega))))).continuousOn
  constructor
  · intro j hj hj3 p hp
    have hCont := (((hPureCont _ hr j hj3).abs.add (hPureCont _ hφ j hj3).abs).add
      (hPureCont _ hO j hj3).abs) p hp
    exact ContinuousWithinAt.closure_le (hPcl hp) (hCont.mono interior_subset)
      continuousWithinAt_const (fun q hq => (hInterior q hq).1 j hj hj3)
  · intro j hj p hp
    have hCont := (((hMixedCont _ hr j hj).abs.add (hMixedCont _ hφ j hj).abs).add
      (hMixedCont _ hO j hj).abs) p hp
    exact ContinuousWithinAt.closure_le (hPcl hp) (hCont.mono interior_subset)
      continuousWithinAt_const (fun q hq => (hInterior q hq).2 j hj)

open Set Function B0 B0x287 Elem NCData RrChainB RrChainC Rrx294 DoubleNull BnChainA

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5, P₃ and P₄). One compact-parameter
constant transfers pure and mixed jets on both entire closed sides of the
renormalized first-strip chart, using the one-sided logarithmic Jacobian. -/
theorem bncdCH_first_strip_on_whole_pieces
    {n : ℕ} {Λ M : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) (hM : 0 ≤ M) :
    ∃ U > 0, ∀ {uIn V0 : ℝ}, uIn < 0 → |uIn| ≤ U → 0 < V0 →
    ∀ (Ω2 r φ : ℝ × ℝ → ℝ),
    ∀ (_hB0SOL :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2),
    ∀ {vStar : ℝ}, vStar < 0 → ∀ {E : Set ℝ}, IsCompact E → E ⊆ Ioc (0 : ℝ) (1/16) →
    (∀ ε ∈ E, ε < eps1 uIn) →
    let c := b0c n
    let l := fun ε => firstStripPowerV c ε (uEps ε)
    let b := fun ε => firstStripPowerV c ε (epsilonSeam c Λ ε)
    let Hhat := fun ε V => ε*(2-ε)*Real.log
      (2*partialV (b0D uIn) (fun p => r (toUV n p)) (uEps ε,outgoingPowerInverse (firstStripIndex c ε) V))
    let H := fun ε V => if l ε < V then Hhat ε V else Hhat ε (l ε)
    let F := fun ε => renormalizedV (H ε) (b ε)
    let χ := bnc01CommonCoordinate n vStar ∘ b0Vchart n
    ∃ B > uIn, B < 0 ∧ ∃ C > 0,
      ∀ ε ∈ E, ∀ a b : ℝ, a < b →
        (a = uIn ∧ b = uEps ε) ∨ (a = uEps ε ∧ b = epsilonSeam c Λ ε) →
        let J := Icc (χ a) (χ b)
        let J' := Icc (F ε (firstStripPowerV c ε a)) (F ε (firstStripPowerV c ε b))
        let χi := invFunOn χ (Icc uIn B)
        let x := F ε ∘ ((fun v : ℝ => -(-v)^(1-(cEps c ε)^2)) ∘ χi)
        ∀ (I : Set ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        I.OrdConnected → I.Nontrivial → D ⊆ I ×ˢ J' → IsDoubleNullSolution 3 Λ D Ω r φ →
        D ⊆ closure (interior D) →
        let P := paperChartDomain I J x D
        let O := fun p => Real.log (paperChartLapse J x Ω p)
        let ell := fun p => Real.log (Ω p)
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ p ∈ D,
          |((partialV D)^[j] r) p| + |((partialV D)^[j] φ) p| +
          |((partialV D)^[j] ell) p| ≤ M) →
        (∀ j : ℕ, j ≤ 2 → ∀ p ∈ D,
          |partialU D ((partialV D)^[j] r) p| +
          |partialU D ((partialV D)^[j] φ) p| +
          |partialU D ((partialV D)^[j] ell) p| ≤ M) →
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ p ∈ P,
          |((partialV P)^[j] (paperChartField x r)) p| +
          |((partialV P)^[j] (paperChartField x φ)) p| +
          |((partialV P)^[j] O) p| ≤ C) ∧
        ∀ j : ℕ, j ≤ 2 → ∀ p ∈ P,
          |partialU P ((partialV P)^[j] (paperChartField x r)) p| +
          |partialU P ((partialV P)^[j] (paperChartField x φ)) p| +
          |partialU P ((partialV P)^[j] O) p| ≤ C := by
  obtain ⟨U,hU,transition⟩ := bncdCH_actual_first_strip_transition hn hΛ
  refine ⟨U,hU,?_⟩
  intro uIn V0 hu huU hV0 Ωbg rbg φbg hBG vStar hStar E hE he hCut c l b Hhat H F χ
  obtain ⟨B,hB,hBneg,K,hK,_,_,charts⟩ :=
    transition hu huU hV0 Ωbg rbg φbg hBG hStar hE he hCut
  obtain ⟨C,hC,transfer⟩ := bncdCH_on_whole_paper_piece K M hK hM
  refine ⟨B,hB,hBneg,C,hC,?_⟩
  intro ε hε a b' hab hSide J J' χi x I D Ω r φ hI hIn hSub hsol hClosure
  obtain ⟨_,hChart,hJets,hLower,_,_⟩ := charts ε hε a b' hab hSide
  exact transfer Λ I J J' x _ D Ω r φ hI hIn hChart hSub hsol hClosure hLower
    (fun j hj hj4 => (hJets j hj hj4).1)

open Set Function B0 B0x287 Elem DoubleNull BnChainA

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5, P₅ and P₆). Transfer the pure
and mixed jets on the whole closed second-strip and exterior pieces,
including the logarithmic Jacobian and boundary points. -/
theorem bncdCH_late_chart_on_whole_pieces {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 κ : ℝ} (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hB0Sol : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2)
    (hB0Extpos : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2))
    (huIn1 : -1 < uIn) {vStar M : ℝ} (hvStar : vStar < 0)
    {E : Set ℝ} (hE : IsCompact E) (hPos : E ⊆ Ioi 0)
    (hTime : ∀ ε ∈ E, uEps ε ∈ Ico uIn 0) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ ε ∈ E,
      let a := b0VGamma n (uEps ε)
      let B := Icc a V0
      let H := bnc01CommonCoordinate n vStar
      let J := Icc (H a) (H V0)
      let F := fun V => ∫ t in (0:ℝ)..V,
        (2*|uEps ε|^(b0c n^2)/
          (Ω (uEps ε,t)/partialV (b0P n uIn V0) r (uEps ε,t)))^(ε*(2-ε))
      let J' := Icc (F a) (F V0)
      let x := F ∘ invFunOn H B
      ∀ (I : Set ℝ) (D : Set (ℝ × ℝ)) (Ω' r' φ' : ℝ × ℝ → ℝ),
      I.OrdConnected → I.Nontrivial → D ⊆ I ×ˢ J' → IsDoubleNullSolution 3 Λ D Ω' r' φ' →
      D ⊆ closure (interior D) →
      let P := paperChartDomain I J x D
      let O := fun p => Real.log (paperChartLapse J x Ω' p)
      let ell := fun p => Real.log (Ω' p)
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ p ∈ D,
        |((partialV D)^[j] r') p| + |((partialV D)^[j] φ') p| +
        |((partialV D)^[j] ell) p| ≤ M) →
      (∀ j : ℕ, j ≤ 2 → ∀ p ∈ D,
        |partialU D ((partialV D)^[j] r') p| +
        |partialU D ((partialV D)^[j] φ') p| +
        |partialU D ((partialV D)^[j] ell) p| ≤ M) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ p ∈ P,
        |((partialV P)^[j] (paperChartField x r')) p| +
        |((partialV P)^[j] (paperChartField x φ')) p| +
        |((partialV P)^[j] O) p| ≤ C) ∧
      ∀ j : ℕ, j ≤ 2 → ∀ p ∈ P,
        |partialU P ((partialV P)^[j] (paperChartField x r')) p| +
        |partialU P ((partialV P)^[j] (paperChartField x φ')) p| +
        |partialU P ((partialV P)^[j] O) p| ≤ C := by
  rcases E.eq_empty_or_nonempty with hEmpty | hNonempty
  · exact ⟨1,zero_lt_one,by simp [hEmpty]⟩
  obtain ⟨εa,ha,hMin⟩ := hE.exists_isLeast hNonempty
  obtain ⟨εb,hb,hMax⟩ := hE.exists_isGreatest hNonempty
  have haPos : 0 < εa := hPos ha
  have hIccTime (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ∈ Ico uIn 0 := by
    have hεPos := haPos.trans_le hε.1
    exact ⟨(hTime εb hb).1.trans
      (bn01_strictAntiOn.antitoneOn hεPos (hPos hb) hε.2),uEps_neg hεPos⟩
  obtain ⟨K,hK,_,_,charts⟩ := bncdCH_compact_common_to_late_chart hn hΛ huIn hV0
    hB0Sol hB0Extpos huIn1 haPos hvStar hIccTime
  obtain ⟨C,hC,transfer⟩ := bncdCH_on_whole_paper_piece K M hK hM
  refine ⟨C,hC,?_⟩
  intro ε hε a B H J F J' x I D Ω' r' φ' hI hIn hSub hsol hClosure
  obtain ⟨hChart,_,_,hLower,hJets,_,_⟩ := charts ε ⟨hMin hε,hMax hε⟩
  exact transfer Λ I J J' x _ D Ω' r' φ' hI hIn hChart hSub hsol hClosure hLower
    (fun j hj hj4 => (hJets j hj hj4).1)

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5, P₁ and P₂). The compact
negative band controls the inverse common coordinate on both entire
closed Region-I pieces, including their vertices. -/
theorem bncdCH_regionI_on_whole_pieces {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn vStar εa εb M : ℝ} (hΛ : Λ < 0) (huIn : uIn < 0)
    (hStar : vStar < 0) (hεa : 0 < εa) (hεb : εb ≤ 1/16) (hM : 0 ≤ M) :
    let χ := bnc01CommonCoordinate n vStar ∘ b0Vchart n
    ∃ B > uIn, B < 0 ∧ ∃ C > 0,
    let J := Icc (χ uIn) (χ B)
    let x := invFunOn χ (Icc uIn B)
    ∀ ε ∈ Icc εa εb, ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
    D ⊆ regionIEps uIn (uEps ε) (b0c n) Λ ε → IsDoubleNullSolution 3 Λ D Ω r φ →
    D ⊆ closure (interior D) →
    let P := paperChartDomain univ J x D
    let O := fun p => Real.log (paperChartLapse J x Ω p)
    let ell := fun p => Real.log (Ω p)
    (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ p ∈ D,
      |((partialV D)^[j] r) p| + |((partialV D)^[j] φ) p| +
      |((partialV D)^[j] ell) p| ≤ M) →
    (∀ j : ℕ, j ≤ 2 → ∀ p ∈ D,
      |partialU D ((partialV D)^[j] r) p| +
      |partialU D ((partialV D)^[j] φ) p| +
      |partialU D ((partialV D)^[j] ell) p| ≤ M) →
    (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ p ∈ P,
      |((partialV P)^[j] (paperChartField x r)) p| +
      |((partialV P)^[j] (paperChartField x φ)) p| +
      |((partialV P)^[j] O) p| ≤ C) ∧
    ∀ j : ℕ, j ≤ 2 → ∀ p ∈ P,
      |partialU P ((partialV P)^[j] (paperChartField x r)) p| +
      |partialU P ((partialV P)^[j] (paperChartField x φ)) p| +
      |partialU P ((partialV P)^[j] O) p| ≤ C := by
  intro χ
  have hc : b0c n ≠ 0 := by
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hs := b0c_sq_eq n hn
    intro hz
    rw [hz] at hs
    have hnum : 0 < 2*(n : ℝ)-1 := by linarith
    have hden : 0 < 2*(n : ℝ) := by linarith
    exact (div_pos hnum hden).ne' (by simpa using hs.symm)
  have he1 : εb < 1 := hεb.trans_lt (by norm_num)
  obtain ⟨d,hd,hBand⟩ := bncdW_early_coordinate_bands
    (n := n) (uIn := uIn) hΛ hc hεa he1
  let B := max (-d) (uIn/2)
  have huB : uIn < B := (show uIn < uIn/2 by linarith).trans_le (le_max_right _ _)
  have hB : B < 0 := max_lt (neg_lt_zero.mpr hd) (by linarith)
  let J := Icc (χ uIn) (χ B)
  let x := invFunOn χ (Icc uIn B)
  have hband : Icc uIn B ⊆ Iio (0 : ℝ) := fun _ hv => hv.2.trans_lt hB
  obtain ⟨hPower,hPowerPos⟩ := bnc01_power_chart (by omega : 1 ≤ n)
  obtain ⟨hCommon,_,hCommonPos⟩ := bnc01_common_smooth (by omega : 1 ≤ n) hStar
  have hχ : ContDiffOn ℝ 4 χ (Icc uIn B) :=
    (hCommon.of_le (by simp)).contDiffOn.comp ((hPower.of_le (by simp)).mono hband)
      (fun _ _ => mem_univ _)
  have hχPos (v : ℝ) (hv : v ∈ Icc uIn B) : 0 < derivWithin χ (Icc uIn B) v := by
    have hP : DifferentiableAt ℝ (B0.b0Vchart n) v :=
      ((hPower.differentiableOn (by simp)) v (hband hv)).differentiableAt
        (isOpen_Iio.mem_nhds (hband hv))
    have hG : DifferentiableAt ℝ (bnc01CommonCoordinate n vStar) (B0.b0Vchart n v) :=
      hCommon.differentiable (by simp) _
    rw [(hG.hasDerivAt.comp v hP.hasDerivAt).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc huB v hv)]
    exact mul_pos (hCommonPos _) (hPowerPos v (hband hv))
  obtain ⟨hChart,Bjet,_hBjet,hJet⟩ := bnc01_compact_diffeomorphism huB hχ hχPos
  let K := max 1 Bjet
  have hK : 1 ≤ K := le_max_left _ _
  have hLow (z : ℝ) (hz : z ∈ J) : K⁻¹ ≤ derivWithin x J z := by
    have hmem : x z ∈ Icc uIn B := hChart.mapsTo_inv hz
    have hpos := hχPos (x z) hmem
    have hupper := ((hJet 1 (by norm_num)).1 (x z) hmem).trans (le_max_right 1 Bjet)
    rw [iteratedDerivWithin_one,abs_of_pos hpos] at hupper
    rw [hChart.derivWithin_inv_eq (by norm_num) hz]
    exact (inv_le_inv₀ (zero_lt_one.trans_le hK) hpos).2 hupper
  obtain ⟨C,hC,transfer⟩ := bncdCH_on_whole_paper_piece K M hK hM
  refine ⟨B,huB,hB,C,hC,?_⟩
  change ∀ ε ∈ Icc εa εb, _
  intro ε he D Ω r φ hD hSol hClosure
  have hSub : D ⊆ (univ : Set ℝ) ×ˢ Icc uIn B := by
    intro p hp
    have h := hD hp
    have hce : cEps (b0c n) ε ≠ 0 :=
      mul_ne_zero (sub_pos.mpr (he.2.trans_lt he1)).ne' hc
    have hv : p.2 < 0 := h.2.2.2.trans_lt
      (vCurveEps_neg _ _ _ _ hΛ hce (h.2.1.trans_lt (uEps_neg (hεa.trans_le he.1))))
    have hlo := ((hBand ε he).1 p h).2.1.1
    rw [abs_of_neg hv] at hlo
    have hupper : p.2 ≤ -d := by linarith only [hlo]
    exact ⟨mem_univ _, h.1.trans h.2.2.1, hupper.trans (le_max_left _ _)⟩
  exact transfer Λ univ J (Icc uIn B) x χ D Ω r φ ordConnected_univ nontrivial_univ
    hChart.symm hSub hSol hClosure hLow
    (fun j _ hj z hz => ((hJet j hj).2 z hz).trans (le_max_right _ _))

end CriticalCollapse.BnChainB
