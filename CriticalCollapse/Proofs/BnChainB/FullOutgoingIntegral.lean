module

public import CriticalCollapse.Proofs.BnChainA.CoordinateInverse
public import CriticalCollapse.Proofs.BnChainA.JacobianChart
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.P66ExtB.IntegralCoordinate
public import CriticalCollapse.Proofs.Prio9.NullJets
public import CriticalCollapse.Proofs.BnChainA.InverseFourth

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function B0 B0x287 Elem BnChainA DoubleNull

private theorem outgoing_background_slope {n : ℕ} (hn : 4 ≤ n)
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
    (p : ℝ × ℝ) (hp : p ∈ b0P n uIn V0) :
    0 < partialV (b0P n uIn V0) r p := by
  by_cases hneg : p.2 < 0
  · have hImage : p ∈ toUV n '' b0D uIn := by
      rw [toUV_image_b0D (show 1 ≤ n by omega)]
      exact ⟨hp.1,hp.2.1,hp.2.2.1,hneg⟩
    obtain ⟨q,hq,rfl⟩ := hImage
    have hMono := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hB0Sol
    have hChart := (B0ChainB.paperChart_solutionAndPartialV hn huIn hV0 hB0Sol.1).2
    have hPos := (show (0:ℝ) < 1/2 by norm_num).trans_le (hMono q hq).2.1
    rw [hChart q hq] at hPos
    exact (div_pos_iff_of_pos_right (CovRootA.centreChartJacobian hn hq.2.2).1).mp hPos
  · have he : p ∈ regionExt uIn V0 := ⟨hp.1,hp.2.1,le_of_not_gt hneg,hp.2.2.2⟩
    have hsub : regionExt uIn V0 ⊆ b0P n uIn V0 := fun q hq =>
      ⟨hq.1,hq.2.1,(b0Vchart_neg hq.2.1).le.trans hq.2.2.1,hq.2.2.2⟩
    rw [← Model2.partialV_subset hsub (CovRootA.uniqueDiffOn_regionExt hV0) he
      (hB0Sol.1.2.2.2.1.differentiableOn (by norm_num) p hp)]
    exact (hB0Extpos p he).2.trans_le (hB0Extpos p he).1

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5; manuscript L.2686–2688, L.2779).
The integral defining the outgoing chart is C4 and has a C4 inverse on
the full background ray at (u_ε). Its physical-domain definition covers
the negative strip and agrees with the landed exterior integral on
[V = 0, V₀]. The proof uses background monotonicity on all of the negative
paper triangle, so the lower endpoint may precede the Region-II seam. -/
theorem bncdCH_full_outgoing_integral {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 κ ε : ℝ} (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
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
    (hε : uEps ε ∈ Ico uIn 0) :
    let a := b0VGamma n (uEps ε)
    let I := Icc a V0
    let g := fun V =>
      (2*|uEps ε|^(b0c n^2)/
        (Ω (uEps ε,V)/partialV (b0P n uIn V0) r (uEps ε,V)))^(ε*(2-ε))
    let F := fun V => ∫ t in (0:ℝ)..V, g t
    let J := Icc (F a) (F V0)
    let G := invFunOn F I
    IsIncrDiffeoOn 4 F G I J ∧
    (∀ V ∈ I, derivWithin F I V = g V) ∧
    EqOn F (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0) ∧
    ∃ K > 0, ∀ j : ℕ, j ≤ 4 →
      (∀ V ∈ I, |iteratedDerivWithin j F I V| ≤ K) ∧
      ∀ w ∈ J, |iteratedDerivWithin j G J w| ≤ K := by
  intro a I g F J G
  have ha : a < 0 := b0Vchart_neg hε.2
  have hTrace : MapsTo (fun V : ℝ => (uEps ε,V)) I (b0P n uIn V0) :=
    fun _ hV => ⟨hε.1,hε.2,hV.1,hV.2⟩
  have hExtSub : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hExtSlope (V : ℝ) (hV : V ∈ Icc 0 V0) :
      partialV (regionExt uIn V0) r (uEps ε,V) =
        partialV (b0P n uIn V0) r (uEps ε,V) := by
    have hp : (uEps ε,V) ∈ regionExt uIn V0 := ⟨hε.1,hε.2,hV⟩
    exact Model2.partialV_subset hExtSub (CovRootA.uniqueDiffOn_regionExt hV0) hp
      (hB0Sol.1.2.2.2.1.differentiableOn (by norm_num) _ (hExtSub hp))
  have hSlope (V : ℝ) (hV : V ∈ I) :
      0 < partialV (b0P n uIn V0) r (uEps ε,V) :=
    outgoing_background_slope hn hΛ huIn hV0 hB0Sol hB0Extpos _ (hTrace hV)
  have hD := CovRootA.uniqueDiffOn_b0P (uIn := uIn) hn hV0
  have hΩc : ContDiffOn ℝ 3 (fun V => Ω (uEps ε,V)) I :=
    hB0Sol.1.2.2.1.comp (by fun_prop) hTrace
  have hrc : ContDiffOn ℝ 3
      (fun V => partialV (b0P n uIn V0) r (uEps ε,V)) I :=
    (Calc.contDiffOn_partialV hD hB0Sol.1.2.2.2.1).comp (by fun_prop) hTrace
  have hγc := hΩc.div hrc (fun V hV => (hSlope V hV).ne')
  have hγp (V : ℝ) (hV : V ∈ I) :
      0 < Ω (uEps ε,V) / partialV (b0P n uIn V0) r (uEps ε,V) :=
    div_pos (hB0Sol.1.2.2.2.2.2.1 _ (hTrace hV)) (hSlope V hV)
  have hbase (V : ℝ) (hV : V ∈ I) :
      0 < 2*|uEps ε|^(b0c n^2)/
        (Ω (uEps ε,V)/partialV (b0P n uIn V0) r (uEps ε,V)) :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr hε.2.ne) _))
      (hγp V hV)
  have hg : ContDiffOn ℝ 3 g I :=
    (contDiffOn_const.div hγc (fun V hV => (hγp V hV).ne')).rpow_const_of_ne
      (fun V hV => (hbase V hV).ne')
  have hp (V : ℝ) (hV : V ∈ I) : 0 < g V := Real.rpow_pos_of_pos (hbase V hV) _
  obtain ⟨_,_,_,hF,_,_,_,_,hd,_⟩ := P66ExtB.integralCoordinate_chart ha.le hV0 hg hp
  obtain ⟨hDiff,K,hK,hJets⟩ := bnc01_compact_diffeomorphism (ha.trans hV0) hF
    (fun V hV => hd V hV ▸ hp V hV)
  refine ⟨hDiff,hd,?_,K,hK,hJets⟩
  intro V hV
  change (∫ t in (0:ℝ)..V, g t) = ∫ t in (0:ℝ)..V, bnTildeJacobian n uIn V0 Ω r ε t
  apply intervalIntegral.integral_congr
  intro t ht
  have hI : t ∈ Icc 0 V0 := uIcc_subset_Icc ⟨le_rfl,hV0.le⟩ hV ht
  simp only [g,bnTildeJacobian,hExtSlope t hI]

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5; manuscript L.2686–2688).
One bound controls the literal integral's Jacobian, its reciprocal, and
the first three within-ray derivatives of both the Jacobian and its
logarithm. The compact set contains the full rays, including the negative
strip and zero. The constant precedes the choice of ε and ray point. -/
theorem bncdCH_compact_outgoing_jacobian {n : ℕ} (hn : 4 ≤ n)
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
    (huIn1 : -1 < uIn) {εa εb : ℝ} (ha : 0 < εa)
    (hTime : ∀ ε ∈ Icc εa εb, uEps ε ∈ Ico uIn 0) :
    ∃ K ≥ (1:ℝ), ∀ ε ∈ Icc εa εb,
      let I := Icc (b0VGamma n (uEps ε)) V0
      let g := fun V =>
        (2*|uEps ε|^(b0c n^2)/
          (Ω (uEps ε,V)/partialV (b0P n uIn V0) r (uEps ε,V)))^(ε*(2-ε))
      (∀ V ∈ I, K⁻¹ ≤ g V) ∧
      ∀ j : ℕ, j ≤ 3 → ∀ V ∈ I,
        |iteratedDerivWithin j g I V| ≤ K ∧
        |iteratedDerivWithin j (fun t => Real.log (g t)) I V| ≤ K := by
  let D := b0P n uIn V0
  let s := partialV D r
  let f : ℝ × ℝ → ℝ := fun p => -p.1
  let θ : ℝ × ℝ → ℝ := fun p => -Real.log 2 / Real.log (f p)
  let b : ℝ × ℝ → ℝ := fun p => 2*(f p)^(b0c n^2)/(Ω p/s p)
  let A : ℝ × ℝ → ℝ := fun p => (b p)^(θ p*(2-θ p))
  let L : ℝ × ℝ → ℝ := fun p => Real.log (A p)
  have hD : UniqueDiffOn ℝ D := CovRootA.uniqueDiffOn_b0P hn hV0
  have hf (p : ℝ × ℝ) (hp : p ∈ D) : f p ∈ Ioo (0:ℝ) 1 := by
    change 0 < -p.1 ∧ -p.1 < 1
    exact ⟨neg_pos.mpr hp.2.1, by linarith [hp.1]⟩
  have hfc : ContDiffOn ℝ 3 f D := by fun_prop
  have hlog : ContDiffOn ℝ 3 (fun p => Real.log (f p)) D :=
    hfc.log (fun p hp => (hf p hp).1.ne')
  have hθ : ContDiffOn ℝ 3 θ D :=
    contDiffOn_const.div hlog (fun p hp => (Real.log_neg (hf p hp).1 (hf p hp).2).ne)
  have hs : ContDiffOn ℝ 3 s D :=
    Calc.contDiffOn_partialV hD hB0Sol.1.2.2.2.1
  have hsP (p : ℝ × ℝ) (hp : p ∈ D) : 0 < s p :=
    outgoing_background_slope hn hΛ huIn hV0 hB0Sol hB0Extpos p hp
  have hγc : ContDiffOn ℝ 3 (fun p => Ω p/s p) D :=
    hB0Sol.1.2.2.1.div hs (fun p hp => (hsP p hp).ne')
  have hγp (p : ℝ × ℝ) (hp : p ∈ D) : 0 < Ω p/s p :=
    div_pos (hB0Sol.1.2.2.2.2.2.1 p hp) (hsP p hp)
  have hb : ContDiffOn ℝ 3 b D :=
    (contDiffOn_const.mul (hfc.rpow_const_of_ne (fun p hp => (hf p hp).1.ne'))).div
      hγc (fun p hp => (hγp p hp).ne')
  have hbP (p : ℝ × ℝ) (hp : p ∈ D) : 0 < b p :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hf p hp).1 _)) (hγp p hp)
  have hA : ContDiffOn ℝ 3 A D :=
    hb.rpow (hθ.mul (contDiffOn_const.sub hθ)) (fun p hp => (hbP p hp).ne')
  have hAp (p : ℝ × ℝ) (hp : p ∈ D) : 0 < A p := Real.rpow_pos_of_pos (hbP p hp) _
  have hL : ContDiffOn ℝ 3 L D := hA.log (fun p hp => (hAp p hp).ne')
  let Q := (Icc uIn (uEps εa) ×ˢ Icc (b0VGamma n uIn) V0) ∩
    {p : ℝ × ℝ | b0VGamma n p.1 ≤ p.2}
  have hGamma : Continuous (b0VGamma n) := by
    unfold b0VGamma b0Vchart
    exact (continuous_abs.rpow_const (fun _ => Or.inr (by positivity : 0 ≤ 1/(2*(n:ℝ))))).neg
  have hQ : IsCompact Q :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (hGamma.comp continuous_fst) continuous_snd)
  have hQD : Q ⊆ D := fun p hp => ⟨hp.1.1.1,hp.1.1.2.trans_lt (uEps_neg ha),hp.2,hp.1.2.2⟩
  have hLine (ε : ℝ) (hε : ε ∈ Icc εa εb) (V : ℝ)
      (hV : V ∈ Icc (b0VGamma n (uEps ε)) V0) : (uEps ε,V) ∈ Q := by
    have ht := hTime ε hε
    have hU : uEps ε ≤ uEps εa :=
      bn01_strictAntiOn.antitoneOn ha (ha.trans_le hε.1) hε.1
    have hG : b0VGamma n uIn ≤ b0VGamma n (uEps ε) :=
      (b0Vchart_le_iff (by omega : 1 ≤ n) huIn ht.2).mpr ht.1
    exact ⟨⟨⟨ht.1,hU⟩,⟨hG.trans hV.1,hV.2⟩⟩,hV.1⟩
  have hθon (ε : ℝ) (hε : 0 < ε) (V : ℝ) : θ (uEps ε,V) = ε := by
    have hlog2 : Real.log (2:ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    change -Real.log 2 / Real.log (-uEps ε) = ε
    rw [uEps,neg_neg,Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    field_simp
  have bounds {W : ℝ × ℝ → ℝ} (hW : ContDiffOn ℝ 3 W D) :
      ∃ C : ℝ, ∀ j : ℕ, j ≤ 3 → ∀ p ∈ Q, |((partialV D)^[j] W) p| ≤ C := by
    have each (j : Fin 4) :
        ∃ C : ℝ, ∀ p ∈ Q, |((partialV D)^[j.val] W) p| ≤ C := by
      have hj : 0+j.val ≤ 3 := by omega
      have hC := (Calc.contDiffOn_iterate_partialV hD j.val 0
        (hW.of_le (by exact_mod_cast hj))).continuousOn
      simpa only [Real.norm_eq_abs] using hQ.exists_bound_of_continuousOn (hC.mono hQD)
    choose C hC using each
    refine ⟨∑ j : Fin 4, max 0 (C j),?_⟩
    intro j hj p hp
    let i : Fin 4 := ⟨j,by omega⟩
    exact (hC i p hp).trans ((le_max_right 0 (C i)).trans
      (Finset.single_le_sum (fun _ _ => le_max_left _ _) (Finset.mem_univ i)))
  obtain ⟨B,hAB⟩ := bounds hA
  obtain ⟨C,hLC⟩ := bounds hL
  obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn
    ((hA.continuousOn.inv₀ (fun p hp => (hAp p hp).ne')).mono hQD)
  let K := max 1 (max M (max B C))
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K,hK,?_⟩
  intro ε hε I g
  have he : 0 < ε := ha.trans_le hε.1
  have hu : uEps ε < 0 := (hTime ε hε).2
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc ((b0Vchart_neg hu).trans hV0)
  have hLine' : ∀ v ∈ I, (uEps ε,v) ∈ D := fun v hv => hQD (hLine ε hε v hv)
  have hg : ∀ t : ℝ, g t = A (uEps ε,t) := by
    intro t
    simp only [g,A,b,f,s,D,abs_of_neg hu,hθon ε he]
  constructor
  · intro V hV
    rw [hg]
    have hp := hAp _ (hLine' V hV)
    have hbnd := hM (uEps ε,V) (hLine ε hε V hV)
    rw [Pi.inv_apply, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)] at hbnd
    have hk : (A (uEps ε,V))⁻¹ ≤ K :=
      hbnd.trans ((le_max_left M (max B C)).trans (le_max_right 1 _))
    exact (inv_le_comm₀ (zero_lt_one.trans_le hK) hp).mpr hk
  · intro j hj V hV
    have eA := Prio9.bn06_null_line_jets hD hI (uEps ε) hLine' j
      (hA.of_le (by exact_mod_cast hj)) V hV
    have eL := Prio9.bn06_null_line_jets hD hI (uEps ε) hLine' j
      (hL.of_le (by exact_mod_cast hj)) V hV
    rw [show g = fun t => A (uEps ε,t) from funext hg, eA, show
      (fun t => Real.log (A (uEps ε,t))) = (fun t => L (uEps ε,t)) from rfl, eL]
    exact ⟨(hAB j hj _ (hLine ε hε V hV)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      (hLC j hj _ (hLine ε hε V hV)).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5; manuscript L.2686–2688).
The full native outgoing chart and its inverse have uniform positive-order
C4 bounds on compact parameter intervals. This includes each negative
strip and the exterior on the same physical background. -/
theorem bncdCH_compact_full_outgoing_chart {n : ℕ} (hn : 4 ≤ n)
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
    (huIn1 : -1 < uIn) {εa εb : ℝ} (ha : 0 < εa)
    (hTime : ∀ ε ∈ Icc εa εb, uEps ε ∈ Ico uIn 0) :
    ∃ C ≥ (1:ℝ), ∀ ε ∈ Icc εa εb,
      let a := b0VGamma n (uEps ε)
      let I := Icc a V0
      let g := fun V =>
        (2*|uEps ε|^(b0c n^2)/
          (Ω (uEps ε,V)/partialV (b0P n uIn V0) r (uEps ε,V)))^(ε*(2-ε))
      let F := fun V => ∫ t in (0:ℝ)..V, g t
      let J := Icc (F a) (F V0)
      let G := invFunOn F I
      IsIncrDiffeoOn 4 F G I J ∧ EqOn F (bnTildeV n uIn V0 Ω r ε) (Icc 0 V0) ∧
      (∀ V ∈ I, C⁻¹ ≤ derivWithin F I V) ∧
      ContDiffOn ℝ 3 (fun V => Real.log (derivWithin F I V)) I ∧
      (∀ j : ℕ, j ≤ 3 → ∀ V ∈ I,
        |iteratedDerivWithin j (fun t => Real.log (derivWithin F I t)) I V| ≤ C) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        (∀ V ∈ I, |iteratedDerivWithin j F I V| ≤ C) ∧
        ∀ w ∈ J, |iteratedDerivWithin j G J w| ≤ C := by
  obtain ⟨K,hK,hUniform⟩ := bncdCH_compact_outgoing_jacobian hn hΛ huIn hV0
    hB0Sol hB0Extpos huIn1 ha hTime
  have hKp : 0 < K := zero_lt_one.trans_le hK
  let B₂ := K^2*K
  let B₃ := K^3*(2*K^2+K)
  let B₄ := K^4*(6*K^3+7*K^2+K)
  let C := K+B₂+B₃+B₄
  have hAll : K ≤ C ∧ B₂ ≤ C ∧ B₃ ≤ C ∧ B₄ ≤ C := by
    have hp₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
    have hp₃ : 0 ≤ B₃ := by dsimp [B₃]; positivity
    have hp₄ : 0 ≤ B₄ := by dsimp [B₄]; positivity
    dsimp only [C]
    refine ⟨by linarith,by linarith,by linarith,by linarith⟩
  refine ⟨C,hK.trans hAll.1,?_⟩
  intro ε hε a I g F J G
  obtain ⟨hDiff,hFd,hEq,_⟩ := bncdCH_full_outgoing_integral hn hΛ huIn hV0
    hB0Sol hB0Extpos (hTime ε hε)
  obtain ⟨hLow,hJets⟩ := hUniform ε hε
  have hI := hDiff.uniqueDiffOn
  have hJ := hDiff.uniqueDiffOn'
  have hG := hDiff.contDiffOn_inv
  have hLog : ContDiffOn ℝ 3 (fun t => Real.log (derivWithin F I t)) I :=
    (hDiff.contDiffOn.derivWithin hI (by norm_num)).log
      (fun t ht => (hDiff.derivWithin_pos (by norm_num) ht).ne')
  let l := fun t => -Real.log (derivWithin F I t)
  have hl : ContDiffOn ℝ 3 l I := hLog.neg
  have hLg (j : ℕ) (hj : j ≤ 3) (V : ℝ) (hV : V ∈ I) :
      |iteratedDerivWithin j (fun t => Real.log (derivWithin F I t)) I V| ≤ K := by
    rw [iteratedDerivWithin_congr (fun t ht => congrArg Real.log (hFd t ht)) hV]
    exact (hJets j hj V hV).2
  have hlJet (j : ℕ) (hj : j ≤ 3) (V : ℝ) (hV : V ∈ I) :
      |iteratedDerivWithin j l I V| ≤ K := by
    change |iteratedDerivWithin j (fun t => -Real.log (derivWithin F I t)) I V| ≤ K
    rw [iteratedDerivWithin_fun_neg,abs_neg]
    exact hLg j hj V hV
  have hFirst (w : ℝ) (hw : w ∈ J) :
      derivWithin G J w = Real.exp (0+1*l (G w)) := by
    have hp : 0 < derivWithin F I (G w) :=
      hDiff.derivWithin_pos (by norm_num : 1 ≤ 4) (hDiff.mapsTo_inv hw)
    calc
      _ = (derivWithin F I (G w))⁻¹ := hDiff.derivWithin_inv_eq (by norm_num) hw
      _ = _ := by simp only [zero_add,one_mul,l,Real.exp_neg,Real.exp_log hp]
  have hFirstB (w : ℝ) (hw : w ∈ J) : |derivWithin G J w| ≤ K := by
    have hw' := hDiff.mapsTo_inv hw
    have hp := (inv_pos.mpr hKp).trans_le (hLow (G w) hw')
    rw [hDiff.derivWithin_inv_eq (by norm_num) hw,hFd (G w) hw',
      abs_of_nonneg (inv_nonneg.mpr hp.le)]
    simpa only [inv_inv] using (inv_le_inv₀ hp (inv_pos.mpr hKp)).mpr (hLow (G w) hw')
  have h23 := P66ExtB.inverseJacobian_secondThird hJ hI
    (hG.of_le (by norm_num)) (hl.of_le (by norm_num)) hDiff.mapsTo_inv hFirst
  have h4 := bnc02_inverse_fourth_bound hJ hI hG hl hDiff.mapsTo_inv hFirst
    (by norm_num : |(1:ℝ)| ≤ 1) hKp.le hFirstB (fun j _ hj V hV => hlJet j hj V hV)
  refine ⟨hDiff,hEq,?_,hLog,fun j hj V hV => (hLg j hj V hV).trans hAll.1,?_⟩
  · intro V hV
    rw [hFd V hV]
    exact ((inv_le_inv₀ (hKp.trans_le hAll.1) hKp).mpr hAll.1).trans (hLow V hV)
  · intro j hj hj4
    constructor
    · intro V hV
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [iteratedDerivWithin_succ',iteratedDerivWithin_congr hFd hV]
      exact (hJets k (by omega) V hV).1.trans hAll.1
    · intro w hw
      have h1 := hlJet 1 (by omega) (G w) (hDiff.mapsTo_inv hw)
      have h2 := hlJet 2 (by omega) (G w) (hDiff.mapsTo_inv hw)
      simp only [iteratedDerivWithin_one] at h1
      interval_cases j
      · simpa only [iteratedDerivWithin_one] using (hFirstB w hw).trans hAll.1
      · rw [(h23 w hw).1]
        simp only [one_mul,abs_mul,abs_pow]
        apply le_trans (b := B₂) _ hAll.2.1
        dsimp [B₂]
        gcongr <;> exact hFirstB w hw
      · rw [(h23 w hw).2]
        simp only [one_mul,mul_one,abs_mul,abs_pow]
        have hSum : |2*(derivWithin l I (G w))^2+iteratedDerivWithin 2 l I (G w)| ≤
            2*K^2+K := by
          refine (abs_add_le _ _).trans ?_
          simpa only [abs_mul,abs_pow,show |(2:ℝ)| = 2 by norm_num] using
            add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 2)
              (by norm_num)) h2
        exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hFirstB w hw) 3)
          hSum (abs_nonneg _) (pow_nonneg hKp.le _)).trans hAll.2.2.1
      · exact (h4 w hw).trans hAll.2.2.2

end CriticalCollapse.BnChainB
