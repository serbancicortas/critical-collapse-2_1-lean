module

public import CriticalCollapse.Proofs.BnChainB.RegionIClosedSides
public import CriticalCollapse.Proofs.BnChainB.RetainedChartTransport
public import CriticalCollapse.Proofs.BnChainB.EarlyRadiusWeights

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function B0 BnChainA DoubleNull Elem Geom NCData RiEps RrChainA RrChainC Rrx294

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5, P₁/P₂). On a compact
perturbation interval the actual two native Region-I sides map into
the retained solution. The bound transports its own pure and mixed
jets, including the logarithmic Jacobian, on both original sides. -/
theorem bncdCH_on_retained_regionI {n : ℕ} {Λ M : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hM : 0 ≤ M) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ {vStar εa εb : ℝ},
    vStar < 0 → 0 < εa → εb < 1/16 →
    (∀ ε ∈ Icc εa εb, ε < eps1 uIn ∧ uEps ε ≤ vStar) →
    let H := bnc01CommonCoordinate n vStar
    let χ := H ∘ b0Vchart n
    ∃ B > uIn, B < 0 ∧ ∃ C > 0,
    let I := Icc uIn B
    let J := Icc (χ uIn) (χ B)
    let x := invFunOn χ I
    ∀ ε ∈ Icc εa εb, ∀ left : Bool, ∀ cut ≥ (0 : ℝ),
      let t := uEps ε
      let P := kM uIn t (H cut)
      let D := regionIEps uIn t (b0c n) Λ ε ∩
        (if left then {p : ℝ × ℝ | p.2 ≤ t} else {p : ℝ × ℝ | t ≤ p.2})
      let Q := paperChartDomain univ J x D
      ∀ Ω r φ : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ P Ω r φ →
      let Ωv := paperChartLapse I χ Ω
      let rv := paperChartField χ r
      let φv := paperChartField χ φ
      let ellv := fun p => Real.log (Ωv p)
      let ell := fun p => Real.log (Ω p)
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ p ∈ D,
        |((partialV D)^[j] rv) p| + |((partialV D)^[j] φv) p| +
        |((partialV D)^[j] ellv) p| ≤ M) →
      (∀ j : ℕ, j ≤ 2 → ∀ p ∈ D,
        |partialU D ((partialV D)^[j] rv) p| +
        |partialU D ((partialV D)^[j] φv) p| +
        |partialU D ((partialV D)^[j] ellv) p| ≤ M) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ p ∈ Q,
        |((partialV Q)^[j] r) p| + |((partialV Q)^[j] φ) p| +
        |((partialV Q)^[j] ell) p| ≤ C) ∧
      ∀ j : ℕ, j ≤ 2 → ∀ p ∈ Q,
        |partialU Q ((partialV Q)^[j] r) p| +
        |partialU Q ((partialV Q)^[j] φ) p| +
        |partialU Q ((partialV Q)^[j] ell) p| ≤ C := by
  obtain ⟨UO,hUO,hOrder⟩ := epsilonRegion_uniform_order hn hΛ
  obtain ⟨UC,hUC,hCover⟩ := bncdW_early_pieces_in_common_polygon hn hΛ
  refine ⟨min UO UC,lt_min hUO.1 hUC,?_⟩
  intro uIn hu vStar εa εb hStar hεa hεb hE H χ
  have huO : uIn ∈ Ico (-UO) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  let c := b0c n
  have hc : c ≠ 0 := (b0Par_c_pos n hn).ne'
  have he1 : εb < 1 := hεb.trans (by norm_num)
  obtain ⟨d,hd,hBand⟩ := bncdW_early_coordinate_bands
    (n := n) (uIn := uIn) hΛ hc hεa he1
  let B := max (-d) (uIn/2)
  have huB : uIn < B := (show uIn < uIn/2 by linarith [hu.2]).trans_le (le_max_right _ _)
  have hB : B < 0 := max_lt (neg_lt_zero.mpr hd) (by linarith [hu.2])
  let I := Icc uIn B
  let J := Icc (χ uIn) (χ B)
  let x := invFunOn χ I
  have hband : I ⊆ Iio (0 : ℝ) := fun _ hv => hv.2.trans_lt hB
  have hn₁ : 1 ≤ n := by omega
  obtain ⟨hPower,hPowerPos⟩ := bnc01_power_chart hn₁
  obtain ⟨hCommon,_,hCommonPos⟩ := bnc01_common_smooth hn₁ hStar
  have hχ : ContDiffOn ℝ 4 χ I :=
    (hCommon.of_le (by simp)).contDiffOn.comp ((hPower.of_le (by simp)).mono hband)
      (fun _ _ => mem_univ _)
  have hχPos (v : ℝ) (hv : v ∈ I) : 0 < derivWithin χ I v := by
    have hP : DifferentiableAt ℝ (b0Vchart n) v :=
      ((hPower.differentiableOn (by simp)) v (hband hv)).differentiableAt
        (isOpen_Iio.mem_nhds (hband hv))
    have hG : DifferentiableAt ℝ H (b0Vchart n v) := hCommon.differentiable (by simp) _
    rw [(hG.hasDerivAt.comp v hP.hasDerivAt).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc huB v hv)]
    exact mul_pos (hCommonPos _) (hPowerPos v (hband hv))
  obtain ⟨hChart,K₀,_,hJet⟩ := bnc01_compact_diffeomorphism huB hχ hχPos
  let K := max 1 K₀
  have hK : 1 ≤ K := le_max_left _ _
  have hLow (z : ℝ) (hz : z ∈ J) : K⁻¹ ≤ derivWithin x J z := by
    have hmem : x z ∈ I := hChart.mapsTo_inv hz
    have hpos := hχPos (x z) hmem
    have hupper := ((hJet 1 (by norm_num)).1 (x z) hmem).trans (le_max_right 1 K₀)
    rw [iteratedDerivWithin_one,abs_of_pos hpos] at hupper
    have hdx : derivWithin x J z = (derivWithin χ I (x z))⁻¹ :=
      hChart.derivWithin_inv_eq (by norm_num) hz
    rw [hdx]
    exact (inv_le_inv₀ (zero_lt_one.trans_le hK) hpos).2 hupper
  obtain ⟨C,hC,hTransfer⟩ := bncdCH_on_retained_piece K M hK hM
  refine ⟨B,huB,hB,C,hC,?_⟩
  change ∀ ε ∈ Icc εa εb, _
  intro ε he left cut hCut t P D Q Ω r φ hSol Ωv rv φv ellv ell hPure hMixed
  have hε : 0 < ε := hεa.trans_le he.1
  have hε16 : ε < 1/16 := he.2.trans_lt hεb
  have hce : cEps c ε ≠ 0 := mul_ne_zero (sub_pos.mpr (he.2.trans_lt he1)).ne' hc
  obtain ⟨hut,hWidth,_⟩ := hOrder c (b0c_sq_eq n hn) uIn huO ε
    ⟨hε,lt_min hε16 (hE ε he).1⟩
  have ht : t < 0 := uEps_neg hε
  have hSides := bncdCH_regionI_closed_sides hΛ hce hut ht hWidth
  have hD : UniqueDiffOn ℝ D ∧ D ⊆ closure (interior D) := by
    cases left
    · exact ⟨hSides.2.2.1,hSides.2.2.2⟩
    · exact ⟨hSides.1,hSides.2.1⟩
  have hBox : D ⊆ (univ : Set ℝ) ×ˢ I := by
    intro p hp
    have hpD := hp.1
    have hv : p.2 < 0 := hpD.2.2.2.trans_lt
      (vCurveEps_neg _ _ _ _ hΛ hce (hpD.2.1.trans_lt ht))
    have hlo := ((hBand ε he).1 p hpD).2.1.1
    rw [abs_of_neg hv] at hlo
    have hupper : p.2 ≤ -d := by linarith only [hlo]
    exact ⟨mem_univ _, hpD.1.trans hpD.2.2.1, hupper.trans (le_max_left _ _)⟩
  have hChartD := bn05_chart_from_diffeo ordConnected_univ nontrivial_univ hChart.symm hBox
  have hQUD : UniqueDiffOn ℝ Q := hChartD.symm.uniqueDiffOn_image (by norm_num) hD.1
  have hQCl : Q ⊆ closure (interior Q) := bncdCH_paper_closure_interior hChart.symm hBox hD.2
  have hQSub : Q ⊆ P := by
    intro p hp
    have hImage : (p.1,χ (x p.2)) ∈ P :=
      hCover huC hStar hε hε16.le (hE ε he).2 hCut (Or.inl hp.2.1)
    rwa [show χ (x p.2) = p.2 from hChart.rightInvOn hp.1.2] at hImage
  have hNative : paperChartDomain univ I χ Q = D := by
    ext p
    constructor
    · intro hp
      have h := hp.2.2
      change (p.1,x (χ p.2)) ∈ D at h
      rwa [show x (χ p.2) = p.2 from hChart.leftInvOn hp.1.2] at h
    · intro hp
      have hpI := (hBox hp).2
      refine ⟨hBox hp,⟨⟨mem_univ _,hChart.mapsTo hpI⟩,?_⟩⟩
      change (p.1,x (χ p.2)) ∈ D
      rwa [show x (χ p.2) = p.2 from hChart.leftInvOn hpI]
  have hTransfer' := hTransfer Λ univ J I x χ Q P Ω r φ ordConnected_univ nontrivial_univ
    hChart.symm (fun _ hp => hp.1) hQSub hQUD hQCl hSol hLow
    (fun j _ hj z hz => ((hJet j hj).2 z hz).trans (le_max_right _ _))
  rw [hNative] at hTransfer'
  exact hTransfer' hPure hMixed

end CriticalCollapse.BnChainB
