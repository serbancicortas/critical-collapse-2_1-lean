module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.FrozenCarriers
public import CriticalCollapse.Proofs.CextO.Locality
public import CriticalCollapse.Proofs.CovRootA.PaperSolution
public import CriticalCollapse.Proofs.CovRootA.RestrictedGeometry
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry
public import CriticalCollapse.Proofs.RiiOwnerA.ContinuationCenterData
public import CriticalCollapse.Proofs.B0ChainA.FrozenRegions

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology B0 B0x287 Elem DoubleNull

private theorem solution_of_local_germs {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hLocal : ∀ p ∈ D, ∃ E Ω' r' φ',
      p ∈ E ∧ E =ᶠ[𝓝 p] D ∧ IsDoubleNullSolution 3 Λ E Ω' r' φ' ∧
      Ω' =ᶠ[𝓝[E] p] Ω ∧ r' =ᶠ[𝓝[E] p] r ∧ φ' =ᶠ[𝓝[E] p] φ) :
    IsDoubleNullSolution 3 Λ D Ω r φ := by
  have reg {k : WithTop ℕ∞} {f g : ℝ × ℝ → ℝ} {E : Set (ℝ × ℝ)} {p : ℝ × ℝ}
      (hp : p ∈ E) (hd : E =ᶠ[𝓝 p] D) (he : f =ᶠ[𝓝[E] p] g)
      (hf : ContDiffOn ℝ k f E) : ContDiffWithinAt ℝ k g D p := by
    have h := (hf p hp).congr_of_eventuallyEq he.symm (he.self_of_nhdsWithin hp).symm
    exact h.congr_set hd
  refine ⟨by norm_num, hD, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨E, Ω', r', φ', hpE, hED, hs, hΩ, _, _⟩ := hLocal p hp
    exact reg hpE hED hΩ hs.2.2.1
  · intro p hp
    obtain ⟨E, Ω', r', φ', hpE, hED, hs, _, hr, _⟩ := hLocal p hp
    exact reg hpE hED hr hs.2.2.2.1
  · intro p hp
    obtain ⟨E, Ω', r', φ', hpE, hED, hs, _, _, hφ⟩ := hLocal p hp
    exact reg hpE hED hφ hs.2.2.2.2.1
  · intro p hp
    obtain ⟨E, Ω', r', φ', hpE, hED, hs, hΩ, _, _⟩ := hLocal p hp
    exact hΩ.self_of_nhdsWithin hpE ▸ hs.2.2.2.2.2.1 p hpE
  · intro p hp
    obtain ⟨E, Ω', r', φ', hpE, hED, hs, hΩ, hr, hφ⟩ := hLocal p hp
    exact Model2.doubleNullSystemAt_iff.mp (CextO.doubleNullSystemAt_germ hED hΩ hr hφ
      (hΩ.self_of_nhdsWithin hpE) (hr.self_of_nhdsWithin hpE) (hφ.self_of_nhdsWithin hpE)
      (Model2.doubleNullSystemAt_iff.mpr (hs.2.2.2.2.2.2 p hpE)))

private theorem paper_to_negative {n : ℕ} (hn : 4 ≤ n) {Λ a : ℝ} (ha : a < 0)
    {Ω r φ : ℝ × ℝ → ℝ} (h : IsDoubleNullSolution 3 Λ (b0D a) Ω r φ) :
    let L := fun p : ℝ × ℝ => 2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1) *
      Ω (p.1, b0vOfV n p.2)
    let R := fun p : ℝ × ℝ => r (p.1, b0vOfV n p.2)
    let F := fun p : ℝ × ℝ => φ (p.1, b0vOfV n p.2)
    IsDoubleNullSolution 3 Λ (toUV n '' b0D a) L R F := by
  intro L R F
  let I := Ico a 0
  let g := b0VGamma n
  let J := g '' I
  have hnt : I.Nontrivial :=
    ⟨a, ⟨le_rfl, ha⟩, a / 2, ⟨by linarith, by linarith⟩, by linarith⟩
  have hgC : ContDiffOn ℝ 4 g I := by
    intro u hu
    exact ((Real.contDiffAt_rpow_const_of_ne (abs_pos.mpr hu.2.ne).ne').comp u
      (contDiffAt_id.abs hu.2.ne)).neg.contDiffWithinAt
  have hgD (u : ℝ) (hu : u ∈ I) :
      derivWithin g I u = deriv g u :=
    (CovRootA.centreChartJacobian hn hu.2).2.1.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ico a 0 u hu)
  have hgPos (u : ℝ) (hu : u ∈ I) : 0 < derivWithin g I u := by
    rw [hgD u hu]
    obtain ⟨hJ, _, hj⟩ := CovRootA.centreChartJacobian hn hu.2
    change 0 < deriv (b0VGamma n) u
    nlinarith
  have hg := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Ico hnt hgC (by norm_num) hgPos
  have hid : IsIncrDiffeoOn 4 (fun u : ℝ => u) (fun u : ℝ => u) I I :=
    ⟨ordConnected_Ico, ordConnected_Ico, hnt, fun _ h => h, fun _ h => h,
      fun _ _ => rfl, fun _ _ => rfl, contDiffOn_id, contDiffOn_id, fun _ _ _ _ h => h⟩
  have chart : IsNullReparam 4 (fun u : ℝ => u) (fun u : ℝ => u)
      g (Function.invFunOn g I) I I I J (b0D a) (toUV n '' b0D a) :=
    ⟨hid, hg, fun p hp => ⟨⟨hp.1, hp.2.1.trans_lt hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩, rfl⟩
  apply (isDoubleNullSolution_reparam_iff chart ?_ ?_ ?_).mpr h
  · intro p hp
    change r (p.1, b0vOfV n (g p.2)) = r p
    rw [show b0vOfV n (g p.2) = p.2 from b0vOfV_b0Vchart hn hp.2.2]
  · intro p hp
    change φ (p.1, b0vOfV n (g p.2)) = φ p
    rw [show b0vOfV n (g p.2) = p.2 from b0vOfV_b0Vchart hn hp.2.2]
  · intro p hp
    have hId : derivWithin (fun u : ℝ => u) I p.1 = 1 :=
      (hasDerivWithinAt_id _ _).derivWithin (uniqueDiffOn_Ico a 0 _ (chart.sub hp).1)
    have hj := (CovRootA.centreChartJacobian hn hp.2.2).2.2
    change (_ * Ω (p.1, b0vOfV n (g p.2))) =
      Ω p / (derivWithin (fun u : ℝ => u) I p.1 * derivWithin g I p.2)
    rw [hId, one_mul, hgD _ (chart.sub hp).2,
      show b0vOfV n (g p.2) = p.2 from b0vOfV_b0Vchart hn hp.2.2]
    apply (eq_div_iff (by rw [← hgD _ (chart.sub hp).2]; exact (hgPos _ (chart.sub hp).2).ne')).mpr
    calc
      _ = Ω p * ((2 * (n : ℝ) * |g p.2| ^ (2 * (n : ℝ) - 1)) * deriv g p.2) := by ring
      _ = Ω p := by rw [show _ * deriv g p.2 = 1 from hj, mul_one]

/-- The full-cone lift in the corrected frozen statement is the branch-zero
polygon, with the supplied fields on the Region II and exterior part. -/
theorem exteriorBackground_fullLift {n : ℕ} (hn : 4 ≤ n) {Λ a V₀ Cbg : ℝ}
    (hΛ : Λ < 0) (ha : a < 0) (hV₀ : 0 < V₀)
    {Ω r φ ΩV rV φV : ℝ × ℝ → ℝ}
    (hBg : IsSection3to5Background n (b0c n) Λ a V₀ Cbg Ω r φ ΩV rV φV)
    (hD : regionI (b0c n) Λ a ∪ CriticalCollapse.regionII (b0c n) Λ a = b0D a) :
    let Dbg := regionI (b0c n) Λ a ∪ CriticalCollapse.regionII (b0c n) Λ a
    let Pbg := regionIIV n (b0c n) Λ a ∪ regionExt a V₀
    let Pfull := (fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' Dbg ∪ regionExt a V₀
    let Ωfull := fun p : ℝ × ℝ =>
      if p.2 < 0 then 2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1) *
        Ω (p.1, -|p.2| ^ (2 * (n : ℝ))) else ΩV p
    let rfull := fun p : ℝ × ℝ => if p.2 < 0 then r (p.1, -|p.2| ^ (2 * (n : ℝ))) else rV p
    let φfull := fun p : ℝ × ℝ => if p.2 < 0 then φ (p.1, -|p.2| ^ (2 * (n : ℝ))) else φV p
    Pfull = b0P n a V₀ ∧ IsDoubleNullSolution 3 Λ Pfull Ωfull rfull φfull ∧
    EqOn Ωfull ΩV Pbg ∧ EqOn rfull rV Pbg ∧ EqOn φfull φV Pbg ∧
    HasCenterData (b0D a) (phiCenterLog (b0c n))
      (paperLapse n Ωfull) (rfull ∘ toUV n) (φfull ∘ toUV n) ∧
    (∀ p ∈ Pfull, 0 < partialV Pfull rfull p) := by
  intro Dbg Pbg Pfull Ωfull rfull φfull
  have hn1 : 1 ≤ n := by omega
  let E := toUV n '' b0D a
  have hE : E = b0P n a V₀ ∩ {p : ℝ × ℝ | p.2 < 0} := by
    rw [show E = toUV n '' b0D a from rfl, toUV_image_b0D hn1]
    ext p
    exact ⟨fun hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.le.trans hV₀.le⟩, hp.2.2.2⟩,
      fun hp => ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.2⟩⟩
  have hPfull : Pfull = b0P n a V₀ := by
    change toUV n '' Dbg ∪ regionExt a V₀ = b0P n a V₀
    rw [show Dbg = b0D a from hD, ← show E = toUV n '' b0D a from rfl, hE]
    ext p
    constructor
    · rintro (⟨hp, _⟩ | hp)
      · exact hp
      · exact ⟨hp.1, hp.2.1, (b0Vchart_neg hp.2.1).le.trans hp.2.2.1, hp.2.2.2⟩
    · intro hp
      rcases lt_or_ge p.2 0 with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp.1, hp.2.1, h, hp.2.2.2⟩
  have hII : toUV n '' CriticalCollapse.regionII (b0c n) Λ a =
      regionIIV n (b0c n) Λ a := rfl
  have hsub : Pbg ⊆ b0P n a V₀ := by
    rw [← hPfull]
    exact union_subset_union (image_mono (show
      CriticalCollapse.regionII (b0c n) Λ a ⊆ Dbg from subset_union_right)) Subset.rfl
  have hagree (p : ℝ × ℝ) (hp : p ∈ Pbg) :
      Ωfull p = ΩV p ∧ rfull p = rV p ∧ φfull p = φV p := by
    rcases hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := hp
      have hv : q.2 < 0 := hq.2.2.2
      have hV : coordV n q.2 < 0 := b0Vchart_neg hv
      have hinv : -|coordV n q.2| ^ (2 * (n : ℝ)) = q.2 := b0vOfV_b0Vchart hn hv
      obtain ⟨hr, hφ, hΩ⟩ := hBg.2.2.2.2.1 q hq
      rcases q with ⟨u,v⟩
      simpa only [Ωfull, rfull, φfull, ite_eq_left hV, hinv] using
        And.intro hΩ.symm (And.intro hr.symm hφ.symm)
    · have hp0 : ¬ p.2 < 0 := not_lt.mpr hp.2.2.1
      simp only [Ωfull, rfull, φfull, ite_eq_right hp0, and_self]
  have hPaper : IsDoubleNullSolution 3 Λ (b0D a) Ω r φ := hD ▸ hBg.1 3 (by norm_num)
  have hNeg := paper_to_negative hn ha hPaper
  have hSol : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωfull rfull φfull := by
    apply solution_of_local_germs (CovRootA.uniqueDiffOn_b0P hn hV₀)
    intro p hp
    by_cases hneg : p.2 < 0
    · have hopen : {q : ℝ × ℝ | q.2 < 0} ∈ 𝓝 p :=
        (isOpen_lt continuous_snd continuous_const).mem_nhds hneg
      have hpE : p ∈ E := hE ▸ And.intro hp hneg
      have hED : E =ᶠ[𝓝 p] b0P n a V₀ := by
        rw [hE]
        filter_upwards [hopen] with q hq
        exact propext (and_iff_left hq)
      refine ⟨E, _, _, _, hpE, hED, hNeg, ?_, ?_, ?_⟩
      all_goals
        filter_upwards [show ∀ᶠ q in 𝓝[E] p, q.2 < 0 from
          nhdsWithin_le_nhds hopen] with q hq
        simp [Ωfull, rfull, φfull, hq, b0vOfV]
    · let B := b0VC n Λ
      have hB : Continuous B := by
        have hV : Continuous (b0vC n Λ) :=
          continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (by positivity)))
        exact (hV.abs.rpow_const (fun _ => Or.inr (chartExp_pos hn1).le)).neg
      have hpB : B p.1 < p.2 :=
        (b0Vchart_neg (b0vC_neg n hΛ hp.2.1)).trans_le (le_of_not_gt hneg)
      have hopen : {q : ℝ × ℝ | B q.1 < q.2} ∈ 𝓝 p :=
        (isOpen_lt (hB.comp continuous_fst) continuous_snd).mem_nhds hpB
      have hmem (q : ℝ × ℝ) (hq : q ∈ b0P n a V₀) (hBq : B q.1 < q.2) : q ∈ Pbg := by
        rcases lt_or_ge q.2 0 with hq0 | hq0
        · change q ∈ regionIIV n (b0c n) Λ a ∪ regionExt a V₀
          rw [← hII]
          refine Or.inl ⟨(q.1, b0vOfV n q.2), ⟨hq.1, hq.2.1, ?_, b0vOfV_neg hq0⟩, ?_⟩
          · change vCurve (b0c n) Λ q.1 ≤ b0vOfV n q.2
            rw [← B0ChainA.hyp51_frozen_curve hn]
            apply (b0Vchart_le_iff hn1 (b0vC_neg n hΛ hq.2.1) (b0vOfV_neg hq0)).mp
            rw [b0Vchart_b0vOfV hn1 hq0]
            exact hBq.le
          · exact Prod.ext rfl (b0Vchart_b0vOfV hn1 hq0)
        · exact Or.inr ⟨hq.1, hq.2.1, hq0, hq.2.2.2⟩
      have hPD : Pbg =ᶠ[𝓝 p] b0P n a V₀ := by
        filter_upwards [hopen] with q hq
        exact propext ⟨fun h => hsub h, fun h => hmem q h hq⟩
      refine ⟨Pbg, ΩV, rV, φV, hmem p hp hpB, hPD, hBg.2.2.2.1, ?_, ?_, ?_⟩
      · exact eventually_mem_nhdsWithin.mono (fun q hq => (hagree q hq).1.symm)
      · exact eventually_mem_nhdsWithin.mono (fun q hq => (hagree q hq).2.1.symm)
      · exact eventually_mem_nhdsWithin.mono (fun q hq => (hagree q hq).2.2.symm)
  have ePaper (p : ℝ × ℝ) (hp : p ∈ b0D a) :
      paperLapse n Ωfull p = Ω p ∧ rfull (toUV n p) = r p ∧ φfull (toUV n p) = φ p := by
    obtain ⟨u, v⟩ := p
    have hv : v < 0 := hp.2.2
    have hV : b0Vchart n v < 0 := b0Vchart_neg hv
    have hi : -|b0Vchart n v| ^ (2 * (n : ℝ)) = v := b0vOfV_b0Vchart hn hv
    have hJ := (CovRootA.centreChartJacobian hn hv).1
    simp only [paperLapse, toUV, Ωfull, rfull, φfull, ite_eq_left hV, hi]
    exact ⟨mul_div_cancel_left₀ _ hJ.ne', trivial, trivial⟩
  have eRadius : EqOn (fun q => rfull (toUV n q)) r (b0D a) :=
    fun p hp => (ePaper p hp).2.1
  have hCenter : HasCenterData (b0D a) (phiCenterLog (b0c n)) Ω r φ :=
    hD ▸ hBg.2.1
  refine ⟨hPfull, hPfull ▸ hSol, fun p hp => (hagree p hp).1,
    fun p hp => (hagree p hp).2.1, fun p hp => (hagree p hp).2.2,
    RiiOwnerA.riiBc_centerData_congr (fun p hp => (ePaper p hp).1)
      eRadius (fun p hp => (ePaper p hp).2.2) hCenter, ?_⟩
  rw [hPfull]
  intro p hp
  by_cases hp0 : p.2 < 0
  · have hpE : p ∈ E := hE ▸ And.intro hp hp0
    obtain ⟨q, hq, rfl⟩ := hpE
    have hV := (CovRootA.covPaperChart_solutionAndPartialV hn ha hV₀ hSol).2 q hq
    have hs : 0 < partialV (b0D a) r q :=
      hD ▸ hBg.2.2.2.2.2.1 q (hD.symm ▸ hq)
    rw [partialV_congr eRadius hq] at hV
    exact (div_pos_iff.mp (hV ▸ hs)).resolve_right
      (fun h => (CovRootA.centreChartJacobian hn hq.2.2).1.not_gt h.2) |>.1
  · have hpPbg : p ∈ Pbg :=
      Or.inr ⟨hp.1, hp.2.1, le_of_not_gt hp0, hp.2.2.2⟩
    have hBgSol : IsDoubleNullSolution 3 Λ Pbg ΩV rV φV := hBg.2.2.2.1
    rw [← Model2.partialV_subset hsub hBgSol.2.1 hpPbg
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ hp),
      partialV_congr (fun q hq => (hagree q hq).2.1) hpPbg]
    exact (hBg.2.2.2.2.2.2.1 p hpPbg).2

end CriticalCollapse.Cond
