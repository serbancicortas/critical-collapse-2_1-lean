module

public import CriticalCollapse.Proofs.CondO2_D2.Geometry
public import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground
public import CriticalCollapse.Proofs.P52gData.StripTriangle
public import CriticalCollapse.Proofs.CovRootA.RestrictedGeometry
public import CriticalCollapse.Proofs.R1fu287.Main

@[expose] public section

namespace CriticalCollapse.Cond.O2D2

open Set B0 B0x287 Elem NCData O2Chain MiscBGB CentreExt P52gData

set_option autoImplicit false

/-- The same standing background fields satisfy the two frozen background
premises after moving the initial ray to a later negative time. -/
theorem background_restrict_start {n : ℕ} (hn : 4 ≤ n) {Λ w a V₀ : ℝ}
    (hV₀ : 0 < V₀) (hwa : w ≤ a) (ha : a < 0) {Ωb rb φb : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (b0P n w V₀) Ωb rb φb)
    (hc : HasCenterData (b0D w) (phiCenterLog (b0c n))
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n)) :
    IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb ∧
    HasCenterData (b0D a) (phiCenterLog (b0c n))
      (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) := by
  have hpaper := (B0ChainB.paperChart_solutionAndPartialV hn (hwa.trans_lt ha) hV₀ hs).1
  exact ⟨Model2.isDoubleNullSolution_mono hs (fun _ hq => ⟨hwa.trans hq.1, hq.2⟩)
    (CovRootA.uniqueDiffOn_b0P hn hV₀),
    R1fu287.hasCenterData_mono (GtMisc.gt19_solution_two hpaper) hc
      (fun _ hq => ⟨hwa.trans hq.1, hq.2⟩) (uniqueDiffOn_b0D ha)⟩

private theorem triangleClassOfCenter {Λ uIn b : ℝ}
    {F : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ (b0D uIn) Ω r φ)
    (hCenter : HasCenterData (b0D uIn) F Ω r φ) (hab : uIn < b) (hb : b < 0) :
    TriangleClass Λ uIn b F Ω r φ := by
  have hsub : centreTriangle uIn b ⊆ b0D uIn :=
    fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.trans_lt hb⟩
  have hu := uniqueDiffOn_centreTriangle hab
  have hS := Model2.isDoubleNullSolution_mono hSol hsub hu
  refine ⟨hS.2.2.1, hS.2.2.2.1.of_le (by norm_num), hS.2.2.2.2.1,
    hS.2.2.2.2.2.1, hS.2.2.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact (hCenter.1 (t, t) (hsub ⟨ht.1, le_rfl, ht.2⟩)).2.mpr rfl
  · intro t ht
    have hp : (t, t) ∈ centreTriangle uIn b := ⟨ht.1, le_rfl, ht.2⟩
    rw [Model2.partialV_subset hsub hu hp (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hsub hp))]
    exact (hCenter.2 (t, t) (hsub hp) rfl).1
  · intro t ht
    exact (hCenter.2 (t, t) (hsub ⟨ht.1, le_rfl, ht.2⟩) rfl).2.2.2.2.1
  · intro t ht
    exact (hCenter.2 (t, t) (hsub ⟨ht.1, le_rfl, ht.2⟩) rfl).2.1

/-- Centre normalization determines the background even at the initial
ray. Closed triangle uniqueness supplies equality of all three fields
on the original negative background domain. -/
theorem backgroundEqOn {Λ uIn : ℝ} (hΛ : Λ < 0)
    {F : ℝ → ℝ} {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ (b0D uIn) Ω r φ)
    (hSol' : IsDoubleNullSolution 2 Λ (b0D uIn) Ω' r' φ')
    (hCenter : HasCenterData (b0D uIn) F Ω r φ)
    (hCenter' : HasCenterData (b0D uIn) F Ω' r' φ') :
    EqOn Ω Ω' (b0D uIn) ∧ EqOn r r' (b0D uIn) ∧ EqOn φ φ' (b0D uIn) := by
  have h (p : ℝ × ℝ) (hp : p ∈ b0D uIn) : Ω p = Ω' p ∧ r p = r' p ∧ φ p = φ' p := by
    let b := p.2 / 2
    have hb : b < 0 := by dsimp [b]; linarith [hp.2.2]
    have hv : p.2 < b := by dsimp [b]; linarith [hp.2.2]
    have hu : uIn < b := hp.1.trans_lt (hp.2.1.trans_lt hv)
    have hpT : p ∈ centreTriangle uIn b := ⟨hp.1, hp.2.1, hv.le⟩
    obtain ⟨hΩ, hr, hφ⟩ := stripUniq_triangle hΛ hu
      (triangleClassOfCenter hSol hCenter hu hb) (triangleClassOfCenter hSol' hCenter' hu hb)
    exact ⟨hΩ hpT, hr hpT, hφ hpT⟩
  exact ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2.1, fun p hp => (h p hp).2.2⟩

/-- Transfer the landed uniform background outgoing-radius estimate to
an arbitrary normalized background in the O2-D2 hypothesis. -/
theorem backgroundOutgoingUpper {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ E > 0, E ≤ 1 / 16 ∧ ∃ C > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioc 0 E,
      let c := b0c n
      let DB := b0D uIn
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ DB Ω r φ → HasCenterData DB (phiCenterLog c) Ω r φ →
      ∀ p ∈ RrChainC.firstStrip c Λ uIn ε, p ∈ DB →
        chartVPartial (n : ℝ) (c^2) DB r p ≤
          C * (|p.1| ^ (c^2 + 2) + |b0Vchart n p.2| ^ (2 * (n : ℝ) - 1)) := by
  obtain ⟨U, hU, _, hUC, E, hE, hE16, C, hC, H⟩ := iifBg hn hΛ
  refine ⟨U, hU, E, hE, hE16, C, hC, ?_⟩
  intro uIn huIn ε he c DB Ω r φ hsol hCenter p hp hpD
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0 :=
    ⟨(neg_le_neg hUC).trans huIn.1, huIn.2⟩
  obtain ⟨hSel, hcSel, _, _, _⟩ := bgSource_solution hn hΛ uIn huS
  have hSol2 := Trans.isDoubleNullSolution_of_le hsol (by decide : 2 ≤ 2) (by decide)
  have hrEq := (backgroundEqOn hΛ hSol2 (hSel 2 le_rfl) hCenter hcSel).2.1
  have hPart := (bgCommon_pullback_partials hn hΛ uIn huS
    (f := bgSourceRadius hn hΛ uIn) ((hSel 2 le_rfl).2.2.2.1.of_le (by norm_num)) p hpD).2
  have hUpper := ((H ε uIn he.1 he.2 huIn).1 p.1 p.2
    ⟨hp.1.1, hp.1.2.1⟩ hp.1.2.2.1 hp.2).2.2.2.2.2.1
  change partialV (toUV n '' DB) (bgCommonRadius hn hΛ uIn) (toUV n p) ≤ _ at hUpper
  change partialV (toUV n '' DB) (bgCommonRadius hn hΛ uIn) (toUV n p) =
    _ * partialV DB (bgSourceRadius hn hΛ uIn) p at hPart
  rw [hPart, ← DoubleNull.partialV_congr hrEq hpD] at hUpper
  simpa only [chartVPartial, toUV, background_chart_power_weight hn p.2] using hUpper

end CriticalCollapse.Cond.O2D2
