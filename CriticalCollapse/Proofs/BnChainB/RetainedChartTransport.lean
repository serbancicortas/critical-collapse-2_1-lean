module

public import CriticalCollapse.Proofs.BnChainB.WholePieceChartTransfer
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function DoubleNull

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5, L.147–151).
A retained piece determines its own native solution. Changing charts
twice recovers the original domain and all three fields, with the two
within-interval lapse Jacobians cancelling on the closed piece. -/
theorem bncdCH_retained_chart_roundtrip
    {Λ : ℝ} {I J J' : Set ℝ} {E P : Set (ℝ × ℝ)} {x xi : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hx : IsIncrDiffeoOn 4 x xi J J')
    (hBox : E ⊆ I ×ˢ J) (hSub : E ⊆ P) (hE : UniqueDiffOn ℝ E)
    (hSol : IsDoubleNullSolution 3 Λ P Ω r φ) :
    let D := paperChartDomain I J' xi E
    let Ω' := paperChartLapse J' xi Ω
    let r' := paperChartField xi r
    let φ' := paperChartField xi φ
    D ⊆ I ×ˢ J' ∧ IsDoubleNullSolution 3 Λ D Ω' r' φ' ∧
    paperChartDomain I J x D = E ∧
    EqOn (paperChartLapse J x Ω') Ω E ∧
    EqOn (paperChartField x r') r E ∧ EqOn (paperChartField x φ') φ E := by
  intro D Ω' r' φ'
  have hNative := bn05_paper_representation
    (bn05_chart_from_diffeo hI hIn hx.symm hBox)
    (Model2.isDoubleNullSolution_mono hSol hSub hE)
  have hRound (p : ℝ × ℝ) (hp : p.2 ∈ J) : (p.1,xi (x p.2)) = p :=
    Prod.ext rfl (hx.leftInvOn hp)
  have hDom : paperChartDomain I J x D = E := by
    ext p
    constructor
    · intro hp
      have h : (p.1,xi (x p.2)) ∈ E := hp.2.2
      rwa [hRound p hp.1.2] at h
    · intro hp
      have h := hBox hp
      refine ⟨h,⟨⟨h.1,hx.mapsTo h.2⟩,?_⟩⟩
      change (p.1,xi (x p.2)) ∈ E
      rwa [hRound p h.2]
  refine ⟨fun _ hp => hp.1,hNative,hDom,?_,?_,?_⟩
  · intro p hp
    have hz := (hBox hp).2
    have hDer := hx.derivWithin_inv_eq (by norm_num) (hx.mapsTo hz)
    rw [hx.leftInvOn hz] at hDer
    have hPos := hx.derivWithin_pos (by norm_num) hz
    change Ω (p.1,xi (x p.2)) * derivWithin xi J' (x p.2) * derivWithin x J p.2 = Ω p
    rw [hRound p hz,hDer,mul_assoc,inv_mul_cancel₀ hPos.ne',mul_one]
  · intro p hp
    exact congrArg r (hRound p (hBox hp).2)
  · intro p hp
    exact congrArg φ (hRound p (hBox hp).2)

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5, L.147–151).
Uniform native chart bounds imply pure and mixed bounds for the
retained fields themselves, on the original one-sided piece. The
proof also applies at vertices with degenerate outgoing slices. -/
theorem bncdCH_on_retained_piece (K M : ℝ) (hK : 1 ≤ K) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (Λ : ℝ) (I J J' : Set ℝ) (x xi : ℝ → ℝ)
      (E P : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      I.OrdConnected → I.Nontrivial → IsIncrDiffeoOn 4 x xi J J' →
      E ⊆ I ×ˢ J → E ⊆ P → UniqueDiffOn ℝ E → E ⊆ closure (interior E) →
      IsDoubleNullSolution 3 Λ P Ω r φ →
      (∀ z ∈ J, K⁻¹ ≤ derivWithin x J z) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ z ∈ J, |iteratedDerivWithin j x J z| ≤ K) →
      let D := paperChartDomain I J' xi E
      let Ω' := paperChartLapse J' xi Ω
      let r' := paperChartField xi r
      let φ' := paperChartField xi φ
      let ell' := fun p => Real.log (Ω' p)
      let ell := fun p => Real.log (Ω p)
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ p ∈ D,
        |((partialV D)^[j] r') p| + |((partialV D)^[j] φ') p| +
        |((partialV D)^[j] ell') p| ≤ M) →
      (∀ j : ℕ, j ≤ 2 → ∀ p ∈ D,
        |partialU D ((partialV D)^[j] r') p| +
        |partialU D ((partialV D)^[j] φ') p| +
        |partialU D ((partialV D)^[j] ell') p| ≤ M) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ p ∈ E,
        |((partialV E)^[j] r) p| + |((partialV E)^[j] φ) p| +
        |((partialV E)^[j] ell) p| ≤ C) ∧
      ∀ j : ℕ, j ≤ 2 → ∀ p ∈ E,
        |partialU E ((partialV E)^[j] r) p| +
        |partialU E ((partialV E)^[j] φ) p| +
        |partialU E ((partialV E)^[j] ell) p| ≤ C := by
  obtain ⟨C,hC,hTransfer⟩ := bncdCH_on_whole_paper_piece K M hK hM
  refine ⟨C,hC,?_⟩
  intro Λ I J J' x xi E P Ω r φ hI hIn hx hBox hSub hE hClosure hSol hLow hJets
    D Ω' r' φ' ell' ell hPure hMixed
  obtain ⟨hNativeBox,hNative,hDom,hΩ,hr,hφ⟩ :=
    bncdCH_retained_chart_roundtrip hI hIn hx hBox hSub hE hSol
  have hNativeClosure : D ⊆ closure (interior D) :=
    bncdCH_paper_closure_interior hx.symm hBox hClosure
  have h := hTransfer Λ I J J' x xi D Ω' r' φ' hI hIn hx hNativeBox hNative
    hNativeClosure hLow hJets hPure hMixed
  rw [hDom] at h
  change EqOn (paperChartField x r') r E at hr
  change EqOn (paperChartField x φ') φ E at hφ
  have hLog : EqOn (fun p => Real.log (paperChartLapse J x Ω' p)) ell E :=
    fun p hp => congrArg Real.log (hΩ hp)
  constructor
  · intro j hj hj3 p hp
    simpa only [Calc.iterate_partialV_congr j hr hp,Calc.iterate_partialV_congr j hφ hp,
      Calc.iterate_partialV_congr j hLog hp] using h.1 j hj hj3 p hp
  · intro j hj p hp
    simpa only [Calc.partialU_congr (Calc.iterate_partialV_congr j hr) hp,
      Calc.partialU_congr (Calc.iterate_partialV_congr j hφ) hp,
      Calc.partialU_congr (Calc.iterate_partialV_congr j hLog) hp] using h.2 j hj p hp

end CriticalCollapse.BnChainB
