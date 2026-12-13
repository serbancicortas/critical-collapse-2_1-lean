module

public import CriticalCollapse.Proofs.BnChainC.SourceLateWidth
public import CriticalCollapse.Proofs.BnChainC.PieceTransfer
public import CriticalCollapse.Proofs.Geom.BPast
public import CriticalCollapse.Proofs.SmallB151.RegionIIGeom

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Elem Geom NCData BnChainA

/-- BNCD-CLOSE §1.3, lines 41–48. The six closed pieces of the retained
polygon in the BNC-01 coordinate, in source order. Both adjacent pieces
contain their shared interface. -/
noncomputable def bncdClosedPiece (n : ℕ) (Λ a vStar ε X : ℝ) (i : Fin 6) :
    Set (ℝ × ℝ) :=
  let H := bnc01CommonCoordinate n vStar
  let c := uEps ε
  let vC := vCurveEps (b0c n) Λ ε
  let curve := fun u => H (coordV n (vC u))
  let seam := H (coordV n c)
  let strip := curve c
  let exterior := H 0
  let D := kM a c X
  D ∩ (![
    {p | p.2 ≤ curve p.1 ∧ p.2 ≤ seam},
    {p | p.2 ≤ curve p.1 ∧ seam ≤ p.2},
    {p | curve p.1 ≤ p.2 ∧ p.2 ≤ strip ∧ p.2 ≤ seam},
    {p | curve p.1 ≤ p.2 ∧ p.2 ≤ strip ∧ seam ≤ p.2},
    {p | strip ≤ p.2 ∧ p.2 ≤ exterior},
    {p | exterior ≤ p.2}] : Fin 6 → Set (ℝ × ℝ)) i

/-- BNCD-THM geometry (BNCD-CLOSE §1.3 and §3.6). The literal six
pieces are closed, cover the retained polygon, and both later pieces
lie to the right of the second-strip interface. -/
theorem bncdThm_canonical_pieces {n : ℕ} (hn : 4 ≤ n)
    {Λ a vStar ε X : ℝ} (hΛ : Λ < 0) (hvStar : vStar < 0)
    (hε : ε ∈ Ioo 0 1) :
    let D := kM a (uEps ε) X
    let P := bncdClosedPiece n Λ a vStar ε X
    (∀ i, IsClosed (P i)) ∧ (⋃ i, P i) = D ∧
    ∀ i : Fin 6, 4 ≤ i.val → ∀ p ∈ P i,
      p.1 ≤ uEps ε ∧
      bnc01CommonCoordinate n vStar
        (coordV n (vCurve ((1-ε)*b0c n) Λ (uEps ε))) ≤ p.2 := by
  intro D P
  let H := bnc01CommonCoordinate n vStar
  let vC := vCurveEps (b0c n) Λ ε
  let curve := fun u => H (coordV n (vC u))
  let seam := H (coordV n (uEps ε))
  let strip := curve (uEps ε)
  let exterior := H 0
  have hn₁ : 1 ≤ n := by omega
  obtain ⟨hH, hMono, _⟩ := bnc01_common_smooth hn₁ hvStar
  have hvC : Continuous vC := by
    dsimp only [vC, vCurveEps]
    apply continuous_const.mul
    exact (Real.continuous_rpow_const (by unfold alphaEps; positivity)).comp continuous_abs
  have hV : Continuous (coordV n) := by
    unfold coordV
    exact ((Real.continuous_rpow_const (by positivity)).comp continuous_abs).neg
  have hCurve : Continuous curve := hH.continuous.comp (hV.comp hvC)
  have hD : IsClosed D := isClosed_kM _ _ _
  have hlo : IsClosed {p : ℝ × ℝ | p.2 ≤ curve p.1} :=
    isClosed_le continuous_snd (hCurve.comp continuous_fst)
  have hhi : IsClosed {p : ℝ × ℝ | curve p.1 ≤ p.2} :=
    isClosed_le (hCurve.comp continuous_fst) continuous_snd
  have hseamL : IsClosed {p : ℝ × ℝ | p.2 ≤ seam} :=
    isClosed_le continuous_snd continuous_const
  have hseamR : IsClosed {p : ℝ × ℝ | seam ≤ p.2} :=
    isClosed_le continuous_const continuous_snd
  have hstripL : IsClosed {p : ℝ × ℝ | p.2 ≤ strip} :=
    isClosed_le continuous_snd continuous_const
  have hstripR : IsClosed {p : ℝ × ℝ | strip ≤ p.2} :=
    isClosed_le continuous_const continuous_snd
  have hextL : IsClosed {p : ℝ × ℝ | p.2 ≤ exterior} :=
    isClosed_le continuous_snd continuous_const
  have hextR : IsClosed {p : ℝ × ℝ | exterior ≤ p.2} :=
    isClosed_le continuous_const continuous_snd
  have hc : cEps (b0c n) ε ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hε.2.ne') (b0Par_c_pos n hn).ne'
  have hEq : vC (uEps ε) = vCurve ((1-ε)*b0c n) Λ (uEps ε) := by
    simp [vC, vCurveEps, vCurve, cEps, zEps, alphaEps, zC, alphaC, neg_mul]
  have hStripExt : strip ≤ exterior := hMono.monotone
    (SmallB151.coordV_neg (vCurveEps_neg _ _ _ _ hΛ hc (uEps_neg hε.1))).le
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hD.inter (hlo.inter hseamL)
    · exact hD.inter (hlo.inter hseamR)
    · exact hD.inter (hhi.inter (hstripL.inter hseamL))
    · exact hD.inter (hhi.inter (hstripL.inter hseamR))
    · exact hD.inter (hstripR.inter hextL)
    · exact hD.inter hextR
  · ext p
    constructor
    · intro hp
      obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      exact hi.1
    · intro hp
      apply mem_iUnion.mpr
      rcases le_total exterior p.2 with hext | hext
      · exact ⟨5,hp,hext⟩
      rcases le_total strip p.2 with hstrip | hstrip
      · exact ⟨4,hp,hstrip,hext⟩
      rcases le_total p.2 (curve p.1) with hcurve | hcurve <;>
        rcases le_total p.2 seam with hseam | hseam
      · exact ⟨0,hp,hcurve,hseam⟩
      · exact ⟨1,hp,hcurve,hseam⟩
      · exact ⟨2,hp,hcurve,hstrip,hseam⟩
      · exact ⟨3,hp,hcurve,hstrip,hseam⟩
  · intro i hi p hp
    refine ⟨hp.1.2.1, ?_⟩
    have hlate : strip ≤ p.2 := by
      fin_cases i
      · norm_num at hi
      · norm_num at hi
      · norm_num at hi
      · norm_num at hi
      · exact hp.2.1
      · exact hStripExt.trans hp.2
    simpa only [strip, curve, H, hEq] using hlate

/-- BNCD-THM geometry (BNCD-CLOSE §1.3 and §3.6). One near-centre
width works on the whole compact parameter interval for both actual
late pieces. The same pieces give the closed covering used to
transfer the one-sided rows to the original polygon. -/
theorem bncdThm_canonical_piece_width {n : ℕ} (hn : 4 ≤ n)
    {Λ a vStar εa εb : ℝ} {X : ℝ → ℝ}
    (hΛ : Λ < 0) (ha : a ∈ Ioo (-1 : ℝ) 0) (hvStar : vStar < 0)
    (hεa : 0 < εa) (hεb : εb < 1) (hCone : εb < eps1 a)
    (hChart : uEps εa ≤ vStar)
    (hOrder : ∀ ε ∈ Icc εa εb, |a| <
      (curveCoeffEps (b0c n) Λ ε) ^ (-(1 / ((cEps (b0c n) ε) ^ 2 + 1)))) :
    let P := fun i ε => bncdClosedPiece n Λ a vStar ε (X ε) i
    ∃ δ > 0, ∀ ε ∈ Icc εa εb,
      (∀ i, IsClosed (P i ε)) ∧ (⋃ i, P i ε) = kM a (uEps ε) (X ε) ∧
      ∀ (i : Fin 6), 4 ≤ i.val → ∀ p ∈ P i ε, δ < p.2-p.1 := by
  intro P
  obtain ⟨δ,hδ,hGap⟩ :=
    bncdThm_actual_late_width hn hΛ ha.2 hvStar hεa hεb hCone ha.1 hChart hOrder
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨hClosed,hCover,hLate⟩ :=
    bncdThm_canonical_pieces (X := X ε) (a := a) hn hΛ hvStar
      ⟨hεa.trans_le hε.1,hε.2.trans_lt hεb⟩
  refine ⟨hClosed,hCover,?_⟩
  intro i hi p hp
  obtain ⟨hu,hξ⟩ := hLate i hi p hp
  exact hGap ε hε p hu hξ

/-- BNCD-THM and BNC-D (BNCD-CLOSE §3.8). A common point of a
piece and the polygon has the same canonical derivative whenever
the one-sided piece chart is uniquely differentiable. The actual
closed covering supplies a piece for every point, including seams. -/
theorem bncdThm_transfer_canonical_rows
    {n : ℕ} (hn : 4 ≤ n) {Λ a vStar δ : ℝ}
    {J : Set ℝ} {X : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hvStar : vStar < 0) (hJ : J ⊆ Ioo 0 1) :
    let D := fun ε => kM a (uEps ε) (X ε)
    let P := fun i ε => bncdClosedPiece n Λ a vStar ε (X ε) i
    (∀ ε ∈ J, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε)) →
    (∀ i ε, ε ∈ J → UniqueDiffOn ℝ (P i ε)) →
    (∀ i, ∃ M > 0, ∀ ε ∈ J, ∀ p ∈ P i ε, δ ≤ p.2-p.1 →
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        ∀ k ≤ 1, ∀ j, k+j ≤ 3 →
          |((partialU (P i ε))^[k] ((partialV (P i ε))^[j] f)) p| ≤ M) →
    ∃ M > 0, ∀ ε ∈ J, ∀ p ∈ D ε, δ ≤ p.2-p.1 →
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
        ∀ k ≤ 1, ∀ j, k+j ≤ 3 →
          |((partialU (D ε))^[k] ((partialV (D ε))^[j] f)) p| ≤ M := by
  intro D P hSol hCharts hRows
  have hSub (i : Fin 6) (ε : ℝ) : P i ε ⊆ D ε := fun _ hp => hp.1
  have hCover (ε : ℝ) (hε : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ D ε) :
      ∃ i, p ∈ P i ε := by
    have hUnion : (⋃ i, P i ε) = D ε :=
      (bncdThm_canonical_pieces hn hΛ hvStar (hJ hε)).2.1
    exact mem_iUnion.mp (hUnion ▸ hp)
  exact bncdThm_six_piece_transfer hSol (fun i ε _ => hSub i ε) hCharts hCover hRows

end CriticalCollapse.BnChainC
