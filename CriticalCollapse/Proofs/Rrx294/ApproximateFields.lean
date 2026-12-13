module

public import CriticalCollapse.Proofs.Rrx294.ApproximateAlgebra
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set

/-- Source main-2026-12-04.tex L.2655: the explicit normalized reciprocal
lapse of the second-strip approximate solution, with `a=c_epsilon^2`. -/
noncomputable def stripInvGammaWeight (Λ a uEnd : ℝ) (gEnd : ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  |uEnd| ^ a / gEnd p.2 + |Λ| / (4 * (a + 2)) *
    (|p.1| ^ (a + 2) - |uEnd| ^ (a + 2))

/-- Source main-2026-12-04.tex L.2655: the approximate gamma, obtained
from the displayed normalized reciprocal lapse. -/
noncomputable def stripGammaA (Λ a uEnd : ℝ) (gEnd : ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  |p.1| ^ a / stripInvGammaWeight Λ a uEnd gEnd p

/-- Source main-2026-12-04.tex L.2657: the independent approximate outgoing
radius derivative; the source radius itself is `-u/2`. -/
noncomputable def stripDvRA (Λ a uEnd : ℝ) (gEnd rVEnd : ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  rVEnd p.2 * (stripInvGammaWeight Λ a uEnd gEnd p /
    (|uEnd| ^ a / gEnd p.2))

/-- Source main-2026-12-04.tex L.2668: the explicit second-strip approximate
scalar with prescribed data on the outgoing and incoming edges. -/
noncomputable def stripPhiA (uEnd VEnd : ℝ) (φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  φ (p.1, VEnd) + Real.sqrt (|uEnd| / |p.1|) *
    (φ (uEnd, p.2) - φ (uEnd, VEnd))

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2714-2716): both approximate geometric fields attain their outgoing data. -/
theorem approximateSolutionStrip_geometricData {Λ a uEnd V : ℝ}
    {gEnd rVEnd : ℝ → ℝ} (hu : uEnd < 0) (hg : 0 < gEnd V) :
    stripGammaA Λ a uEnd gEnd (uEnd, V) = gEnd V ∧
    stripDvRA Λ a uEnd gEnd rVEnd (uEnd, V) = rVEnd V := by
  have hT : 0 < |uEnd| ^ a := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
  have hw : stripInvGammaWeight Λ a uEnd gEnd (uEnd, V) = |uEnd| ^ a / gEnd V := by
    simp [stripInvGammaWeight]
  constructor
  · rw [stripGammaA, hw]
    dsimp
    field_simp
  · rw [stripDvRA, hw]
    dsimp
    rw [div_self (div_pos hT hg).ne', mul_one]

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2727): the scalar attains both characteristic traces, with no extension
or ambient regularity assumption. This also supplies the zero-order RIIE2-Z identities. -/
theorem approximateSolutionStrip_scalarData (uEnd VEnd : ℝ) (φ : ℝ × ℝ → ℝ)
    (hu : uEnd < 0) :
    (∀ u, stripPhiA uEnd VEnd φ (u, VEnd) = φ (u, VEnd)) ∧
    (∀ V, stripPhiA uEnd VEnd φ (uEnd, V) = φ (uEnd, V)) := by
  constructor
  · intro u
    simp [stripPhiA]
  · intro V
    simp [stripPhiA, div_self (abs_pos.mpr hu.ne).ne']

/-- Graph node RR-65-1: the positive source
transport term propagates a two-sided initial weight comparison. -/
theorem rr651_transportComparison {t u b initial κ C : ℝ}
    (ht : 0 ≤ t) (htu : t ≤ u) (hb : 0 ≤ b) (_hκ : 0 < κ) (_hC : 0 < C)
    (hlo : C⁻¹ * (t + b) ≤ initial) (hhi : initial ≤ C * (t + b)) :
    min κ C⁻¹ * (u + b) ≤ initial + κ * (u - t) ∧
    initial + κ * (u - t) ≤ max κ C * (u + b) := by
  have htb : 0 ≤ t + b := by linarith
  have hut : 0 ≤ u - t := by linarith
  have hl1 := mul_le_mul_of_nonneg_right (min_le_right κ C⁻¹) htb
  have hl2 := mul_le_mul_of_nonneg_right (min_le_left κ C⁻¹) hut
  have hu1 := mul_le_mul_of_nonneg_right (le_max_right κ C) htb
  have hu2 := mul_le_mul_of_nonneg_right (le_max_left κ C) hut
  constructor <;> nlinarith

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2714): positivity of the explicit approximate lapse on the entire
negative strip follows from positive outgoing data and the nonnegative source term. -/
theorem approximateSolutionStrip_gamma_pos {Λ a uEnd u V : ℝ}
    {gEnd : ℝ → ℝ} (ha : 0 ≤ a) (hu : u ≤ uEnd) (huEnd : uEnd < 0)
    (hg : 0 < gEnd V) :
    0 < stripInvGammaWeight Λ a uEnd gEnd (u, V) ∧
    0 < stripGammaA Λ a uEnd gEnd (u, V) := by
  have hu0 : u < 0 := hu.trans_lt huEnd
  have hT : 0 < |uEnd| ^ a := Real.rpow_pos_of_pos (abs_pos.mpr huEnd.ne) _
  have hU : 0 < |u| ^ a := Real.rpow_pos_of_pos (abs_pos.mpr hu0.ne) _
  have hab : |uEnd| ≤ |u| := by rw [abs_of_neg huEnd, abs_of_neg hu0]; linarith
  have hpow : |uEnd| ^ (a + 2) ≤ |u| ^ (a + 2) :=
    Real.rpow_le_rpow (abs_nonneg _) hab (by linarith)
  have hw : 0 < stripInvGammaWeight Λ a uEnd gEnd (u, V) := by
    unfold stripInvGammaWeight
    dsimp
    exact add_pos_of_pos_of_nonneg (div_pos hT hg)
      (mul_nonneg (by positivity) (sub_nonneg.mpr hpow))
  exact ⟨hw, div_pos hU hw⟩

end CriticalCollapse.Rrx294
