module

public import CriticalCollapse.Proofs.Rii283.BulkExports
public import CriticalCollapse.Proofs.Rii283.JPowerClosing
public import CriticalCollapse.Proofs.Rii283.XiSource
public import CriticalCollapse.Proofs.Rii283.BulkComparison

@[expose] public section

namespace CriticalCollapse.Rii283.Xi

open Set MeasureTheory DoubleNull Riixi300

/-- Graph node P:bound-on-j-lemma (arXiv v1 L.1651–1664): the source J estimate,
with both bulk predecessors and the exact xi/I predecessor discharged. The
bootstrap assumptions A1–A4 and their source exponent margins are explicit;
all constants precede their exponents, corner and arbitrary caller fields.
The datum A is fixed first, giving C(n,|Lambda|,A). -/
theorem boundOnJ (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      IsDoubleNullSolution 2 Λ RI Ω2 r φ → HasCurveCData c Λ uIn RI A Ω2 r φ →
      ∀ uTilde vTilde : ℝ, (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let S := RI ∪ E
      IsDoubleNullSolution 2 Λ S Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV S r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV S r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ δ₁ δ₂ : ℝ, 2 - alphaC c < δ₁ → 0 < δ₂ →
      (∀ p ∈ E,
        let V := coordV n p.2
        let D := regionIIRect n c Λ uIn p.1 V
        let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
        ((∫ W in coordV n (vCurve c Λ p.1)..V, partialV D ψ (p.1, W) ^ 2) +
          (∫ t in p.1..uCurve c Λ (-|V| ^ (2 * n)),
            ∫ W in coordV n (vCurve c Λ t)..V, |t|⁻¹ * partialV D ψ (t, W) ^ 2) ≤ |p.1| ^ δ₁) ∧
        (∀ W ∈ Icc (coordV n (vCurve c Λ p.1)) V,
          (∫ t in p.1..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * partialU D ψ (t, W) ^ 2) ≤ |p.1| ^ δ₂)) →
      let α := alphaC c
      let γ := Model2.renormLapse S Ω2 r
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU S (fun p => Real.log (ξ p)) q
      ∀ p ∈ E, |∫ t in uCurve c Λ p.2..p.1, -I (t, p.2)| ≤ C * |p.1| ^ (2 - α) := by
  obtain ⟨UX, hUX, CI, hCI, HX⟩ := xiOdeAndIBound_sourceCurveData n hn Λ hΛ A hA
  obtain ⟨UF, hUF, CF, hCF, HF⟩ := Bulk.bulkPhiProduct n hn Λ hΛ A hA
  obtain ⟨UG, hUG, CG, hCG, HG⟩ := Universal.bulkGammaDvr n hn Λ hΛ
  obtain ⟨UP, hUP, gl, hgl, gh, hgh, dl, hdl, dh, hdh, HP⟩ :=
    Rii283.preliminaryBoundsII_comparisons n hn Λ hΛ
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  let β : ℝ := 2 - q * (q + 1)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo : 3 / 4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hqhi : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith)
  have hβ : 0 < β := by
    dsimp [β]
    nlinarith only [mul_pos (show 0 < 1 - q by linarith) (show 0 < q + 2 by linarith)]
  let U := min (min UX UF) (min UG (min UP 1))
  let C := CI * (β⁻¹ + CG ^ 2 + 4 * CF)
  have hU : 0 < U := lt_min (lt_min hUX hUF) (lt_min hUG (lt_min hUP one_pos))
  have hC : 0 < C := by dsimp [C]; positivity
  have hUx : U ≤ UX := (min_le_left _ _).trans (min_le_left _ _)
  have hUf : U ≤ UF := (min_le_left _ _).trans (min_le_right _ _)
  have hUg : U ≤ UG := (min_le_right _ _).trans (min_le_left _ _)
  have hUp : U ≤ UP := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hU1 : U ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ RI θC φC φa hRI hdata uTilde vTilde hTilde E S hSol
    hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy α γ γC ξ I p hp
  have huX : uIn ∈ Ico (-UX) 0 := ⟨by linarith [huIn.1, hUx], huIn.2⟩
  have huF : uIn ∈ Ico (-UF) 0 := ⟨by linarith [huIn.1, hUf], huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1, hUg], huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1, hUp], huIn.2⟩
  have hβc : 2 - alphaC c = β := by simp only [alphaC, hc, β, q]
  have hXi := HX c hc uIn huX Ω2 r φ uTilde vTilde hTilde hSol hRI hdata hBoot
  have hIB : ContinuousOn I E := hXi.2.2.2
  have hIbound (z : ℝ × ℝ) (hz : z ∈ E) :
      |I z| ≤ CI * (|z.1| ^ (1 - alphaC c) + ∫ v' in vCurve c Λ z.1..z.2,
        (γ (z.1, v') * partialV S r (z.1, v') + |partialU S φ (z.1, v') * partialV S φ (z.1, v')|)) := by
    obtain ⟨_, _, _, _, _, h⟩ := hXi.1 z hz
    exact h
  have hdvr (z : ℝ × ℝ) (hz : z ∈ E) : 0 < partialV S r z := by
    have hP := HP c hc uIn huP S Ω2 r z hz.1
      (by simpa only [Real.rpow_two] using (hBoot z hz).1) (hBoot z hz).2
    exact (show 0 < dl * (1 + |z.1| ^ (c ^ 2 + 2) * |z.2| ^ (-c ^ 2)) by positivity).trans_le hP.2.1.1
  have hΓcont : ContinuousOn (fun z => γ z * partialV S r z) E :=
    (hSol.2.2.1.continuousOn.mono subset_union_right).congr
      (fun z hz => div_mul_cancel₀ _ (hdvr z hz).ne')
  have hφcont : ContinuousOn (fun z => |partialU S φ z * partialV S φ z|) E :=
    (((contDiffOn_partialU (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn.mul
      (contDiffOn_partialV (n := 1) hSol.2.2.2.2.1 hSol.2.1).continuousOn).abs).mono subset_union_right
  have hG := HG c hc uIn huG S Ω2 r φ uTilde vTilde hTilde
    (fun _ hz => Or.inr hz) hSol hBoot p hp
  have hbulkG : (∫ t in p.1..uCurve c Λ p.2, ∫ v' in vCurve c Λ t..p.2,
      γ (t, v') * partialV S r (t, v')) ≤ CG ^ 2 * |p.1| ^ 2 := by
    calc
      _ ≤ CG * (∫ t in p.1..uCurve c Λ p.2,
        ∫ v' in vCurve c Λ t..p.2, |t| ^ (c ^ 2) * |v'| ^ (-c ^ 2)) := hG.1
      _ ≤ CG * (CG * |p.1| ^ 2) := mul_le_mul_of_nonneg_left hG.2 hCG.le
      _ = _ := by ring
  have hbulkF := HF c hc uIn huF Ω2 r φ hRI hdata uTilde vTilde hTilde hSol p hp δ₁ δ₂
    (hEnergy p hp).1 (hEnergy p hp).2
  have hp1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hp.1.2.1]
    linarith only [huIn.1, hp.1.1, hU1]
  have H := boundOnJ_of_source_bulk_bounds hn hc hΛ hTilde hCI.le hCF.le hδ₁ hδ₂
    hIB hΓcont hφcont hIbound hp hp1 hbulkG hbulkF (sq_nonneg CG)
  simpa only [α, hβc, C] using H

end CriticalCollapse.Rii283.Xi
