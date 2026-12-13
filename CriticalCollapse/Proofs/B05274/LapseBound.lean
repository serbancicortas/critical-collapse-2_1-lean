module

public import CriticalCollapse.Proofs.B05274.MetricSources
public import CriticalCollapse.Proofs.B05274.LapseTransport
public import CriticalCollapse.Proofs.B05274.WordBounds
public import CriticalCollapse.Proofs.B05274.Geometry

@[expose] public section
namespace CriticalCollapse.B05274
open Set Bnc04b Bnc04c Bnc04d B03265 GGGou2 GtCore148 GtCt14 CtxHol

/-- Graph node BNC09-05: the complete third lapse
bound follows from scalar third jets, lower lapse jets and the two prescribed
pure third edge jets. All constants precede the solution and its domain. -/
theorem bnc0905_lapse_words_uniform (Λ B T E : ℝ)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hE : 0 ≤ E) :
    ∃ W ≥ 0, ∀ c η : ℝ, 0 < η → η ≤ 1 →
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (bncQuadrant c η) Ω r φ →
      (∀ p ∈ bncQuadrant c η, Ω p ≤ B) →
      (∀ w : List Bool, w.length ≤ 2 → ∀ p ∈ bncQuadrant c η,
        |wordPartial (bncQuadrant c η) w (fun q => Real.log (Ω q)) p| ≤ B) →
      (∀ w : List Bool, w.length ≤ 3 → ∀ p ∈ bncQuadrant c η,
        |wordPartial (bncQuadrant c η) w φ p| ≤ T) →
      (∀ u ∈ Icc (c-η) c,
        |partialU (bncQuadrant c η) (partialU (bncQuadrant c η)
          (partialU (bncQuadrant c η) (fun q => Real.log (Ω q)))) (u,c)| ≤ E) →
      (∀ v ∈ Icc c (c+η),
        |partialV (bncQuadrant c η) (partialV (bncQuadrant c η)
          (partialV (bncQuadrant c η) (fun q => Real.log (Ω q)))) (c,v)| ≤ E) →
      ∀ w : List Bool, w.length ≤ 3 → ∀ p ∈ bncQuadrant c η,
        |wordPartial (bncQuadrant c η) w (fun q => Real.log (Ω q)) p| ≤ W := by
  obtain ⟨K,hK,hSource⟩ := bnc0905_metric_source_uniform Λ B T hB hT
  refine ⟨B+E+K,by positivity,?_⟩
  intro c η hη hη1 Ω r φ hs hΩ bw bp heU heV
  let D := bncQuadrant c η
  let ω := fun q => Real.log (Ω q)
  let F := omegaForcing Λ D Ω φ
  have hD := (bnc0905_closed_calculus c hη).1
  have hcl := (bnc0905_closed_calculus c hη).2
  have cw : ContDiffOn ℝ 3 ω D := hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have cp : ContDiffOn ℝ 3 φ D := hs.2.2.2.2.1
  have jf := hSource D hD ω φ (cw.of_le (by norm_num)) cp
    (gt22_jetDist_of_words 2 bw) (gt22_jetDist_of_words 3 bp)
    (fun p hp => by simpa only [ω,Real.exp_log (hs.2.2.2.2.2.1 p hp)] using hΩ p hp)
  have jF : JetDist 2 D F (fun _ => 0) K := by
    apply jf.congr (fun p hp => ?_) (fun _ _ => rfl)
    dsimp [F,omegaForcing,ω]
    rw [Real.exp_log (hs.2.2.2.2.2.1 p hp)]
  have cF : ContDiffOn ℝ 2 F D :=
    ((Calc.contDiffOn_partialU hD cp).mul (Calc.contDiffOn_partialV hD cp)).neg.add
      (contDiffOn_const.mul (hs.2.2.1.of_le (by norm_num)))
  have eqF : EqOn (partialU D (partialV D ω)) F D := by
    intro p hp
    dsimp [F,omegaForcing,ω]
    linear_combination (hs.2.2.2.2.2.2 p hp).2.2.1/2
  have bF (w : List Bool) (hw : w.length ≤ 2) := gt22_words_of_jetDist w jF hw
  have hpure := bnc0905_lapse_pure_transport hη cw cF eqF hK
    (fun p hp => ⟨bF [true,true] (by decide) p hp,bF [false,false] (by decide) p hp⟩) heU heV
  have hh : ∀ p ∈ D,
      |partialU D (partialU D (partialU D ω)) p| ≤ E+η*K ∧
      |partialU D (partialU D (partialV D ω)) p| ≤ K ∧
      |partialU D (partialV D (partialV D ω)) p| ≤ K ∧
      |partialV D (partialV D (partialV D ω)) p| ≤ E+η*K := by
    intro p hp
    refine ⟨(hpure p hp).1,?_,?_,(hpure p hp).2⟩
    · rw [Calc.partialU_congr eqF hp]
      exact bF [true] (by decide) p hp
    · rw [← Calc.partialV_partialU_comm hD hcl (Calc.contDiffOn_partialV hD cw) hp,
        Calc.partialV_congr eqF hp]
      exact bF [false] (by decide) p hp
  have bound : ∀ p ∈ D,
      |partialU D (partialU D (partialU D ω)) p| ≤ E+K ∧
      |partialU D (partialU D (partialV D ω)) p| ≤ E+K ∧
      |partialU D (partialV D (partialV D ω)) p| ≤ E+K ∧
      |partialV D (partialV D (partialV D ω)) p| ≤ E+K := by
    intro p hp
    obtain ⟨a,b,d,e⟩ := hh p hp
    have hηK := mul_le_mul_of_nonneg_right hη1 hK
    constructor
    · nlinarith
    · constructor
      · linarith
      · constructor <;> nlinarith
  have hwords := bnc0905_third_words (bnc0904_closed_calculus c hη).2 hD hcl cw hB
    (fun p hp w hw => bw w hw p hp) bound
  intro w hw p hp
  exact (hwords w hw p hp).trans (max_le (by linarith) (by linarith))

end CriticalCollapse.B05274
