module

public import CriticalCollapse.Proofs.Prio1.SourceEnergy
public import CriticalCollapse.Proofs.Prio1.SourceC0
public import CriticalCollapse.Proofs.Prio1.RadiusError
public import CriticalCollapse.Proofs.RiiOwnerB.IncomingEnergyExtension

@[expose] public section

namespace CriticalCollapse.Prio1

open Set RiiOwnerB

/-- Graph node RII-DUPHI (RII-MAIN-GAPS §5.3(f)): the actual source incoming
scalar derivative extends jointly through C0-minus. The geometric source bootstrap bounds and A1 supply all
approximation, energy and radius inputs internally;
no extension or quantitative scalar conclusion is assumed. -/
theorem incomingScalarExtension (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      (∀ q ∈ regionII c Λ uIn,
        |Ω2 q / partialV D r q - gammaA c Λ q| ≤
          |q.1| ^ ((2 - alphaC c) / 2) *
            (|q.2| ^ (c ^ 2) * |q.1| ^ (-c ^ 2) + |q.1| ^ (2 : ℕ))⁻¹ ∧
        |partialV D r q - dvRA c Λ q| ≤
          |q.1| ^ ((2 - alphaC c) / 2) *
            (1 + |q.1| ^ (c ^ 2 + 2) * |q.2| ^ (-c ^ 2))) →
      (∀ p ∈ regionII c Λ uIn,
        let RI := regionI c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
          partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
        let φa := phiA c Λ θC (fun u => φ (u,vCurve c Λ u))
        RiiOwnerA.bootstrapQII n c Λ D (regionIIV n c Λ uIn) Ω2 r φ φa 0 p ≤ 1) →
      let P := regionIIV n c Λ uIn
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (P ∪ coneC0Minus uIn) ∧
        EqOn F (partialU P Φ) P := by
  obtain ⟨UC,hUC,C,hC,HC⟩ := riiC0B_sourceBootstrap n hn Λ hΛ A hA
  obtain ⟨UE,hUE,HE⟩ := scalarSliceEnergy_source n hn Λ hΛ A hA
  obtain ⟨UG,hUG,HG⟩ := regionIISourceGeometry n hn Λ hΛ
  obtain ⟨US,hUS,HS⟩ := Riia291.power_absorb (a := 0) (b := 2) (by norm_num) hC (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [1,UC,UE,UG,US] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hCurve hA34 hA1 P Φ
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,HU UC (by simp)],huIn.2⟩
  have huE : uIn ∈ Ico (-UE) 0 := ⟨by linarith [huIn.1,HU UE (by simp)],huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith [huIn.1,HU UG (by simp)],huIn.2⟩
  have hu1 : -1 ≤ uIn := by linarith [huIn.1,HU 1 (by simp)]
  have HB := HC c hc uIn huC Ω2 r φ hSol hCurve hA34
  obtain ⟨R₀,_,hR₀,eR₀,_,_,hbR₀⟩ := HB.2
  obtain ⟨E,hE,HEc⟩ := HE c hc
  have Henergy := HEc uIn huE Ω2 r φ hSol hCurve hA1
  obtain ⟨_,hRII,_⟩ := HG c hc uIn huG Ω2 r φ hSol
  have hchart := regionII_source_chart_solution (by omega : 1 ≤ n) 2 hRII
  have hβ := (SmallB151.two_sub_alphaC_mem n hn c hc).1
  have hX (p : ℝ × ℝ) (hp : p ∈ P) : 0 < |p.1| ∧ |p.1| ≤ 1 ∧ |p.1| ≤ US := by
    have H := (SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp
    rw [abs_of_neg H.2.1]
    exact ⟨by linarith,by linarith [H.1],by linarith [H.1,huIn.1,HU US (by simp)]⟩
  have hru : ∀ p ∈ P, |partialU P (fun q => r (Eiib299.chartW n q)) p| ≤ 1 := by
    intro p hp
    have hs := HS |p.1| (hX p hp).1 (hX p hp).2.2
    norm_num only [Real.rpow_zero,Real.rpow_two] at hs
    have hr := (HB.1 p hp).2.2.2.2.1
    calc
      _ = |(partialU P (fun q => r (Eiib299.chartW n q)) p + 1/2) - 1/2| := by congr 1; ring
      _ ≤ |partialU P (fun q => r (Eiib299.chartW n q)) p + 1/2| + |(1/2 : ℝ)| := abs_sub _ _
      _ ≤ 1 := by norm_num; linarith
  apply incomingScalar_energy_continuous_extension hn hc hΛ hE.le hchart hR₀ eR₀
    (fun p hp => (hbR₀ p hp).2.2.1) (fun p hp => (HB.1 p hp).1.1) hru
  intro p hp
  exact (Henergy p hp).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_one (hX p hp).1.le (hX p hp).2.1 hβ.le) hE.le).trans_eq (mul_one E))

end CriticalCollapse.Prio1
