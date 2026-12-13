module

public import CriticalCollapse.Proofs.ExtOwnerC.RowsClosed

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289 P5a288

/-- Graph nodes P51E3-BASE/RPOS/FDB/H9/H4/H11 (P51-E3-ROWS L120–253):
all six rows for EVERY limit of the actual auxiliary family. The only
field premises are the source definition of being that limit; no open
predecessor conclusion is assumed. Uniqueness identifies it with the
internally constructed classical limit, including all top slice jets. -/
theorem p51e3Rows_for_source_limit
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ C_P C_B K₉ : ℝ, ∃ K₄ : ℕ → ℝ, ∃ U V_E : ℝ,
      1 ≤ C_P ∧ 1 ≤ C_B ∧ 0 < K₉ ∧ (∀ j, 0 < K₄ j) ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < V_E ∧ V_E ≤ 1 ∧
    ∀ a T : ℝ, a < 0 → |a| ≤ U → 0 < T → T ≤ V_E →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    ∀ ΩE rE φE : ℝ × ℝ → ℝ,
    localCkLimit k a T F.lapse ΩE →
    localCkLimit (k+1) a T F.radius rE →
    localCkLimit k a T F.scalar φE →
    let w := Elem.b0c n^2+1
    let D := exterior a T
    (∀ p ∈ D,
      (C_B⁻¹*|Real.log (-p.1)| ≤ |φE p| ∧ |φE p| ≤ C_B*|Real.log (-p.1)|) ∧
      (C_B⁻¹*|p.1|⁻¹ ≤ |partialU D φE p| ∧ |partialU D φE p| ≤ C_B*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φE) p| ≤ C_B*|p.1|^((j:ℝ)*w)) ∧
      |rE p+p.1/2| ≤ C_B*|p.1|^(w+1) ∧
      |partialU D rE p+1/2| ≤ C_B*|p.1|^w ∧
      |partialV D rE p-(κ/2)*|p.1|^(w+1)| ≤ C_B*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] rE) p| ≤ C_B*|p.1|^((i:ℝ)*w+1)) ∧
      (C_B⁻¹*|p.1|^(w-1) ≤ ΩE p ∧ ΩE p ≤ C_B*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (ΩE q))) p| ≤ C_B*|p.1|^((j:ℝ)*w))) ∧
    (∀ p ∈ D, |p.1|/4 ≤ rE p ∧ |partialU D rE p| ≤ 3/4 ∧ |rE p| ≤ |p.1|) ∧
    (∀ m ≤ k, ∀ p ∈ D,
      |((partialV D)^[m] (fun q => (rE q)⁻¹)) p| ≤ fdbReciprocalCoefficient C_B m*|p.1|^((m:ℝ)*w-1) ∧
      |((partialV D)^[m] ΩE) p| ≤ fdbLapseCoefficient C_B m*|p.1|^(w-1+(m:ℝ)*w)) ∧
    (∀ p ∈ D, ∀ i ≤ k+1,
      (1 ≤ i → HasDerivWithinAt (fun u => ((partialV D)^[i] rE) (u,p.2))
        (((partialV D)^[i-1] (Ode4.bn08RadiusSource Λ ΩE rE)) p) (Ico a 0) p.1) ∧
      |Cm232.mixedV (Ico a 0) D i rE p| ≤ K₉*|p.1|^((i:ℝ)*w)) ∧
    (∀ p ∈ D, ∀ j, 1 ≤ j → j ≤ k →
      HasDerivWithinAt (fun u => ((partialV D)^[j] φE) (u,p.2))
        (((partialV D)^[j-1] (Ode4.bn08PhiSource D rE φE)) p) (Ico a 0) p.1 ∧
      |Cm232.mixedV (Ico a 0) D j φE p| ≤ K₄ j*|p.1|^((j:ℝ)*w-1)) ∧
    (∀ p ∈ D, |partialU D ΩE p| ≤
      C_B*(C_H^2+V_E*(C_B^2+|Λ| *C_B/2))*|p.1|^(w-2)) := by
  obtain ⟨C_P,C_B,K₉,K₄,U,V_E,hCP,hCB,hK₉,hK₄,hU,hU1,hVE,hVE1,hrows⟩ :=
    p51e3Rows_closed n k hn hk Λ κ C_H hΛ hκ hCH
  refine ⟨C_P,C_B,K₉,K₄,U,V_E,hCP,hCB,hK₉,hK₄,hU,hU1,hVE,hVE1,?_⟩
  intro a T ha haU hT hTV B F ΩE rE φE hΩ hr hφ
  obtain ⟨Ωc,rc,φc,_hsol,hΩc,hrc,hφc,_hlc,hbase,hrpos,hfdb,h9,h4,h11⟩ :=
    hrows a T ha haU hT hTV B F
  let D := exterior a T
  have eΩ : EqOn ΩE Ωc D := localCkLimit_unique hΩ hΩc
  have er : EqOn rE rc D := localCkLimit_unique hr hrc
  have eφ : EqOn φE φc D := localCkLimit_unique hφ hφc
  have el : EqOn (fun p => Real.log (ΩE p)) (fun p => Real.log (Ωc p)) D :=
    fun p hp => congrArg Real.log (eΩ hp)
  have einv : EqOn (fun p => (rE p)⁻¹) (fun p => (rc p)⁻¹) D :=
    fun p hp => congrArg Inv.inv (er hp)
  have ev {f g : ℝ × ℝ → ℝ} (he : EqOn f g D) (i : ℕ) :
      EqOn ((partialV D)^[i] f) ((partialV D)^[i] g) D := Calc.iterate_partialV_congr i he
  have em {f g : ℝ × ℝ → ℝ} (he : EqOn f g D) (i : ℕ) (p : ℝ × ℝ) (hp : p ∈ D) :
      Cm232.mixedV (Ico a 0) D i f p = Cm232.mixedV (Ico a 0) D i g p := by
    exact derivWithin_congr (fun u hu => ev he i ⟨hu,hp.2⟩) (ev he i hp)
  have ers : EqOn (Ode4.bn08RadiusSource Λ ΩE rE) (Ode4.bn08RadiusSource Λ Ωc rc) D := by
    intro p hp
    simp only [Ode4.bn08RadiusSource,eΩ hp,er hp]
  have eps : EqOn (Ode4.bn08PhiSource D rE φE) (Ode4.bn08PhiSource D rc φc) D := by
    intro p hp
    simp only [Ode4.bn08PhiSource,er hp,Calc.partialU_congr er hp,Calc.partialV_congr er hp,
      Calc.partialU_congr eφ hp,Calc.partialV_congr eφ hp]
  dsimp only [D] at eΩ er eφ el einv ev em ers eps
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    have evφ (j : ℕ) := ev eφ j hp
    have evr (j : ℕ) := ev er j hp
    have evl (j : ℕ) := ev el j hp
    simpa only [eφ hp,er hp,eΩ hp,Calc.partialU_congr eφ hp,
      Calc.partialU_congr er hp,Calc.partialV_congr er hp,evφ,evr,evl] using hbase p hp
  · intro p hp
    simpa only [er hp,Calc.partialU_congr er hp] using hrpos p hp
  · intro m hm p hp
    simpa only [ev einv m hp,ev eΩ m hp] using hfdb m hm p hp
  · intro p hp i hi
    constructor
    · intro hi1
      have hh := (h9 p hp i hi).1 hi1
      have ht := hh.congr (fun u hu => ev er i ⟨hu,hp.2⟩) (ev er i hp)
      exact ht.congr_deriv (ev ers (i-1) hp).symm
    · simpa only [em er i p hp] using (h9 p hp i hi).2
  · intro p hp j hj hjk
    have hh := (h4 p hp j hj hjk).1
    have ht := hh.congr (fun u hu => ev eφ j ⟨hu,hp.2⟩) (ev eφ j hp)
    exact ⟨ht.congr_deriv (ev eps (j-1) hp).symm,
      by simpa only [em eφ j p hp] using (h4 p hp j hj hjk).2⟩
  · intro p hp
    simpa only [Calc.partialU_congr eΩ hp] using h11 p hp

end CriticalCollapse.ExtOwnerC
