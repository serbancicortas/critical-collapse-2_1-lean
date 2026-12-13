module

public import CriticalCollapse.Proofs.P66ExtA.ExteriorAttainedCoverage

@[expose] public section

namespace CriticalCollapse.P66ExtA

open Set Geom
set_option autoImplicit false

/-- Graph node P:exterior-region-epsilon-proposition#common-rectangle-v-sharp
(TeX L.2816, EXTE-CLOSE §2). On the existing comparison width, the
inverse datum has a unique preimage in the original outgoing interval.
Coverage of the comparison rectangle in the mixed development is
equivalent to attainment of its upper-left corner by the backward-past
property. -/
theorem exteriorCommonWidth_iff_corner_attainment
    {a b V₀ W T : ℝ} (hab : a ≤ b) (hb : b < 0)
    (hT : T ∈ Icc (0 : ℝ) W) (hTV : T ≤ V₀)
    {F V H Hi : ℝ → ℝ}
    (hF : DoubleNull.IsIncrDiffeoOn 4 F V (Icc 0 V₀) (Icc 0 W))
    (hH : DoubleNull.IsIncrDiffeoOn 4 H Hi (Icc 0 V₀) (Icc (H 0) (H V₀)))
    (hbH : b ≤ H 0)
    {Dbg Dε : Set (ℝ × ℝ)}
    (hBg : Ico a 0 ×ˢ Icc 0 V₀ ⊆ Dbg)
    (hPast : IsBPast (kM a b (H V₀)) Dε) :
    MapsTo V (Icc 0 T) (Icc 0 V₀) ∧
    (∀ w ∈ Icc 0 T, ∃! v, v ∈ Icc 0 V₀ ∧ F v = w) ∧
    (kR a b 0 T ⊆ Dbg ∩ (fun p : ℝ × ℝ => (p.1,H (V p.2))) ⁻¹' Dε ↔
      (a,H (V T)) ∈ Dε) := by
  have hSub : Icc (0 : ℝ) T ⊆ Icc 0 W := Icc_subset_Icc le_rfl hT.2
  have hMap : MapsTo V (Icc 0 T) (Icc 0 V₀) := fun _ hw => hF.mapsTo_inv (hSub hw)
  refine ⟨hMap,?_,?_⟩
  · intro w hw
    have hFV := hF.rightInvOn (hSub hw)
    exact ⟨V w,⟨hMap hw,hFV⟩,fun v hv => hF.strictMonoOn.injOn hv.1 (hMap hw)
      (hv.2.trans hFV.symm)⟩
  · constructor
    · intro h
      have hCorner : (a,T) ∈ kR a b 0 T := ⟨⟨le_rfl,hab⟩,⟨hT.1,le_rfl⟩⟩
      exact (h hCorner).2
    · intro hCorner p hp
      have hv := hMap hp.2
      have hVTop := hF.mapsTo_inv hT
      have hHp := hH.mapsTo hv
      have hMon : H (V p.2) ≤ H (V T) :=
        hH.strictMonoOn.monotoneOn hv hVTop
          (hF.symm.strictMonoOn.monotoneOn (hSub hp.2) hT hp.2.2)
      refine ⟨hBg ⟨⟨hp.1.1,hp.1.2.trans_lt hb⟩,⟨hp.2.1,hp.2.2.trans hTV⟩⟩,?_⟩
      exact hPast.2 _ hCorner _
        ⟨hp.1.1,hp.1.2,hp.1.2.trans (hbH.trans hHp.1),hHp.2⟩ ⟨hp.1.1,hMon⟩

/-- Graph node P66-APP (P66-BOOTSTRAP §0.3): after the exterior
fields are identified on their closed domain, the identified fields
satisfy the same equations and classical regularity there. -/
theorem exteriorSolution_of_fieldIdentification
    {D : Set (ℝ × ℝ)} {k : ℕ} {Λ : ℝ}
    {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution k Λ D Ω₁ r₁ φ₁)
    (hΩ : EqOn Ω₁ Ω₂ D) (hr : EqOn r₁ r₂ D) (hφ : EqOn φ₁ φ₂ D) :
    IsDoubleNullSolution k Λ D Ω₂ r₂ φ₂ := by
  obtain ⟨hk,hD,hΩReg,hrReg,hφReg,hPos,hEq⟩ := hSol
  have hU {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) :
      EqOn (partialU D f) (partialU D g) D :=
    fun _ hp => Calc.partialU_congr h hp
  have hV {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) :
      EqOn (partialV D f) (partialV D g) D :=
    fun _ hp => Calc.partialV_congr h hp
  have hlog : EqOn (fun p => Real.log (Ω₁ p)) (fun p => Real.log (Ω₂ p)) D :=
    fun _ hp => congrArg Real.log (hΩ hp)
  have hRayU : EqOn (fun p => (Ω₁ p)⁻¹ * partialU D r₁ p)
      (fun p => (Ω₂ p)⁻¹ * partialU D r₂ p) D :=
    fun _ hp => by simp only [hΩ hp,hU hr hp]
  have hRayV : EqOn (fun p => (Ω₁ p)⁻¹ * partialV D r₁ p)
      (fun p => (Ω₂ p)⁻¹ * partialV D r₂ p) D :=
    fun _ hp => by simp only [hΩ hp,hV hr hp]
  refine ⟨hk,hD,hΩReg.congr hΩ.symm,hrReg.congr hr.symm,hφReg.congr hφ.symm,
    fun p hp => hΩ hp ▸ hPos p hp,?_⟩
  intro p hp
  obtain ⟨hwave,hrad,hlapse,hrayU,hrayV⟩ := hEq p hp
  exact ⟨by simpa only [hr hp,hU (hV hφ) hp,hU hr hp,hV hφ hp,hV hr hp,hU hφ hp] using hwave,
    by simpa only [hU (hV hr) hp,hΩ hp,hr hp] using hrad,
    by simpa only [hU (hV hlog) hp,hU hφ hp,hV hφ hp,hΩ hp] using hlapse,
    by simpa only [hU hRayU hp,hΩ hp,hr hp,hU hφ hp] using hrayU,
    by simpa only [hV hRayV hp,hΩ hp,hr hp,hV hφ hp] using hrayV⟩

/-- Graph nodes P66-APP and
P:exterior-region-epsilon-proposition#generalized-aux-bootstrap and
#extra-commutation-c3 (TeX L.2795–2808). After characteristic
identification, the whole-rectangle C2 and C3 estimates hold for the
identified fields, with the original constants and the within-rectangle
derivatives, including the seam and the upper outgoing edge. -/
theorem exteriorSize_on_identified_rectangle
    {a b W β q CH CP C : ℝ} (hW : 0 ≤ W)
    {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ} :
    let D := kR a b 0 W
    EqOn Ω₁ Ω₂ D → EqOn r₁ r₂ D → EqOn φ₁ φ₂ D →
    (let Ω := Ω₁
     let r := r₁
     let φ := φ₁
     (∀ p ∈ D,
        ((2*CH)⁻¹*|p.1|^(β+1) ≤ partialV D r p ∧
          partialV D r p ≤ 2*CH*|p.1|^(β+1)) ∧
        ((2*CH)⁻¹*|p.1| ≤ r p ∧ r p ≤ 2*CH*|p.1|) ∧
        ((2*CH)⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ 2*CH) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ 3 → |((partialV D)^[m] r) p| ≤ CP*|p.1|^((m:ℝ)*β+1)) ∧
        (∀ i ≤ 1, |((partialV D)^[i] r) p-((partialV D)^[i] r) (p.1,0)| ≤
          CP*p.2*|p.1|^(((i:ℝ)+1)*β+1)) ∧
        ((2*CH)⁻¹*|p.1|^(β-1) ≤ Ω p ∧ Ω p ≤ 2*CH*|p.1|^(β-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |((partialV D)^[j] (fun p => Real.log (Ω p))) p| ≤ CP*|p.1|^((j:ℝ)*β)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] φ) p| ≤ CP*|p.1|^((j:ℝ)*β)) ∧
        |partialU D φ p| ≤ CP*|p.1|⁻¹ ∧
        (∀ i ≤ 1, |partialU D ((partialV D)^[i] φ) p-
            partialU D ((partialV D)^[i] φ) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*β-1)) ∧
        (∀ i ≤ 1, |partialU D ((partialV D)^[i] r) p-
            partialU D ((partialV D)^[i] r) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*β))) ∧
     (∀ p ∈ D,
        |r p + p.1/2| ≤ C * |p.1| ^ (q+2) ∧
        |partialU D r p + 1/2| ≤ C * |p.1| ^ (q+1) ∧
        C⁻¹ * |p.1| ^ (q+2) ≤ partialV D r p ∧
        partialV D r p ≤ C * |p.1| ^ (q+2) ∧
        (∀ i ≤ 4, |((partialV D)^[i] r) p| ≤
          C * |p.1| ^ ((i : ℝ)*(q+1)+1)) ∧
        C⁻¹ * |p.1| ^ q ≤ Ω p ∧ Ω p ≤ C * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV D)^[j] (fun p => Real.log (Ω p))) p| ≤
            C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV D)^[j] φ) p| ≤
            C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU D φ p| ≤ C * |p.1| ^ (-1 : ℝ))) →
    (let Ω := Ω₂
     let r := r₂
     let φ := φ₂
     (∀ p ∈ D,
        ((2*CH)⁻¹*|p.1|^(β+1) ≤ partialV D r p ∧
          partialV D r p ≤ 2*CH*|p.1|^(β+1)) ∧
        ((2*CH)⁻¹*|p.1| ≤ r p ∧ r p ≤ 2*CH*|p.1|) ∧
        ((2*CH)⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ 2*CH) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ 3 → |((partialV D)^[m] r) p| ≤ CP*|p.1|^((m:ℝ)*β+1)) ∧
        (∀ i ≤ 1, |((partialV D)^[i] r) p-((partialV D)^[i] r) (p.1,0)| ≤
          CP*p.2*|p.1|^(((i:ℝ)+1)*β+1)) ∧
        ((2*CH)⁻¹*|p.1|^(β-1) ≤ Ω p ∧ Ω p ≤ 2*CH*|p.1|^(β-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          |((partialV D)^[j] (fun p => Real.log (Ω p))) p| ≤ CP*|p.1|^((j:ℝ)*β)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] φ) p| ≤ CP*|p.1|^((j:ℝ)*β)) ∧
        |partialU D φ p| ≤ CP*|p.1|⁻¹ ∧
        (∀ i ≤ 1, |partialU D ((partialV D)^[i] φ) p-
            partialU D ((partialV D)^[i] φ) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*β-1)) ∧
        (∀ i ≤ 1, |partialU D ((partialV D)^[i] r) p-
            partialU D ((partialV D)^[i] r) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*β))) ∧
     (∀ p ∈ D,
        |r p + p.1/2| ≤ C * |p.1| ^ (q+2) ∧
        |partialU D r p + 1/2| ≤ C * |p.1| ^ (q+1) ∧
        C⁻¹ * |p.1| ^ (q+2) ≤ partialV D r p ∧
        partialV D r p ≤ C * |p.1| ^ (q+2) ∧
        (∀ i ≤ 4, |((partialV D)^[i] r) p| ≤
          C * |p.1| ^ ((i : ℝ)*(q+1)+1)) ∧
        C⁻¹ * |p.1| ^ q ≤ Ω p ∧ Ω p ≤ C * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV D)^[j] (fun p => Real.log (Ω p))) p| ≤
            C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV D)^[j] φ) p| ≤
            C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU D φ p| ≤ C * |p.1| ^ (-1 : ℝ))) := by
  intro D hΩ hr hφ hSize
  have hlog : EqOn (fun p => Real.log (Ω₁ p)) (fun p => Real.log (Ω₂ p)) D :=
    fun p hp => congrArg Real.log (hΩ hp)
  have hV (j : ℕ) := Calc.iterate_partialV_congr j hr
  have hP (j : ℕ) := Calc.iterate_partialV_congr j hφ
  have hL (j : ℕ) := Calc.iterate_partialV_congr j hlog
  have hUVr (j : ℕ) : EqOn (partialU D ((partialV D)^[j] r₁))
      (partialU D ((partialV D)^[j] r₂)) D :=
    fun _ hp => Calc.partialU_congr (hV j) hp
  have hUVφ (j : ℕ) : EqOn (partialU D ((partialV D)^[j] φ₁))
      (partialU D ((partialV D)^[j] φ₂)) D :=
    fun _ hp => Calc.partialU_congr (hP j) hp
  have h0 {p : ℝ × ℝ} (hp : p ∈ D) : (p.1,0) ∈ D := ⟨hp.1,le_rfl,hW⟩
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨hv,hval,hu,hder,hinc,hlapse,hld,hpd,hpu,hpi,hri⟩ := hSize.1 p hp
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [Calc.partialV_congr hr hp] using hv
    · simpa only [hr hp] using hval
    · simpa only [Calc.partialU_congr hr hp] using hu
    · intro m hm hm'
      simpa only [hV m hp] using hder m hm hm'
    · intro i hi
      simpa only [hV i hp,hV i (h0 hp)] using hinc i hi
    · simpa only [hΩ hp] using hlapse
    · intro j hj hj'
      simpa only [hL j hp] using hld j hj hj'
    · intro j hj hj'
      simpa only [hP j hp] using hpd j hj hj'
    · simpa only [Calc.partialU_congr hφ hp] using hpu
    · intro i hi
      simpa only [hUVφ i hp,hUVφ i (h0 hp)] using hpi i hi
    · intro i hi
      simpa only [hUVr i hp,hUVr i (h0 hp)] using hri i hi
  · intro p hp
    obtain ⟨hval,hu,hvl,hvu,hder,hll,hlu,hld,hpd,hpu⟩ := hSize.2 p hp
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [hr hp] using hval
    · simpa only [Calc.partialU_congr hr hp] using hu
    · simpa only [Calc.partialV_congr hr hp] using hvl
    · simpa only [Calc.partialV_congr hr hp] using hvu
    · intro i hi
      simpa only [hV i hp] using hder i hi
    · simpa only [hΩ hp] using hll
    · simpa only [hΩ hp] using hlu
    · intro j hj
      simpa only [hL j hp] using hld j hj
    · intro j hj
      simpa only [hP j hp] using hpd j hj
    · simpa only [Calc.partialU_congr hφ hp] using hpu

end CriticalCollapse.P66ExtA
