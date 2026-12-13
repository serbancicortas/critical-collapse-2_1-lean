module

public import CriticalCollapse.Proofs.C3xCont212.Strips
public import CriticalCollapse.Proofs.LocRi191.Gluing

@[expose] public section
namespace CriticalCollapse.C3xCont212
open Set Filter Topology GtCore148 Goursat LocRi191

/--: a total representative of the prescribed DR
data. Its values outside L union B are immaterial; corner agreement makes
the two displayed edge prescriptions consistent. -/
noncomputable def rectangleDatum (u₂ : ℝ) (XB XL : ℝ → ℝ × ℝ × ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ × ℝ := if p.1 = u₂ then XL p.2 else XB p.1

/--: the relatively open two-strip collar of L union B. -/
def rectangleCollar (u₁ u₂ ξ₁ ξ₂ uL ξB : ℝ) : Set (ℝ × ℝ) :=
  Geom.kR u₁ u₂ ξ₁ ξ₂ ∩ {p | uL < p.1 ∨ p.2 < ξB}

/-- Graph node GT-CONT-R0: glue the two actual
strip solutions into a backward development on the relatively open collar.
Agreement on their overlap is proved by GT-17. -/
theorem gtContR0_glue {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ uL ξB r₀ : ℝ}
    {XB XL : ℝ → ℝ × ℝ × ℝ} (h : RectangleData k u₁ u₂ ξ₁ ξ₂ XB XL)
    (huL : uL ∈ Icc u₁ u₂) (hξB : ξB ∈ Icc ξ₁ ξ₂)
    (hu : uL < u₂) (hv : ξ₁ < ξB) (hr₀ : 0 < r₀)
    (YL YB : ℝ × ℝ → ℝ × ℝ × ℝ)
    (hsL : IsDoubleNullSolution k Λ (Icc uL u₂ ×ˢ Icc ξ₁ ξ₂)
      (fun p => Real.exp (YL p).2.1) (fun p => (YL p).1) (fun p => (YL p).2.2))
    (hsB : IsDoubleNullSolution k Λ (Icc u₁ u₂ ×ˢ Icc ξ₁ ξB)
      (fun p => Real.exp (YB p).2.1) (fun p => (YB p).1) (fun p => (YB p).2.2))
    (hpL : ∀ p ∈ Icc uL u₂ ×ˢ Icc ξ₁ ξ₂, r₀ ≤ (YL p).1)
    (hpB : ∀ p ∈ Icc u₁ u₂ ×ˢ Icc ξ₁ ξB, r₀ ≤ (YB p).1)
    (hLL : ∀ v ∈ Icc ξ₁ ξ₂, YL (u₂,v) = XL v)
    (hLB : ∀ u ∈ Icc uL u₂, YL (u,ξ₁) = XB u)
    (hBL : ∀ v ∈ Icc ξ₁ ξB, YB (u₂,v) = XL v)
    (hBB : ∀ u ∈ Icc u₁ u₂, YB (u,ξ₁) = XB u) :
    ∃ d : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
      (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum u₂ XB XL p).2.1)
      (fun p => (rectangleDatum u₂ XB XL p).1)
      (fun p => (rectangleDatum u₂ XB XL p).2.2),
      d.domain = rectangleCollar u₁ u₂ ξ₁ ξ₂ uL ξB := by
  classical
  let QL := Icc uL u₂ ×ˢ Icc ξ₁ ξ₂
  let QB := Icc u₁ u₂ ×ˢ Icc ξ₁ ξB
  let Q := Icc uL u₂ ×ˢ Icc ξ₁ ξB
  have hQL : Q ⊆ QL := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans hξB.2⟩
  have hQB : Q ⊆ QB := fun p hp => ⟨⟨huL.1.trans hp.1.1,hp.1.2⟩,hp.2⟩
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv)
  have hsl := Model2.isDoubleNullSolution_mono hsL hQL hQ
  have hsb := Model2.isDoubleNullSolution_mono hsB hQB hQ
  have hEq := gt17_uniqueness_doubleNull (u₀ := u₂) (u₁ := uL) (v₀ := ξ₁) (v₁ := ξB)
    hr₀ (by simpa only [uIcc_of_ge hu.le,uIcc_of_le hv.le] using hsl)
    (by simpa only [uIcc_of_ge hu.le,uIcc_of_le hv.le] using hsb)
    (by simpa only [uIcc_of_ge hu.le,uIcc_of_le hv.le] using (fun p hp => hpL p (hQL hp)))
    (by simpa only [uIcc_of_ge hu.le,uIcc_of_le hv.le] using (fun p hp => hpB p (hQB hp)))
    (fun v hv' => by
      have hv'' : v ∈ Icc ξ₁ ξB := by simpa only [uIcc_of_le hv.le] using hv'
      have he := (hLL v ⟨hv''.1,hv''.2.trans hξB.2⟩).trans (hBL v hv'').symm
      exact ⟨congrArg (fun z => Real.exp z.2.1) he,congrArg Prod.fst he,
        congrArg (fun z => z.2.2) he⟩)
    (fun u hu' => by
      have hu'' : u ∈ Icc uL u₂ := by simpa only [uIcc_of_ge hu.le] using hu'
      have he := (hLB u hu'').trans (hBB u ⟨huL.1.trans hu''.1,hu''.2⟩).symm
      exact ⟨congrArg (fun z => Real.exp z.2.1) he,congrArg Prod.fst he,
        congrArg (fun z => z.2.2) he⟩)
  have heq (p : ℝ × ℝ) (hp : p ∈ QL ∩ QB) :
      Real.exp (YL p).2.1 = Real.exp (YB p).2.1 ∧
        (YL p).1 = (YB p).1 ∧ (YL p).2.2 = (YB p).2.2 := by
    apply hEq
    simpa only [uIcc_of_ge hu.le,uIcc_of_le hv.le] using
      (show p ∈ Q from ⟨hp.1.1,hp.2.2⟩)
  let E := rectangleCollar u₁ u₂ ξ₁ ξ₂ uL ξB
  let O : Set (ℝ × ℝ) := {p | uL < p.1 ∨ p.2 < ξB}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_fst).union
    (isOpen_lt continuous_snd continuous_const)
  let Ω := fun p : ℝ × ℝ => if uL ≤ p.1 then Real.exp (YL p).2.1 else Real.exp (YB p).2.1
  let r := fun p : ℝ × ℝ => if uL ≤ p.1 then (YL p).1 else (YB p).1
  let φ := fun p : ℝ × ℝ => if uL ≤ p.1 then (YL p).2.2 else (YB p).2.2
  have heL : EqOn Ω (fun p => Real.exp (YL p).2.1) QL ∧
      EqOn r (fun p => (YL p).1) QL ∧ EqOn φ (fun p => (YL p).2.2) QL := by
    exact ⟨fun p hp => ite_eq_left hp.1.1,fun p hp => ite_eq_left hp.1.1,fun p hp => ite_eq_left hp.1.1⟩
  have heB : EqOn Ω (fun p => Real.exp (YB p).2.1) QB ∧
      EqOn r (fun p => (YB p).1) QB ∧ EqOn φ (fun p => (YB p).2.2) QB := by
    have he (p : ℝ × ℝ) (hp : p ∈ QB) :
        Ω p = Real.exp (YB p).2.1 ∧ r p = (YB p).1 ∧ φ p = (YB p).2.2 := by
      by_cases hh : uL ≤ p.1
      · have hpl : p ∈ QL := ⟨⟨hh,hp.1.2⟩,hp.2.1,hp.2.2.trans hξB.2⟩
        simpa only [Ω,r,φ,ite_eq_left hh] using heq p ⟨hpl,hp⟩
      · simp only [Ω,r,φ,ite_eq_right hh,and_self]
    exact ⟨fun p hp => (he p hp).1,fun p hp => (he p hp).2.1,fun p hp => (he p hp).2.2⟩
  have hEL {p : ℝ × ℝ} (hp : p ∈ E) (hh : uL < p.1) : p ∈ QL :=
    ⟨⟨hh.le,hp.1.1.2⟩,hp.1.2⟩
  have hEB {p : ℝ × ℝ} (hp : p ∈ E) (hh : p.2 < ξB) : p ∈ QB :=
    ⟨hp.1.1,hp.1.2.1,hh.le⟩
  have hsol : IsDoubleNullSolution k Λ E Ω r φ := by
    apply doubleNullSolution_of_local_models h.order
      (((uniqueDiffOn_Icc h.u_lt).prod (uniqueDiffOn_Icc h.xi_lt)).inter hO)
    intro p hp
    rcases hp.2 with hh | hh
    · refine ⟨QL,_,_,_,hEL hp hh,hsL,?_,heL⟩
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hh] with q hq
      exact propext ⟨fun hqL => ⟨⟨⟨huL.1.trans hqL.1.1,hqL.1.2⟩,hqL.2⟩,Or.inl hq⟩,
        fun hqE => hEL hqE hq⟩
    · refine ⟨QB,_,_,_,hEB hp hh,hsB,?_,heB⟩
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hh] with q hq
      exact propext ⟨fun hqB => ⟨⟨hqB.1,hqB.2.1,hqB.2.2.trans hξB.2⟩,Or.inr hq⟩,
        fun hqE => hEB hqE hq⟩
  have hcontains : Geom.dataR u₁ u₂ ξ₁ ξ₂ ⊆ E := by
    intro p hp
    rcases hp with hp | hp
    · have he : p.1 = u₂ := hp.1
      exact ⟨⟨⟨he ▸ h.u_lt.le,he ▸ le_rfl⟩,hp.2⟩,Or.inl (he ▸ hu)⟩
    · have he : p.2 = ξ₁ := hp.2
      exact ⟨⟨hp.1,he ▸ le_rfl,he ▸ h.xi_lt.le⟩,Or.inr (he ▸ hv)⟩
  have hdata : EqOn Ω (fun p => Real.exp (rectangleDatum u₂ XB XL p).2.1)
      (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∧
      EqOn r (fun p => (rectangleDatum u₂ XB XL p).1) (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∧
      EqOn φ (fun p => (rectangleDatum u₂ XB XL p).2.2) (Geom.dataR u₁ u₂ ξ₁ ξ₂) := by
    have hd (p : ℝ × ℝ) (hp : p ∈ Geom.dataR u₁ u₂ ξ₁ ξ₂) :
        Ω p = Real.exp (rectangleDatum u₂ XB XL p).2.1 ∧
          r p = (rectangleDatum u₂ XB XL p).1 ∧ φ p = (rectangleDatum u₂ XB XL p).2.2 := by
      rcases hp with hp | hp
      · have he : p.1 = u₂ := hp.1
        have hpl : p ∈ QL := ⟨⟨he ▸ hu.le,he ▸ le_rfl⟩,hp.2⟩
        have hvv := hLL p.2 hp.2
        have hpair : p = (u₂,p.2) := Prod.ext he rfl
        rw [← hpair] at hvv
        simp only [rectangleDatum,he]
        exact ⟨(heL.1 hpl).trans (congrArg (fun z => Real.exp z.2.1) hvv),
          (heL.2.1 hpl).trans (congrArg Prod.fst hvv),
          (heL.2.2 hpl).trans (congrArg (fun z => z.2.2) hvv)⟩
      · have he : p.2 = ξ₁ := hp.2
        have hpb : p ∈ QB := ⟨hp.1,he ▸ le_rfl,he ▸ hv.le⟩
        have hvv := hBB p.1 hp.1
        have hpair : p = (p.1,ξ₁) := Prod.ext rfl he
        rw [← hpair] at hvv
        have hd : rectangleDatum u₂ XB XL p = XB p.1 := by
          by_cases hh : p.1 = u₂
          · simp only [rectangleDatum,he,hh]
            exact h.corner.symm
          · exact ite_eq_right hh
        rw [hd]
        exact ⟨(heB.1 hpb).trans (congrArg (fun z => Real.exp z.2.1) hvv),
          (heB.2.1 hpb).trans (congrArg Prod.fst hvv),
          (heB.2.2 hpb).trans (congrArg (fun z => z.2.2) hvv)⟩
    exact ⟨fun p hp => (hd p hp).1,fun p hp => (hd p hp).2.1,fun p hp => (hd p hp).2.2⟩
  refine ⟨⟨E,Ω,r,φ,fun _ hp => hp.1,⟨O,hO,by exact inter_comm _ _⟩,?_,hcontains,hsol,hdata,?_,?_⟩,rfl⟩
  · refine ⟨fun _ hp => hp.1,?_⟩
    intro p hp q hq hqp
    exact ⟨hq,hp.2.elim (fun hh => Or.inl (hh.trans_le hqp.1))
      (fun hh => Or.inr (hqp.2.trans_lt hh))⟩
  · intro p hp _
    rcases hp.2 with hh | hh
    · rw [heL.2.1 (hEL hp hh)]
      exact hr₀.trans_le (hpL p (hEL hp hh))
    · rw [heB.2.1 (hEB hp hh)]
      exact hr₀.trans_le (hpB p (hEB hp hh))
  · intro p hp
    exact False.elim hp.2

/-- Graph node GT-CONT-R0: bare DR data
have a backward development containing a positive-width collar of both data
edges. Consequently the maximal union, and every maximal development, contain
that collar. No nonemptiness hypothesis is imposed on the data. -/
theorem gtContR0 {k : ℕ} {Λ u₁ u₂ ξ₁ ξ₂ : ℝ}
    {XB XL : ℝ → ℝ × ℝ × ℝ} (h : RectangleData k u₁ u₂ ξ₁ ξ₂ XB XL) :
    ∃ aL > 0, ∃ aB > 0,
      ∃ d : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
        (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ (fun _ => 0)
        (fun p => Real.exp (rectangleDatum u₂ XB XL p).2.1)
        (fun p => (rectangleDatum u₂ XB XL p).1)
        (fun p => (rectangleDatum u₂ XB XL p).2.2),
      d.domain = rectangleCollar u₁ u₂ ξ₁ ξ₂ (u₂-aL) (ξ₁+aB) ∧
      (∃ m : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
        (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ (fun _ => 0)
        (fun p => Real.exp (rectangleDatum u₂ XB XL p).2.1)
        (fun p => (rectangleDatum u₂ XB XL p).1)
        (fun p => (rectangleDatum u₂ XB XL p).2.2),
        IsMaximalBackwardDevelopment m ∧ d.domain ⊆ m.domain ∧
          m.domain = backwardUnionDomain k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
            (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ (fun _ => 0)
            (fun p => Real.exp (rectangleDatum u₂ XB XL p).2.1)
            (fun p => (rectangleDatum u₂ XB XL p).1)
            (fun p => (rectangleDatum u₂ XB XL p).2.2)) ∧
      (∀ m : BackwardDevelopment k Λ (Geom.kR u₁ u₂ ξ₁ ξ₂)
        (Geom.dataR u₁ u₂ ξ₁ ξ₂) ∅ (fun _ => 0)
        (fun p => Real.exp (rectangleDatum u₂ XB XL p).2.1)
        (fun p => (rectangleDatum u₂ XB XL p).1)
        (fun p => (rectangleDatum u₂ XB XL p).2.2),
        IsMaximalBackwardDevelopment m → d.domain ⊆ m.domain) := by
  obtain ⟨uL,huL,ξB,hξB,hu,hv,r₀,YL,YB,hr₀,hsL,hsB,hpL,hpB,hLL,hLB,hBL,hBB⟩ :=
    gtContR0_strips (Λ := Λ) h
  obtain ⟨d,hd⟩ := gtContR0_glue h huL hξB hu hv hr₀ YL YB hsL hsB hpL hpB hLL hLB hBL hBB
  obtain ⟨_,m,hmU,hmMax,hmAll,hmUnique⟩ := gtContU_rectangle_of_nonempty d
  refine ⟨u₂-uL,sub_pos.mpr hu,ξB-ξ₁,sub_pos.mpr hv,d,?_,?_,?_⟩
  · simpa only [sub_sub_cancel,add_sub_cancel] using hd
  · exact ⟨m,hmMax,(hmAll d).1,hmU⟩
  · intro e he
    rw [(hmUnique e he).1]
    exact (hmAll d).1

end CriticalCollapse.C3xCont212
